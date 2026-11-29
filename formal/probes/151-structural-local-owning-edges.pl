use strict;
use warnings;
use builtin qw(weaken);
{
    package StructuralEdge;
    sub DESTROY { print "D($_[0][0]) " }
}
{
    my $array = [bless(['removed'], 'StructuralEdge'), 'tail'];
    my $alias = $array;
    my $weak = $array->[0]; weaken($weak);
    splice @$array, 0, 1;
    print 'splice=', defined($weak) ? 'live' : 'gone', '/', scalar(@$alias), "\n";
}
{
    my @array = qw(a b c);
    { local $array[1] = 'temp'; push @array, 'd'; }
    print 'push=', join(',', @array), "\n";
}
{
    my @array = ('a', bless(['saved'], 'StructuralEdge'), 'c');
    my $weak = $array[1]; weaken($weak);
    { local $array[1] = 'temp'; shift @array; }
    print 'shift=', join(',', map { ref($_) ? $_->[0] : $_ } @array), ' ';
    pop @array;
    print 'saved=', defined($weak) ? 'live' : 'gone', '/', join(',', @array), "\n";
}
{
    my @array = qw(a b c);
    { local $array[2] = 'temp'; @array = (); }
    print 'extend=', scalar(@array), '/', join(',', map { exists($array[$_]) ? 'present' : 'hole' } 0..2),
      '/', $array[2], "\n";
}
