use strict;
use warnings;
use builtin qw(weaken);
{
    package WeakParentArray;
    sub DESTROY { print "D($_[0][2]) " }
}
my $array = bless(['a', 'b', 'old'], 'WeakParentArray');
my %hash = (bar => $array); weaken($hash{bar});
my $source = \$array;
my $weak = $hash{bar}; weaken($weak);
{
    local $hash{bar}[2] = 'temp';
    $$source = undef;
    print 'in=', $hash{bar}[2], '/', $weak->[2], ' ';
}
print 'after=', defined($hash{bar}) ? 'live' : 'gone', '/',
  defined($weak) ? 'live' : 'gone', "\n";
