use strict;
use warnings;
use builtin qw(weaken);
{
    package ClearedArrayValue;
    sub DESTROY { print "D($_[0][0]) " }
}
our $negative_weak;
END { print 'end=', defined($negative_weak) ? 'live' : 'gone', "\n"; }
{
    my @array = ('a', bless(['positive'], 'ClearedArrayValue'), 'c');
    my $weak = $array[1]; weaken($weak);
    { local $array[1] = 'temp'; @array = (); }
    print 'positive=', scalar(@array), '/', defined($weak) ? 'live' : 'gone', ' ';
    undef @array;
    print 'cleared=', defined($weak) ? 'live' : 'gone', "\n";
}
{
    my @array = ('a', bless(['negative'], 'ClearedArrayValue'), 'c');
    $negative_weak = $array[1]; weaken($negative_weak);
    { local $array[-2] = 'temp'; @array = (); }
    print 'negative=', scalar(@array), '/', defined($negative_weak) ? 'live' : 'gone', ' ';
    undef @array;
    print 'cleared=', defined($negative_weak) ? 'live' : 'gone', "\n";
}
print 'out=', defined($negative_weak) ? 'live' : 'gone', "\n";
