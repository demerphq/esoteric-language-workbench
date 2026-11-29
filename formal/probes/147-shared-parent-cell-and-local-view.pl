use strict;
use warnings;
use builtin qw(weaken);
{
    package ParentViewedArray;
    sub DESTROY { print "D($_[0][2]) " }
}
sub make_cell {
    my $parent = bless(['a', 'b', 'old'], 'ParentViewedArray');
    return \$parent;
}
my $slot = make_cell();
my $alias = $slot;
my $weak = $$slot; weaken($weak);
my $copy = $$slot;
{
    local $copy->[2] = 'temp';
    print 'inside=', $$slot->[2], '/', $$alias->[2], '/', $copy->[2], ' ';
}
print 'restored=', $$slot->[2], ' ';
undef $slot;
print 'first=', defined($weak) ? 'live' : 'gone', ' ';
undef $copy;
print 'copied=', defined($weak) ? 'live' : 'gone', ' ';
undef $alias;
print 'done=', defined($weak) ? 'live' : 'gone', "\n";
