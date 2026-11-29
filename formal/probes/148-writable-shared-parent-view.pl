use strict;
use warnings;
use builtin qw(weaken);
{
    package WritableViewedArray;
    sub DESTROY { print "D($_[0][2]) " }
}
sub make_cell {
    my $value = bless(['a', 'b', 'old'], 'WritableViewedArray');
    return \$value;
}
{
    my $slot = make_cell(); my $alias = $slot;
    my $weak = $$slot; weaken($weak);
    $$alias = undef;
    print 'clear=', defined($$slot) ? 'value' : 'undef', '/',
      defined($$alias) ? 'value' : 'undef', ' weak=', defined($weak) ? 'live' : 'gone', ' ';
    undef $slot; undef $alias;
    print "done\n";
}
{
    my $slot = make_cell(); my $alias = $slot;
    my $weak = $$slot; weaken($weak);
    my $copy = $$slot;
    {
        local $copy->[2] = 'temp';
        undef $copy;
        $$alias = 'replacement';
        print 'frame=', $$slot, '/', $weak->[2], ' ';
    }
    print 'after=', $$slot, '/', defined($weak) ? 'live' : 'gone', ' ';
    undef $slot; undef $alias;
    print "done\n";
}
{
    my $slot = make_cell(); my $alias = $slot;
    my $weak = $$slot; weaken($weak);
    my $copy = $$slot;
    $$alias = undef;
    $copy->[2] = 'committed';
    $$alias = $copy;
    print 'reinstall=', $$slot->[2], '/', $copy->[2], ' ';
    undef $copy; undef $slot; undef $alias;
    print 'done=', defined($weak) ? 'live' : 'gone', "\n";
}
{
    my $slot = make_cell(); my $alias = $slot;
    my $weak = $$slot; weaken($weak);
    $$alias = $$slot;
    print 'self=', ref($$slot) ? 'array' : 'other', '/', defined($weak) ? 'live' : 'gone', ' ';
    undef $slot; undef $alias;
    print 'done=', defined($weak) ? 'live' : 'gone', "\n";
}
