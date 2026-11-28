use strict;
use warnings;
our $slot = 'base';
{
    package AliasedCellObject;
    sub DESTROY { print "destroy/visible=$main::slot " }
}
for my $mode ('drop', 'write') {
    my ($a, $b, $copy);
    print "mode=$mode ";
    {
        local $slot = bless {}, 'AliasedCellObject';
        $a = \$slot;
        $b = $a;
        $copy = $slot;
    }
    print "restored=$slot ";
    if ($mode eq 'drop') {
        undef $a; print 'drop-a ';
        undef $copy; print 'drop-copy ';
        undef $b; print 'drop-b ';
    } else {
        undef $copy; print 'drop-copy ';
        $$a = 'edited';
        print "edited=$$a:$$b ";
        undef $a; print 'drop-a ';
        undef $b; print 'drop-b ';
    }
    print "after\n";
}
