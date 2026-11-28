use strict;
use warnings;
our ($slot, $weak);
$slot = 'base';
{
    package WeakLifetimeObject;
    sub DESTROY {
        my ($self) = @_;
        my $alive = defined $main::weak ? 'live' : 'cleared';
        print "destroy/slot=$main::slot weak=$alive ";
    }
}
sub weak_state { defined $weak ? 'live' : 'cleared' }
for my $mode ('weak-only', 'strong-copy', 'weaken-last') {
    my $held;
    $weak = undef;
    print "$mode ";
    {
        local $slot = bless {}, 'WeakLifetimeObject';
        $weak = $slot;
        builtin::weaken($weak);
        $held = $weak unless $mode eq 'weak-only';
        print 'body ';
    }
    print 'scope weak=', weak_state(), ' ';
    if ($mode eq 'strong-copy') {
        undef $held;
    } elsif ($mode eq 'weaken-last') {
        builtin::weaken($held);
        die "weakened last alias survived\n" if defined $held;
    }
    print 'after weak=', weak_state(), "\n";
}
