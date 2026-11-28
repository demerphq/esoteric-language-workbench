use strict;
use warnings;
our $slot = 'base';
{
    package LifetimeObject;
    sub DESTROY {
        my ($self) = @_;
        my $visible = ref($main::slot) ? $main::slot->{name} : $main::slot;
        print "destroy=$self->{name}/slot=$visible ";
    }
}
for my $aliases (0, 1, 2) {
    for my $fail (0, 1) {
        my @held;
        print "aliases=$aliases fail=$fail ";
        eval {
            local $slot = bless { name => 'temp' }, 'LifetimeObject';
            push @held, $slot for 1 .. $aliases;
            print 'body ';
            die "body-error\n" if $fail;
        };
        die "unexpected outcome\n" unless $@ eq ($fail ? "body-error\n" : '');
        print $fail ? 'caught ' : 'normal ';
        for my $index (1 .. $aliases) {
            shift @held;
            print "drop=$index ";
        }
        print "after\n";
    }
}
$slot = bless { name => 'saved' }, 'LifetimeObject';
{
    local $slot = bless { name => 'temp' }, 'LifetimeObject';
    print 'saved-owner body ';
}
print 'restored ';
$slot = 'base';
print "after\n";
