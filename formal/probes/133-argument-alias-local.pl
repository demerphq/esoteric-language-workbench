use strict;
use warnings;
my $caller = 10;
my ($old, $temporary);
sub aliases {
    $old = \$_[0];
    $_[0] += 1;
    print "entry=@_ caller=$caller\n";
    {
        local $_[0] = 99;
        $temporary = \$_[0];
        $_[1] += 2;
        print "local=@_ caller=$caller old=$$old\n";
    }
    print "restored=@_ caller=$caller old=$$old temporary=$$temporary\n";
    @_ = (42, 50);
    $_[0] += 1;
    print "replaced=@_ caller=$caller old=$$old\n";
}
aliases($caller, $caller);
$$old += 3;
$$temporary += 4;
print "escaped caller=$caller old=$$old temporary=$$temporary\n";
