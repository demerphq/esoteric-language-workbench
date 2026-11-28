use strict;
use warnings;
our ($strong, $weak);
{
    package BuriedCellObject;
    sub DESTROY { print "destroy/visible=$main::weak " }
}
$strong = bless {}, 'BuriedCellObject';
$weak = $strong;
builtin::weaken($weak);
my $saved_cell = \$weak;
{
    local $weak = 'temp';
    $$saved_cell = 'edited-saved';
    undef $strong;
    print "inside=$weak saved=$$saved_cell ";
}
print "restored=$weak weak=", builtin::is_weak($weak) ? 1 : 0, "\n";
