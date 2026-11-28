use strict;
use warnings;
our ($strong, $weak);
sub visible { defined $weak ? 'object' : 'undef' }
{
    package SameTargetObject;
    sub DESTROY {
        print 'destroy/visible=', main::visible(), ' weak=', builtin::is_weak($main::weak) ? 1 : 0, ' ';
    }
}
$strong = bless {}, 'SameTargetObject';
$weak = $strong;
builtin::weaken($weak);
{
    local $weak = $strong;
    undef $strong;
    print 'inside=', visible(), ' weak=', builtin::is_weak($weak) ? 1 : 0, ' ';
}
print 'after=', visible(), ' weak=', builtin::is_weak($weak) ? 1 : 0, "\n";
