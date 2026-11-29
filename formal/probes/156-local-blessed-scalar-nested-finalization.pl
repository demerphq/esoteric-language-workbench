use strict;
use warnings;
use builtin qw(weaken);
{
    package LocalScalarChild;
    sub DESTROY {
        print 'child(parentweak=', defined($LocalScalarParent::weak_parent) ? 1 : 0, ') ';
    }
    package LocalScalarParent;
    our ($weak_parent, $weak_child, $binding);
    sub DESTROY {
        print 'parent(binding=', $binding->(), ',child=', ref(${$_[0]}), ') ';
        ${$_[0]} = undef;
        print 'parent-end(childweak=', defined($weak_child) ? 1 : 0, ') ';
    }
}
my %hash = (key => 'original');
$LocalScalarParent::binding = sub { $hash{key} };
{
    local $hash{key} = bless([], 'LocalScalarChild');
    $LocalScalarParent::weak_child = $hash{key}; weaken($LocalScalarParent::weak_child);
    $LocalScalarParent::weak_parent = bless(\$hash{key}, 'LocalScalarParent');
    weaken($LocalScalarParent::weak_parent);
    print 'inside(parentweak=', defined($LocalScalarParent::weak_parent) ? 1 : 0, ') ';
}
print 'after=', $hash{key}, '/', defined($LocalScalarParent::weak_parent) ? 1 : 0, '/',
  defined($LocalScalarParent::weak_child) ? 1 : 0, "\n";
undef $LocalScalarParent::binding;
