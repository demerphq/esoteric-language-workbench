use strict;
use warnings;
use builtin qw(weaken);
{
    package NestedLocalChild;
    use builtin qw(weaken);
    our $weak_argument;
    sub DESTROY {
        $weak_argument = \$_[0]; weaken($weak_argument);
        local $_[0] = 'temporary';
        @_ = ();
        print 'child=', defined($NestedLocalParent::weak_parent) ? 1 : 0, '/',
          defined($weak_argument) ? 1 : 0, '/', scalar(@_), ' ';
        return;
    }
    package NestedLocalParent;
    our ($weak_parent, $weak_child, $binding);
    sub DESTROY {
        print 'parent=', $binding->(), ' ';
        ${$_[0]} = undef;
        print 'returned=', defined($weak_parent) ? 1 : 0, '/',
          defined($weak_child) ? 1 : 0, '/', defined($NestedLocalChild::weak_argument) ? 1 : 0, ' ';
    }
}
my %hash = (key => 'original');
$NestedLocalParent::binding = sub { $hash{key} };
{
    local $hash{key} = bless([], 'NestedLocalChild');
    $NestedLocalParent::weak_child = $hash{key}; weaken($NestedLocalParent::weak_child);
    $NestedLocalParent::weak_parent = bless(\$hash{key}, 'NestedLocalParent');
    weaken($NestedLocalParent::weak_parent);
    print 'inside=', defined($NestedLocalParent::weak_parent) ? 1 : 0, ' ';
}
print 'after=', $hash{key}, '/', defined($NestedLocalParent::weak_parent) ? 1 : 0, '/',
  defined($NestedLocalParent::weak_child) ? 1 : 0, "\n";
undef $NestedLocalParent::binding;
