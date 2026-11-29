use strict;
use warnings;
use builtin qw(weaken);
{
    package RetainedBlessedScalar;
    sub DESTROY { print "Dscalar(${$_[0]}) "; }
}
{
    my $weak;
    {
        my $value = 'original';
        my $reference = bless(\$value, 'RetainedBlessedScalar');
        $weak = $reference; weaken($weak);
        undef $reference;
        print 'retained=', defined($weak) ? 1 : 0, '/', ref($weak), ' ';
        $value = 'changed';
        print "value=$value ";
    }
    print 'after=', defined($weak) ? 1 : 0, "\n";
}
{
    package NestedScalarChild;
    sub DESTROY {
        print 'Dchild(parent=', defined($NestedScalarParent::weak_parent) ? 1 : 0, ') ';
    }
    package NestedScalarParent;
    our ($weak_parent, $weak_child);
    sub DESTROY {
        print 'Dparent(child=', ref(${$_[0]}), ') ';
        ${$_[0]} = undef;
        print 'returnparent(child=', defined($weak_child) ? 1 : 0, ') ';
    }
}
{
    {
        my $value = bless([], 'NestedScalarChild');
        $NestedScalarParent::weak_child = $value; weaken($NestedScalarParent::weak_child);
        my $reference = bless(\$value, 'NestedScalarParent');
        $NestedScalarParent::weak_parent = $reference; weaken($NestedScalarParent::weak_parent);
        undef $reference;
        print 'unalias=', ref($NestedScalarParent::weak_parent), ' ';
    }
    print 'outside=', defined($NestedScalarParent::weak_parent) ? 1 : 0, '/',
      defined($NestedScalarParent::weak_child) ? 1 : 0, "\n";
}
