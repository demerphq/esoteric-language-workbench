use strict;
use warnings;
use builtin qw(weaken);
{
    package NestedArgumentUnwind;
    use builtin qw(weaken);
    our ($original, $outer, $object);
    sub DESTROY {
        $original = \$_[0]; weaken($original);
        local $_[0] = 'outer';
        $outer = \$_[0]; weaken($outer);
        {
            local $_[0] = 'inner';
            @_ = ();
            print 'during=', defined($original) ? 1 : 0, '/',
              defined($outer) ? 1 : 0, '/', defined($object) ? 1 : 0,
              '/', scalar(@_), "\n";
            return;
        }
    }
}
my $object = bless([], 'NestedArgumentUnwind');
$NestedArgumentUnwind::object = $object; weaken($NestedArgumentUnwind::object);
undef $object;
print 'after=', defined($NestedArgumentUnwind::original) ? 1 : 0, '/',
  defined($NestedArgumentUnwind::outer) ? 1 : 0, '/',
  defined($NestedArgumentUnwind::object) ? 1 : 0, "\n";
