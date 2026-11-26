use strict;
use warnings;
my %foo = (bar => [1,2,3]);
my $alias = \%foo;
my $old = $foo{bar};
{
    local $foo{bar} = {a => 'b'};
    print ref($alias->{bar}), ':', $alias->{bar}{a}, ':', join(',', @$old), "\n";
}
print ref($foo{bar}), ':', join(',', @{$foo{bar}}), "\n";
