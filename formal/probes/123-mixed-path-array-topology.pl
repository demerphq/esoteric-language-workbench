use strict;
use warnings;
my %foo = (bar => [{baz => [1,2,3]}]);
my $captured = $foo{bar}[0];
{
    local $foo{bar}[0]{baz} = {a => 'b'};
    unshift @{$foo{bar}}, {baz => [9]};
    print 'inside:', ref($captured->{baz}), ':', $captured->{baz}{a}, ':',
        ref($foo{bar}[0]{baz}), ':', join(',', @{$foo{bar}[0]{baz}}), "\n";
}
print 'after:', ref($captured->{baz}), ':', join(',', @{$captured->{baz}}), ':',
    ref($foo{bar}[0]{baz}), ':', join(',', @{$foo{bar}[0]{baz}}), "\n";
