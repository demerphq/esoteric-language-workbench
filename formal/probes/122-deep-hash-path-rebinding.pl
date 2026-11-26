use strict;
use warnings;
my %root = (branch => {leaf => {bar => [1,2,3]}});
my $captured = $root{branch}{leaf};
{
    local $root{branch}{leaf}{bar} = {a => 'b'};
    $root{branch} = {leaf => {bar => [9]}};
    print 'inside:', ref($captured->{bar}), ':', $captured->{bar}{a}, ':',
        ref($root{branch}{leaf}{bar}), ':', join(',', @{$root{branch}{leaf}{bar}}), "\n";
}
print 'after:', ref($captured->{bar}), ':', join(',', @{$captured->{bar}}), ':',
    ref($root{branch}{leaf}{bar}), ':', join(',', @{$root{branch}{leaf}{bar}}), "\n";
