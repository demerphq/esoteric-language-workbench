use strict;
use warnings;
my @a = ('a','old','c');
my $old = \$a[-2];
my $temporary;
{
    local $a[-2] = 'temp';
    $temporary = \$a[-2];
    unshift @a, 'head';
    push @a, 'tail';
    $$old = 'old+';
    print 'inside:', join(',', @a), ':', $$old, ':', $$temporary, "\n";
}
print 'after:', join(',', @a), ':', $$old, ':', $$temporary, "\n";
$$temporary = 'temp+';
print 'escaped:', join(',', @a), "\n";
