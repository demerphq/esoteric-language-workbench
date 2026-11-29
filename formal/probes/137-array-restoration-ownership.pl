use strict;
use warnings;
{
    package ArrayTracked;
    sub new { bless { name => $_[1] }, $_[0] }
    sub DESTROY { print "D($_[0]{name}) " }
}
sub visible { ref($_[0]) ? $_[0]{name} : $_[0] }
my @a = ('a', 'b', ArrayTracked->new('c'));
{
    local $a[-2] = ArrayTracked->new('t');
    push @a, 'd';
    print 'inside ';
}
print 'outside=', join(',', map { visible($_) } @a), ' ';
$a[1] = 'done';
print "after\n";
my @b = ('a', 'b');
{
    local $b[0] = ArrayTracked->new('s');
    shift @b;
    print 'shifted ';
}
print 'restored=', join(',', map { visible($_) } @b), "\n";
my @d = ('a', 'b', ArrayTracked->new('c'));
{
    local $d[1] = ArrayTracked->new('t');
    shift @d;
    print 'positive-inside ';
}
print 'positive-outside=', join(',', map { visible($_) } @d), ' ';
$d[0] = 'done';
print "positive-after\n";
