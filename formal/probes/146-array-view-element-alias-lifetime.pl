use strict;
use warnings;
use builtin qw(weaken);
{
    package ViewedArray;
    sub DESTROY { print "D($_[0][2]) " }
}
my $array = bless(['a', 'b', 'old'], 'ViewedArray');
my $weak = $array; weaken($weak);
my $element = \$array->[2];
{
    local $array->[2] = 'temp';
    print 'inside=', $array->[2], '/', $$element, ' ';
}
print 'restored=', $array->[2], ' ';
undef $array;
print 'after=', defined($weak) ? 'live' : 'gone', '/', $$element, ' ';
undef $element;
print 'done', "\n";
