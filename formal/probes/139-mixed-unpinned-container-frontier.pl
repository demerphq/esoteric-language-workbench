use strict;
use warnings;
use builtin qw(weaken);
{
    package UnpinnedArray;
    sub DESTROY { print "D($_[0][2]) " }
}
my @foo = ('root', { bar => bless(['a', 'b', 'old'], 'UnpinnedArray') });
my $weak = $foo[1]{bar};
weaken($weak);
{
    local $foo[1]{bar}[2] = 'temp';
    $foo[1] = { bar => ['x', 'y', 'new'] };
    print 'inside=', $weak->[2], ' ';
}
print 'after=', defined($weak) ? 'live' : 'gone', '/', $foo[1]{bar}[2], "\n";
