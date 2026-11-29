use strict;
use warnings;
use builtin qw(weaken);
{
    package MixedLifetimeArray;
    sub DESTROY { print "D($_[0][2]) " }
}
my %hash = (bar => bless(['a', 'b', 'old'], 'MixedLifetimeArray'));
my $oldcell = \$hash{bar};
my $weak = $hash{bar}; weaken($weak);
{
    local $hash{bar}[2] = 'outer';
    {
        local $hash{bar} = 'inner';
        $$oldcell = 'changed';
        print 'in=', $hash{bar}, '/', $$oldcell, '/', $weak->[2], ' ';
    }
    print 'middle=', $hash{bar}, '/', $weak->[2], ' ';
}
print 'after=', $hash{bar}, '/', defined($weak) ? 'live' : 'gone', "\n";
