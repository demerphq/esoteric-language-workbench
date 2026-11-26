use strict;
use warnings;
my %foo = (bar => undef);
my $old = \$foo{bar};
$foo{bar} = 'base';
print 'present:', $$old, "\n";
my ($temporary, $replacement);
{
    local $foo{bar} = 'temp';
    $temporary = \$foo{bar};
    delete $foo{bar};
    $foo{bar} = 'replacement';
    $replacement = \$foo{bar};
    $$old = 'base+';
    $$temporary = 'temp+';
    print 'inside:', $foo{bar}, ':', $$old, ':', $$temporary, "\n";
}
print 'after:', $foo{bar}, ':', $$replacement, ':', $$temporary, "\n";
my $absent;
{
    local $foo{missing} = undef;
    $absent = \$foo{missing};
    print 'absent-in:', exists($foo{missing}) ? 'present' : 'absent', ':',
        defined($foo{missing}) ? 'defined' : 'undef', "\n";
}
$$absent = 'escaped';
print 'absent-out:', exists($foo{missing}) ? 'present' : 'absent', ':', $$absent, "\n";
