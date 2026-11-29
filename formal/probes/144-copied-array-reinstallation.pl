use strict;
use warnings;
use builtin qw(weaken);
{
    package ReinstalledArray;
    sub DESTROY { print "D($_[0][2]) " }
}
{
    my $replacement = ['x', 'y', 'new'];
    my @root = ('root', { bar => bless(['a', 'b', 'old'], 'ReinstalledArray') });
    my $weak = $root[1]{bar}; weaken($weak);
    my $entry = \$root[1]{bar};
    my $copy;
    {
        local $root[1]{bar}[2] = 'temp';
        $root[1] = { bar => $replacement };
        $copy = $$entry;
        $$entry = $replacement;
        print 'reinstall in=', $$entry->[2], '/', $weak->[2], ' ';
    }
    print 'out=', $copy->[2], ' ';
    $$entry = $copy;
    undef $copy;
    print 'recell=', $$entry->[2], '/', $weak->[2], ' ';
    undef $entry;
    print 'final=', defined($weak) ? 'live' : 'gone', '/', $root[1]{bar}[2], "\n";
}
{
    my $replacement = ['x', 'y', 'new'];
    my @root = ('root', { bar => bless(['a', 'b', 'old'], 'ReinstalledArray') });
    my $weak = $root[1]{bar}; weaken($weak);
    my $entry = \$root[1]{bar};
    $$entry = $$entry;
    print 'self=', $$entry->[2], '/', $weak->[2], ' ';
    $root[1] = { bar => $replacement };
    undef $entry;
    print 'final=', defined($weak) ? 'live' : 'gone', '/', $root[1]{bar}[2], "\n";
}
