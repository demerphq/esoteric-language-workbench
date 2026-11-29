use strict;
use warnings;
use builtin qw(weaken);
{
    package WrittenArray;
    sub DESTROY { print "D($_[0][2]) " }
}
sub exercise {
    my ($mode) = @_;
    my $replacement = ['x', 'y', 'new'];
    my @root = ('root', { bar => bless(['a', 'b', 'old'], 'WrittenArray') });
    my $weak = $root[1]{bar}; weaken($weak);
    my $entry = \$root[1]{bar};
    my ($copy, $second);
    {
        local $root[1]{bar}[2] = 'temp';
        $root[1] = { bar => $replacement };
        $copy = $$entry if $mode eq 'copy' || $mode eq 'duplicate';
        $second = $copy if $mode eq 'duplicate';
        $$entry = $mode eq 'undef' ? undef : $mode eq 'text' ? 'label' : $replacement;
        print "$mode in=", ref($$entry) ? $$entry->[2] : defined($$entry) ? $$entry : 'undef',
            '/', $weak->[2], '/', $root[1]{bar}[2], '/', defined($copy) ? $copy->[2] : '-', ' ';
    }
    print 'out=', defined($weak) ? $weak->[2] : 'gone', ' ';
    undef $entry;
    print 'cellgone=', defined($weak) ? $weak->[2] : 'gone', '/copy=', defined($copy) ? $copy->[2] : '-', ' ';
    if ($mode eq 'duplicate') {
        undef $second;
        print 'one=', $copy->[2], ' ';
    }
    undef $copy;
    print 'final=', defined($weak) ? 'live' : 'gone', '/', $root[1]{bar}[2], "\n";
}
exercise($_) for qw(write copy duplicate undef text);
