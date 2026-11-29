use strict;
use warnings;
use builtin qw(weaken);
{
    package SoleWrittenArray;
    sub DESTROY { print "D($_[0][2]) " }
}
for my $mode (qw(write undef text)) {
    my $replacement = ['x', 'y', 'new'];
    my @root = ('root', { bar => bless(['a', 'b', 'old'], 'SoleWrittenArray') });
    my $weak = $root[1]{bar}; weaken($weak);
    my $entry = \$root[1]{bar};
    $root[1] = { bar => $replacement };
    print "sole-$mode before=", $$entry->[2], ' ';
    $$entry = $mode eq 'undef' ? undef : $mode eq 'text' ? 'label' : $replacement;
    print 'post=', ref($$entry) ? $$entry->[2] : defined($$entry) ? $$entry : 'undef',
        '/', defined($weak) ? 'live' : 'gone', ' ';
    undef $entry;
    print 'final=', defined($weak) ? 'live' : 'gone', '/', $root[1]{bar}[2], "\n";
}
