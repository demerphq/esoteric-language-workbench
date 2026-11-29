use strict;
use warnings;
use builtin qw(weaken);
{
    package TrackedBarArray;
    sub DESTROY { print "D($_[0][2]) " }
}
sub exercise {
    my ($mode) = @_;
    my @root = ('root', { bar => bless(['a', 'b', 'old'], 'TrackedBarArray') });
    my $weak = $root[1]{bar}; weaken($weak);
    my $entry = \$root[1]{bar};
    my $other = $mode eq 'duplicate' ? $entry : undef;
    {
        local $root[1]{bar}[2] = 'temp';
        $root[1] = { bar => ['x', 'y', 'new'] };
        print "$mode inside=", $$entry->[2], ' ';
        if ($mode eq 'early') {
            undef $entry;
            print 'dropped=', $weak->[2], ' ';
        } elsif ($mode eq 'duplicate') {
            undef $entry;
            print 'remaining=', $$other->[2], ' ';
        }
    }
    print 'restored=', defined($weak) ? $weak->[2] : 'gone', ' ';
    undef $entry;
    undef $other;
    print 'final=', defined($weak) ? 'live' : 'gone', '/', $root[1]{bar}[2], "\n";
}
exercise('early');
exercise('late');
exercise('duplicate');
{
    my @root = ('root', { bar => bless(['a', 'b', 'old'], 'TrackedBarArray') });
    my $weak = $root[1]{bar}; weaken($weak);
    my $entry = \$root[1]{bar};
    print 'before-hash saved=', $$entry->[2], ' ';
    undef $entry;
    {
        local $root[1]{bar}[2] = 'temp';
        $root[1] = { bar => ['x', 'y', 'new'] };
        print 'inside=', $weak->[2], ' ';
    }
    print 'final=', defined($weak) ? 'live' : 'gone', '/', $root[1]{bar}[2], "\n";
}
