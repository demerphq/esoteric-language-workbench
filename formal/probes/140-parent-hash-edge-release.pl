use strict;
use warnings;
use builtin qw(weaken);
sub exercise {
    my ($label, $keep_alias, $self, $localize) = @_;
    my @root = ('root', { bar => ['a', 'b', 'old'] });
    my $hash = $root[1]; weaken($hash);
    my $array = $root[1]{bar}; weaken($array);
    my $keep = $keep_alias ? $root[1] : undef;
    my $snapshot = sub {
        return (defined($hash) ? 'H' : '-') . (defined($array) ? 'A' : '-')
            . ':' . (defined($array) ? $array->[2] : '-')
            . '/' . $root[1]{bar}[2];
    };
    if ($localize) {
        local $root[1]{bar}[2] = 'temp';
        $root[1] = $self ? $root[1] : { bar => ['x', 'y', 'new'] };
        print "$label inside=", $snapshot->(), ' ';
    } else {
        $root[1] = { bar => ['x', 'y', 'new'] };
        print "$label inside=", $snapshot->(), ' ';
    }
    print 'after=', $snapshot->(), ' ';
    undef $keep;
    $root[1] = { bar => ['x', 'y', 'new'] } if $self;
    print 'released=', $snapshot->(), "\n";
}
exercise('plain', 0, 0, 1);
exercise('alias', 1, 0, 1);
exercise('self', 0, 1, 1);
exercise('no-frame', 0, 0, 0);
