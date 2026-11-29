use strict;
use warnings;
use builtin qw(weaken);
my @root = ('root', { bar => ['a', 'b', 'old'] });
my $hash = $root[1]; weaken($hash);
my $array = $root[1]{bar}; weaken($array);
my $entry = \$root[1]{bar};
my $snapshot = sub {
    return (defined($hash) ? 'H' : '-') . (defined($array) ? 'A' : '-')
        . ':' . (defined($array) ? $array->[2] : '-')
        . '/' . $root[1]{bar}[2];
};
{
    local $root[1]{bar}[2] = 'temp';
    $root[1] = { bar => ['x', 'y', 'new'] };
    print 'inside=', $snapshot->(), ' ';
}
print 'after=', $snapshot->(), ' ';
undef $entry;
print 'released=', $snapshot->(), "\n";
