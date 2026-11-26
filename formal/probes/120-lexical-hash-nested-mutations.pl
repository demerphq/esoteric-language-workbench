use strict;
use warnings;
my %foo = (bar => [1,2,3], other => 'original');
my $alias = \%foo;
my $old = $foo{bar};
my $escaped;
{
    local $foo{bar} = {a => 'b'};
    $escaped = \$foo{bar};
    {
        local $foo{bar} = [9];
        my $inner_cell = \$foo{bar};
        push @$old, 4;
        $alias->{other} = 'changed';
        $alias->{new} = 'kept';
        delete $foo{bar};
        $foo{bar} = {a => 'inner'};
        print 'inner:', $alias->{bar}{a}, ':', $$escaped->{a}, ':',
            join(',', @{$$inner_cell}), ':', join(',', @$old), "\n";
    }
    $alias->{bar}{a} = 'B';
    delete $foo{bar};
    $foo{bar} = {a => 'replacement'};
    print 'outer:', $foo{bar}{a}, ':', $$escaped->{a}, ':', $foo{other}, "\n";
}
print 'after:', ref($foo{bar}), ':', join(',', @{$foo{bar}}), ':',
    $$escaped->{a}, ':', $foo{other}, ':', $foo{new}, "\n";
$foo{bar} = [7];
print 'later:', join(',', @{$alias->{bar}}), ':', $$escaped->{a}, "\n";
