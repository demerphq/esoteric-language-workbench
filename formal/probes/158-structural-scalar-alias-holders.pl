use strict;
use warnings;
use feature 'refaliasing';
no warnings 'experimental::refaliasing';
use builtin qw(weaken);
{
    package StructuralScalarAlias;
    sub DESTROY { print "D($_[0][0]) "; }
}
{
    my @array = (bless(['saved'], 'StructuralScalarAlias'));
    my $weak = $array[0]; weaken($weak);
    my $reference = \$array[0];
    pop @array;
    print 'captured=', defined($weak) ? 'live' : 'gone', '/', scalar(@array), ' ';
    undef $reference;
    print 'released=', defined($weak) ? 'live' : 'gone', "\n";
}
{
    my (@array, $weak);
    {
        my $cell = bless(['saved'], 'StructuralScalarAlias');
        $weak = $cell; weaken($weak);
        \(@array[0,1]) = (\$cell, \$cell);
    }
    pop @array;
    print 'duplicate=', defined($weak) ? 'live' : 'gone', '/', scalar(@array), ' ';
    pop @array;
    print 'released=', defined($weak) ? 'live' : 'gone', "\n";
}
