use strict;
use warnings;
use builtin qw(weaken);
our ($cell, $object);
{
    package OlderRestoreValue;
    sub DESTROY { print 'D ' unless ${^GLOBAL_PHASE} eq 'DESTRUCT'; }
}
END {
    print 'END=', defined($cell) ? 1 : 0, '/', defined($object) ? 1 : 0, "\n";
}
{
    my @array = ('a', bless([], 'OlderRestoreValue'), 'c');
    $cell = \$array[1]; weaken($cell);
    $object = $array[1]; weaken($object);
    {
        local $array[0] = 'outer';
        {
            local $array[-2] = 'inner';
            @array = ();
        }
        print 'inner=', scalar(@array), '/', defined($cell) ? 1 : 0, '/', defined($object) ? 1 : 0, ' ';
    }
    print 'older=', scalar(@array), '/', $array[0], '/', defined($cell) ? 1 : 0, '/', defined($object) ? 1 : 0, ' ';
    @array = ();
    print 'clear=', scalar(@array), '/', defined($cell) ? 1 : 0, '/', defined($object) ? 1 : 0, ' ';
}
print 'out=', defined($cell) ? 1 : 0, '/', defined($object) ? 1 : 0, "\n";
