use strict;
use warnings;
our ($strong, $weak);
sub visible { !defined $weak ? 'undef' : ref($weak) ? 'object' : $weak }
{
    package SavedWeakObject;
    sub DESTROY { print 'destroy/visible=', main::visible(), ' ' }
}
for my $drop (0, 1) {
    $strong = bless {}, 'SavedWeakObject';
    $weak = $strong;
    builtin::weaken($weak);
    print "drop=$drop ";
    {
        local $weak = 'temp';
        print 'body/visible=', visible(), ' ';
        undef $strong if $drop;
        print 'end-body ';
    }
    print 'restored=', visible(), ' weak=', builtin::is_weak($weak) ? 1 : 0, ' ';
    undef $strong unless $drop;
    print 'after=', visible(), "\n";
}
