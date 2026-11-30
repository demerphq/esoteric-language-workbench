use strict;
use warnings;
use builtin qw(weaken);
our $view;
{
    package SparseRemovalLength;
    sub DESTROY { print 'D/', scalar(@$main::view), ' '; }
}
for my $count (1 .. 3) {
    for my $position (0 .. 2) {
        my @array;
        $#array = 2;
        $array[$position] = bless [], 'SparseRemovalLength';
        my $weak = $array[$position];
        weaken($weak);
        $view = \@array;
        print "prefix$count/p$position ";
        splice @array, 0, $count;
        print 'after=', scalar(@array), '/', join(',', map {
            !exists($array[$_]) ? 'hole' : ref($array[$_]) ? 'object' : 'undef'
        } 0 .. $#array), '/w', defined($weak) ? 1 : 0, ' ';
        @array = ();
        print 'cleared=', scalar(@array), '/w', defined($weak) ? 1 : 0, "\n";
        undef $view;
    }
}
