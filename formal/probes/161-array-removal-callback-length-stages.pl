use strict;
use warnings;
use builtin qw(weaken);
our ($view, $label);
{
    package RemovalLength;
    sub DESTROY { print 'D/', scalar(@$main::view), ' '; }
}
for my $operation (qw(clear prefix1 prefix2 prefix3)) {
    for my $position (0 .. 2) {
        for my $retain (0, 1) {
            $label = "$operation/p$position/h$retain";
            my @array = qw(a b c);
            $array[$position] = bless [], 'RemovalLength';
            my $weak = $array[$position];
            weaken($weak);
            my $held = $retain ? $array[$position] : undef;
            $view = \@array;
            print "$label ";
            if ($operation eq 'clear') { @array = (); }
            elsif ($operation eq 'prefix1') { splice @array, 0, 1; }
            elsif ($operation eq 'prefix2') { splice @array, 0, 2; }
            else { splice @array, 0, 3; }
            print 'after=', scalar(@array), '/', join(',', map { ref($_) ? 'object' : $_ } @array),
                '/w', defined($weak) ? 1 : 0, ' ';
            undef $held;
            print 'held=w', defined($weak) ? 1 : 0, ' ';
            @array = ();
            print 'cleared=', scalar(@array), '/w', defined($weak) ? 1 : 0, "\n";
            undef $view;
        }
    }
}
