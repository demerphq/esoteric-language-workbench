use strict;
use warnings;
my %h = (x => 'old0');
my @a = ('outer0','outer1');
my @b = ('inner0');
my $old_h = \$h{x};
my $old_a = \$a[-1];
my $old_b = \$b[0];
my ($outer_ref, $mid_ref, $deep_ref, $inner_ref);
{
    local $h{x} = 'outer';
    $outer_ref = \$h{x};
    eval {
        local $a[-1] = 'mid';
        $mid_ref = \$a[-1];
        local $h{x} = 'deep';
        $deep_ref = \$h{x};
        local $b[0] = 'inner';
        $inner_ref = \$b[0];
        $$old_h = 'old0+';
        $$old_a = 'outer1+';
        $$old_b = 'inner0+';
        print 'body:', join('|', $h{x}, $a[-1], $b[0]), "\n";
        die "unwind\n";
    };
    my $error=$@; chomp $error;
    print 'caught:', join('|', $error, $h{x}, $a[-1], $b[0]), "\n";
}
print 'after:', join('|', $h{x}, $a[-1], $b[0], $$deep_ref, $$mid_ref,
    $$inner_ref, $$outer_ref), "\n";
