use strict;
use warnings;
use builtin qw(weaken);
our (@weak, @labels, $stage);
{
    package NegativeThreshold;
    sub DESTROY {
        # Shutdown order is deliberately outside this observation. END below
        # reports which weak referents still survive before global destruction.
        print "D($_[0][0])/$main::stage " unless ${^GLOBAL_PHASE} eq 'DESTRUCT';
    }
}
END {
    print 'END ';
    for my $index (0 .. $#labels) {
        print "$labels[$index]=", defined($weak[$index]) ? 'live' : 'gone', ' ';
    }
    print "\n";
}
for my $exceptional (0, 1) {
    for my $distance (1 .. 3) {
        for my $length (0 .. 4) {
            my $label = "d$distance/n$length/e$exceptional";
            print "$label ";
            my $observer = @weak;
            push @labels, $label;
            {
                my @array = qw(a b c);
                $array[-$distance] = bless [$label], 'NegativeThreshold';
                push @weak, $array[-$distance];
                weaken($weak[-1]);
                $stage = 'body';
                eval {
                    local $array[-$distance] = 'temporary';
                    @array = map { "v$_" } 1 .. $length;
                    $stage = 'restoring';
                    die "intentional\n" if $exceptional;
                };
                my $error = $@;
                print 'exit=', $error eq "intentional\n" ? 'throw' : $error eq '' ? 'normal' : 'other',
                    ' shape=', scalar(@array), '/', join(',', map { ref($_) ? 'object' : $_ } @array),
                    '/w', defined($weak[$observer]) ? 1 : 0, ' ';
                $stage = 'clear';
                @array = ();
                print 'cleared=w', defined($weak[$observer]) ? 1 : 0, ' ';
                $stage = 'lexical-exit';
            }
            print 'out=w', defined($weak[$observer]) ? 1 : 0, "\n";
        }
    }
}
