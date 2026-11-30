use strict;
use warnings;
use builtin qw(weaken);
our (@cells, @objects, @labels, $stage);
{
    package RetainedScalarReferent;
    sub DESTROY {
        print "D($_[0][0])/$main::stage " unless ${^GLOBAL_PHASE} eq 'DESTRUCT';
    }
}
END {
    print 'END ';
    for my $index (0 .. $#labels) {
        print "$labels[$index]=", defined($cells[$index]) ? 1 : 0, '/',
            defined($objects[$index]) ? 1 : 0, ' ';
    }
    print "\n";
}
for my $exceptional (0, 1) {
    for my $write (0, 1) {
        my $label = "e$exceptional/w$write";
        my $observer = @labels;
        push @labels, $label;
        print "$label ";
        {
            my @array = ('a', bless([$label], 'RetainedScalarReferent'), 'c');
            $cells[$observer] = \$array[1];
            weaken($cells[$observer]);
            $objects[$observer] = $array[1];
            weaken($objects[$observer]);
            $stage = 'body';
            eval {
                local $array[-2] = 'temporary';
                @array = ();
                $stage = 'restore';
                die "intentional\n" if $exceptional;
            };
            print 'exit=', $@ eq "intentional\n" ? 'throw' : $@ eq '' ? 'normal' : 'other',
                ' restored=', defined($cells[$observer]) ? 1 : 0, '/', defined($objects[$observer]) ? 1 : 0, ' ';
        }
        print 'out=', defined($cells[$observer]) ? 1 : 0, '/', defined($objects[$observer]) ? 1 : 0, ' ';
        $stage = 'write-after-lexical-exit';
        ${$cells[$observer]} = undef if $write;
        print 'written=', defined($cells[$observer]) ? 1 : 0, '/', defined($objects[$observer]) ? 1 : 0, "\n";
    }
}
