#!/usr/bin/env perl
use strict;
use warnings;

# Pandoc's ms writer ignores HTML page classes. Give this two-section brief
# an explicit second page and readable A4 margins in the PDF renderer too.
local $/;
my $document = <STDIN>;
$document =~ s/^\.nr LL 5\.5i$/.nr LL 6.6i/m or die "Missing text-width setting\n";
$document =~ s/^\.nr PO 1\.25i$/.nr PO 0.7i/m or die "Missing left margin\n";
$document =~ s/^\.nr HM 1\.25i$/.nr HM 0.65i/m or die "Missing top margin\n";
$document =~ s/^\.nr FM 1\.25i$/.nr FM 0.65i/m or die "Missing bottom margin\n";
my $sections = 0;
$document =~ s/^\.SH 1$/(++$sections > 1 ? ".bp\n" : "") . '.SH 1'/gme;
die "Expected two summary sections, got $sections\n" unless $sections == 2;
print $document;
