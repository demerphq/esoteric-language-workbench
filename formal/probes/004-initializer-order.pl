our $x=10; my $old=\$x;
{ local $x=do { print "$x\n"; $x=11; 20 }; print "$x|$$old\n"; }
print "$x\n";
