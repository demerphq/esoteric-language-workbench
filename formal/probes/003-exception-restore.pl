our $x=10; my $old=\$x; my $temporary;
eval { local $x=20; $temporary=\$x; $$old=11; die "stop\n"; };
print "$x|$$old|$$temporary\n";
print $@ eq "stop\n" ? "thrown\n" : "wrong\n";
