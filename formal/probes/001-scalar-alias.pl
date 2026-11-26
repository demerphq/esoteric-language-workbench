our $x=10; my $old=\$x; my $temporary;
{ local $x=20; $temporary=\$x; $$old=11; print "$x|$$old|$$temporary\n"; }
print "$x|$$old|$$temporary\n";
