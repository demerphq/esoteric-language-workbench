our $x=10; our @x=(11); our $y=20; our @y=(21); my $old=\$x;
{ local *x=*y; $x=22; print "$x|$y|$x[0]|$$old\n"; }
print "$x|$y|$x[0]|$$old\n";
{ local *x=\$y; print "$x|$x[0]\n"; }
