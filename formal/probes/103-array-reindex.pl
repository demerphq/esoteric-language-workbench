my @a=(0,1,2,3); my $alias=\@a; my $old=\$a[2];
{ local $a[2]=20; shift @a; push @a,4; print join(',',@$alias),"\n"; }
print join(',',@a),"|$$old\n";
