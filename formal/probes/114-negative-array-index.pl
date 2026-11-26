my @a=(0,1,2,3);
{ local $a[-2]=20; push @a,4; print join(',',@a),"\n"; }
print join(',',@a),"\n";
