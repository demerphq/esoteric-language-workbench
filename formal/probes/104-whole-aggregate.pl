our @a=(10); my $old=\@a; my $temporary;
{ local @a=(20); $temporary=\@a; $old->[0]=11; print "$a[0]|$old->[0]|$temporary->[0]\n"; }
print "$a[0]|$old->[0]|$temporary->[0]\n";
