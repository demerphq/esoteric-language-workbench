our $x=10; my $hard=\$x;
eval { local $$hard=20; }; print $@ ? "hard-ref-rejected\n" : "wrong\n";
my $symbolic='main::x';
{ no strict 'refs'; local $$symbolic=20; print "$x\n"; }
print "$x\n";
my $hash={x=>10};
{ local $hash->{x}=20; print "$hash->{x}\n"; }
print "$hash->{x}\n";
