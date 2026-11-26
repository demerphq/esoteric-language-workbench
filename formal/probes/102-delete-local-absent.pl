my %h=(x=>10); my $alias=\%h;
{ my $old=delete local $h{x}; print "$old|",exists($alias->{x})?1:0,"\n"; $h{x}=20; }
print "$h{x}\n";
{ local $h{missing}=30; print "$alias->{missing}\n"; }
print exists($h{missing})?"present\n":"absent\n";
