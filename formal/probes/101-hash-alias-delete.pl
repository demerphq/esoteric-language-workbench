my %h=(x=>10); my $container=\%h; my $old=\$h{x}; my $temporary;
{ local $h{x}=20; $temporary=\$h{x}; $$old=11;
  print "$container->{x}|$$old|$$temporary\n";
  delete $h{x}; $h{x}=30;
}
print "$h{x}|$$old|$$temporary\n";
