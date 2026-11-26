my $original={x=>10,y=>40}; my $parent={child=>$original};
my $old=\$original->{x}; my $temporary;
{ local $parent->{child}{x}=20; $temporary=\$original->{x}; $$old=11;
  delete $original->{y}; $original->{z}=50;
  delete $original->{x}; $original->{x}=30;
  $parent->{child}={x=>99};
  print "$original->{x}|$parent->{child}{x}\n";
}
print "$original->{x}|",exists($original->{y})?'present':'absent',
  "|$original->{z}|$parent->{child}{x}|$$old|$$temporary\n";
