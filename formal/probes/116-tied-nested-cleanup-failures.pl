{ package T;
  sub TIEHASH { bless {data=>{x=>'a',y=>'c'},fail=>$_[1]},shift }
  sub fail_at {
    my($self,$request,$point)=@_;
    for my $failure(@{$self->{fail}}) {
      die "$failure->[2]\n" if $failure->[0] eq $request && $failure->[1] eq $point;
    }
  }
  sub EXISTS { my($s,$k)=@_; print "E$k "; exists $s->{data}{$k} }
  sub FETCH { my($s,$k)=@_; print "F$k "; $s->{data}{$k} }
  sub STORE { my($s,$k,$v)=@_; my$r="S$k=$v"; print "$r ";
    $s->fail_at($r,'before'); $s->{data}{$k}=$v; $s->fail_at($r,'after'); }
  sub DELETE { my($s,$k)=@_; print "D$k "; $s->fail_at("D$k",'before'); delete $s->{data}{$k}; $s->fail_at("D$k",'after'); }
}
sub run_case {
  my($label,$fail)=@_; tie my %h,'T',$fail; my $object=tied(%h);
  print "$label: ";
  eval { local $h{x}='b'; local $h{z}='v'; local $h{y}='d'; print 'body '; die "body\n"; };
  my $error=$@; chomp $error;
  my $z=exists($object->{data}{z})?$object->{data}{z}:'absent';
  print "end=$error x=$object->{data}{x} y=$object->{data}{y} z=$z\n";
}
run_case('body',[]);
run_case('before', [['Sy=c','before','restore-y'],['Dz','before','restore-z'],['Sx=a','before','restore-x']]);
run_case('after', [['Sy=c','after','restore-y'],['Dz','after','restore-z'],['Sx=a','after','restore-x']]);
