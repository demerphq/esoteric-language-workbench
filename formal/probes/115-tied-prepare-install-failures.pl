{ package T;
  sub TIEHASH { bless {data=>{x=>'a',y=>'c'},fail=>$_[1]},shift }
  sub fail_at {
    my($self,$request,$point)=@_;
    for my $failure(@{$self->{fail}}) {
      die "$failure->[2]\n" if $failure->[0] eq $request && $failure->[1] eq $point;
    }
  }
  sub EXISTS { my($s,$k)=@_; print "E$k "; $s->fail_at("E$k",'before'); exists $s->{data}{$k} }
  sub FETCH { my($s,$k)=@_; print "F$k "; $s->fail_at("F$k",'before'); $s->{data}{$k} }
  sub STORE { my($s,$k,$v)=@_; my$r='S'.$k.'='.(defined($v)?$v:'undef'); print "$r ";
    $s->fail_at($r,'before'); $s->{data}{$k}=$v; $s->fail_at($r,'after'); }
  sub DELETE { my($s,$k)=@_; print "D$k "; $s->fail_at("D$k",'before'); delete $s->{data}{$k}; $s->fail_at("D$k",'after'); }
}
sub run_case {
  my($label,$key,$value,$fail,$undef_initial)=@_;
  tie my %h,'T',$fail; my $object=tied(%h);
  $object->{data}{x}=undef if $undef_initial;
  print "$label: ";
  eval { local $h{$key}=$value; print 'body '; };
  my $error=$@; chomp $error;
  my $state=exists($object->{data}{$key}) ? (defined($object->{data}{$key})?$object->{data}{$key}:'undef') : 'absent';
  print 'end=',length($error)?$error:'normal'," $key=$state\n";
}
run_case('exists','x','b',[['Ex','before','exists']],0);
run_case('fetch','x','b',[['Fx','before','fetch']],0);
run_case('install','x','b',[['Sx=b','before','install']],0);
run_case('absent-install','z','v',[['Sz=v','after','install']],0);
run_case('existing-undef','x','b',[],1);
