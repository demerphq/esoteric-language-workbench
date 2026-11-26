use strict;
use warnings;
{ package T;
  sub TIEHASH { bless {data=>{x=>'a'},install=>$_[1],restore=>$_[2]},shift }
  sub EXISTS { my($s,$k)=@_; print "E$k "; exists $s->{data}{$k} }
  sub FETCH { my($s,$k)=@_; print "F$k "; $s->{data}{$k} }
  sub STORE {
    my($s,$k,$v)=@_; print "S$k=$v ";
    my $stage=$v eq 'b' ? 'install' : 'restore';
    die "$stage\n" if $s->{$stage} eq 'before';
    $s->{data}{$k}=$v;
    die "$stage\n" if $s->{$stage} eq 'after';
  }
  sub DELETE {
    my($s,$k)=@_; print "D$k ";
    die "restore\n" if $s->{restore} eq 'before';
    delete $s->{data}{$k};
    die "restore\n" if $s->{restore} eq 'after';
  }
}
for my $key ('x','z') {
  for my $install ('before','after') {
    for my $restore ('before','after') {
      tie my %h,'T',$install,$restore;
      my $object=tied %h;
      print "$key-$install-$restore: ";
      eval { local $h{$key}='b'; print 'body '; };
      my $error=$@; chomp $error;
      my $state=exists($object->{data}{$key})?$object->{data}{$key}:'absent';
      print "end=$error $key=$state\n";
    }
  }
}
