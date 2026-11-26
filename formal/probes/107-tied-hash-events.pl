{ package T;
  sub TIEHASH { bless { x=>'a' },shift }
  sub EXISTS { print "E$_[1] "; exists $_[0]{$_[1]} }
  sub FETCH { print "F$_[1] "; $_[0]{$_[1]} }
  sub STORE { print "S$_[1]=$_[2] "; $_[0]{$_[1]}=$_[2] }
  sub DELETE { print "D$_[1] "; delete $_[0]{$_[1]} }
}
tie my %h,'T';
{ local $h{x}='b'; print 'body '; }
print '| ';
{ local $h{z}='y'; print 'body '; }
print "\n";
