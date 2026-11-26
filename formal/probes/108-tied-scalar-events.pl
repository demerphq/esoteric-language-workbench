{ package T;
  sub TIESCALAR { bless { v=>10 },shift }
  sub FETCH { print "F($_[0]{v}) "; $_[0]{v} }
  sub STORE { print 'S(',defined($_[1])?$_[1]:'undef',') '; $_[0]{v}=$_[1] }
}
our $x; tie $x,'T';
{ local $x=20; print 'body '; }
print "\n";
my $old=\$x;
{ local $x=30; print $$old; print ' '; }
print "$x\n";
