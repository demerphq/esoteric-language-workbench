delete $ENV{PERL_FORMAL_LOCAL_TEST};
{ local $ENV{PERL_FORMAL_LOCAL_TEST}='inside';
  system($^X,'-e','print "$ENV{PERL_FORMAL_LOCAL_TEST}\n"')==0 or die "child failed";
}
print exists($ENV{PERL_FORMAL_LOCAL_TEST}) ? "present\n" : "absent\n";
