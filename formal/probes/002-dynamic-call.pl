our $x=10; sub read_x { $x }
{ local $x=20; print read_x(),"\n"; }
print read_x(),"\n";
