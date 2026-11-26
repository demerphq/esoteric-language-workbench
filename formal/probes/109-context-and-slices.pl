our $x; sub context { wantarray ? 'list' : 'scalar' }
{ local($x)=context(); print "$x\n"; }
{ local $x=context(); print "$x\n"; }
my %h=(a=>10,b=>11);
{ local @h{'a','b'}=(20,21); print "$h{a}|$h{b}\n"; }
print "$h{a}|$h{b}\n";
