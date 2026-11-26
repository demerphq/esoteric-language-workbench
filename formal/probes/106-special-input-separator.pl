my $text="a:b:c";
open my $fh,'<',\$text or die $!;
{ local $/=':'; print scalar(<$fh>),"\n"; }
{ local $/; print scalar(<$fh>),"\n"; }
print $/ eq "\n" ? "restored\n" : "wrong\n";
