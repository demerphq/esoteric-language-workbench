'one' =~ /(one)/;
eval { local $1='two'; };
print $@ ? "readonly-rejected\n" : "wrong\n";
print "$1\n";
