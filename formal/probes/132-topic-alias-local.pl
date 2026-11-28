use strict;
use warnings;
our $_ = 'topic-base';
my @values = (1, 2);
my @captured;
for (@values) {
    push @captured, \$_;
    $_ += 10;
    {
        local $_ = 99;
        $_ += 1;
        print "local=$_ items=@values saved=${$captured[-1]}\n";
    }
    print "restored=$_ items=@values\n";
}
print "after=$_ items=@values captured=", join(',', map { $$_ } @captured), "\n";
my @mapped = map { $_ *= 2; $_ } @values;
my @selected = grep { $_ += 1; $_ > 23 } @values;
print "map=@mapped grep=@selected items=@values topic=$_\n";
