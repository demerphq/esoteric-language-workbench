use strict;
use warnings;
use builtin qw(weaken);
our ($cell, $object);
{
    package RemovedScalar;
    sub DESTROY { print "D($_[0][0])=", defined($main::cell) ? 1 : 0, '/', defined($main::object) ? 1 : 0, ' '; }
}
for my $operation (qw(pop shift splice clear)) {
    my @array = (bless([$operation], 'RemovedScalar'));
    $cell = \$array[0]; weaken($cell);
    $object = $array[0]; weaken($object);
    if ($operation eq 'pop') { pop @array; }
    elsif ($operation eq 'shift') { shift @array; }
    elsif ($operation eq 'splice') { splice @array, 0, 1; }
    else { @array = (); }
    print 'after=', defined($cell) ? 1 : 0, '/', defined($object) ? 1 : 0, "\n";
}
