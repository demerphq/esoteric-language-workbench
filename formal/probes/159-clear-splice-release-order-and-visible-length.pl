use strict;
use warnings;
our $view;
{
    package ClearShape;
    sub DESTROY { print "D($_[0][0])/", scalar(@$main::view), ' '; }
}
{
    my @array = map { bless([$_], 'ClearShape') } qw(a b c);
    $view = \@array;
    print 'clear ';
    @array = ();
    print 'after=', scalar(@array), "\n";
    undef $view;
}
{
    my @array = map { bless([$_], 'ClearShape') } qw(a b c);
    $view = \@array;
    print 'splice ';
    splice @array, 0, 3;
    print 'after=', scalar(@array), "\n";
    undef $view;
}
