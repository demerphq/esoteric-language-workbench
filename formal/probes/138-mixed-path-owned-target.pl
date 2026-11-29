use strict;
use warnings;
use builtin qw(weaken);
{
    package MixedTracked;
    sub new { bless { name => $_[1] }, $_[0] }
    sub DESTROY { print "D($_[0]{name}) " }
}
sub visible { ref($_[0]) ? $_[0]{name} : $_[0] }
sub show_array { join ',', map { visible($_) } @{$_[0]} }
my $old_final = ['a', 'b', MixedTracked->new('c')];
my $old_hash = { bar => $old_final };
my $new_final = ['x', 'y', 'z'];
my $new_hash = { bar => $new_final };
my @foo = ('root', $old_hash);
my $root = \@foo;
my ($escaped, $weak);
{
    local $foo[1]{bar}[2] = MixedTracked->new('t');
    $escaped = \$foo[1]{bar}[2];
    $weak = $$escaped;
    weaken($weak);
    $foo[1] = $new_hash;
    print 'inside old=', show_array($old_final), ' new=', show_array($foo[1]{bar}), ' ';
}
print 'restored old=', show_array($old_final), ' new=', show_array($foo[1]{bar}), ' ';
undef $escaped;
print 'weak=', defined($weak) ? 'live' : 'gone', "\n";
$old_final->[2] = 'done';
{
    local $old_hash->{bar} = $new_final;
    {
        local $old_hash->{bar}[2] = MixedTracked->new('n');
        print 'nested=', show_array($new_final), ' ';
    }
    print 'inner-restored=', show_array($new_final), ' ';
}
print 'hash-restored=', show_array($old_hash->{bar}), "\n";
