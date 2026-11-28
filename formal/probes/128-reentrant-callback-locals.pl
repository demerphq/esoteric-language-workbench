use strict;
use warnings;
our (%plain, @array, $escaped, $active, $rethrow);
{
    package ReentrantTie;
    sub TIEHASH { bless { x => 'old', older => 'prior' }, shift }
    sub EXISTS { exists $_[0]{$_[1]} }
    sub FETCH {
        my ($self, $key) = @_;
        return $self->{$key} unless $key eq 'inner';
        local $main::plain{x} = 'nested';
        local $main::array[0] = 'nested-array';
        $main::escaped = \$main::plain{x};
        $main::plain{x} = 'nested-written';
        print "inner=$main::plain{x}:$main::array[0] ";
        die "inner-error\n";
    }
    sub STORE {
        my ($self, $key, $value) = @_;
        $self->{$key} = $value;
        return unless $main::active;
        if ($key eq 'older') {
            print "older=$main::plain{x}:$main::array[0] ";
            return;
        }
        local $main::plain{x} = 'callback';
        eval { my $value = $main::tied{inner}; };
        die "wrong inner failure\n" unless $@ eq "inner-error\n";
        print "caught=$main::plain{x}:$main::array[0] ";
        die "outer-error\n" if $main::rethrow;
    }
}
our %tied;
for my $mode (0, 1) {
    %plain = (x => 'base'); @array = ('arr');
    $active = 0; $rethrow = $mode; $escaped = undef;
    tie %tied, 'ReentrantTie';
    eval {
        local $plain{x} = 'outer';
        local $tied{older} = 'temporary-older';
        local $tied{x} = 'temporary';
        $active = 1;
    };
    my $error = $@;
    $error =~ s/\n\z//;
    $error = 'ok' unless length $error;
    print "end=$error escaped=$$escaped final=$plain{x}:$array[0]\n";
    untie %tied;
}
