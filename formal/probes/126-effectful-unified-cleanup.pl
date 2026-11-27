use strict;
use warnings;
{
    package T;
    sub TIEHASH { bless {data => {x=>'old'}, hash=>$_[1], array=>$_[2], unwinding=>0}, shift }
    sub EXISTS { exists $_[0]{data}{$_[1]} }
    sub FETCH { $_[0]{data}{$_[1]} }
    sub STORE {
        my ($self,$key,$value)=@_;
        print "S$key=$value " if $self->{unwinding};
        $self->{data}{$key}=$value;
        if ($self->{unwinding}) {
            print "seen-store:$self->{hash}{x}:$self->{array}[0] ";
            die "store-error\n";
        }
    }
    sub DELETE {
        my ($self,$key)=@_;
        print "D$key " if $self->{unwinding};
        my $value=delete $self->{data}{$key};
        if ($self->{unwinding}) {
            print "seen-delete:$self->{hash}{x}:$self->{array}[0] ";
            $self->{hash}{x}='outer-written';
            die "delete-error\n";
        }
        return $value;
    }
}
my %h=(x=>'base');
my @a=('arr');
tie my %t,'T',\%h,\@a;
my $backend=tied %t;
my $outer;
eval {
    local $h{x}='outer';
    $outer=\$h{x};
    local $t{x}='temp';
    local $a[0]='mid';
    local $t{z}='new';
    local $h{x}='deep';
    $backend->{unwinding}=1;
    print 'body ';
    die "body-error\n";
};
my $error=$@; chomp $error;
my $presence=exists($backend->{data}{z})?'present':'absent';
print "end=$error ordinary=$h{x} array=$a[0] escaped=$$outer backend=$backend->{data}{x} z=$presence\n";
