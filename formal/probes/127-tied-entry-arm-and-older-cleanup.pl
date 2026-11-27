use strict;
use warnings;
{
    package T;
    sub TIEHASH { bless {data=>{x=>'old'}, mode=>$_[1], active=>0, restores=>0}, shift }
    sub EXISTS {
        my ($self,$key)=@_;
        print "E$key " if $self->{active};
        die "exists\n" if $self->{active} && $self->{mode} eq 'exists';
        exists $self->{data}{$key};
    }
    sub FETCH {
        my ($self,$key)=@_;
        print "F$key " if $self->{active};
        die "fetch\n" if $self->{active} && $self->{mode} eq 'fetch';
        $self->{data}{$key};
    }
    sub STORE {
        my ($self,$key,$value)=@_;
        print "S$key=$value " if $self->{active};
        die "install\n" if $self->{active} && $value eq 'temp' && $self->{mode} eq 'before';
        $self->{data}{$key}=$value;
        die "install\n" if $self->{active} && $value eq 'temp' && $self->{mode} eq 'after';
        if ($self->{active} && $value eq 'old') {
            $self->{restores}++;
            die ($self->{restores} == 1 ? "restore-first\n" : "restore-older\n");
        }
    }
    sub DELETE { delete $_[0]{data}{$_[1]} }
}
for my $mode ('exists','fetch','before','after','body') {
    tie my %t,'T',$mode;
    my $backend=tied %t;
    print "$mode: ";
    eval {
        local $t{x}='old';
        $backend->{active}=1;
        local $t{x}='temp';
        print 'body ';
        die "body-error\n";
    };
    my $error=$@; chomp $error;
    print "end=$error backend=$backend->{data}{x} restores=$backend->{restores}\n";
}
