#!/usr/bin/env perl
use strict;
use warnings;
use Cwd qw(abs_path);
use Digest::SHA qw(sha256_hex);
use File::Basename qw(dirname basename);
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP;
use MIME::Base64 qw(encode_base64);
use POSIX qw(WNOHANG);
use Time::HiRes qw(time sleep);

my $root=dirname(dirname(abs_path(__FILE__)));
my $mode=shift(@ARGV)//'';
my ($perl,$output,$model);
GetOptions('perl=s'=>\$perl,'output=s'=>\$output,'model=s'=>\$model) or die "Invalid options\n";
die "Usage: oracle.pl capture|check|integrity --output FILE [--perl PATH] [--model EXE]\n"
    unless $mode=~/\A(?:capture|check|integrity)\z/ && defined($output) && !@ARGV;
my $json=JSON::PP->new->canonical->pretty;
sub bytes { open my $f,'<:raw',$_[0] or die "$_[0]: $!\n"; local $/; <$f>//'' }
sub run {
    my ($exe,@args)=@_;
    my $dir=tempdir(CLEANUP=>1);
    my $pid=fork(); die "fork: $!\n" unless defined $pid;
    if (!$pid) {
        chdir $dir or die $!;
        %ENV=(PATH=>'/usr/bin:/bin',LC_ALL=>'C',LANG=>'C',TZ=>'UTC',PERL_HASH_SEED=>0,PERL_PERTURB_KEYS=>0);
        open STDIN,'<','/dev/null' or die $!;
        open STDOUT,'>:raw',"$dir/out" or die $!;
        open STDERR,'>:raw',"$dir/err" or die $!;
        exec {$exe} $exe,@args;
        die "exec: $!\n";
    }
    my $deadline=time()+5;
    while (waitpid($pid,WNOHANG)==0) {
        if(time()>$deadline) {kill 'KILL',$pid; waitpid($pid,0); die "Timed out: $exe\n";}
        sleep .005;
    }
    my $status=$?;
    return {stdout=>bytes("$dir/out"),stderr=>bytes("$dir/err"),status=>$status};
}
my @sources=sort glob "$root/probes/*.pl";
my $evidence;
if($mode eq 'capture') {
    die 'Capture requires --perl' unless defined $perl;
    $perl=abs_path($perl); die 'Missing interpreter' unless $perl && -x $perl;
    my $config=run($perl,'-MConfig','-MJSON::PP','-e',
        'print JSON::PP->new->canonical->encode({version=>"$^V",map {$_=>$Config{$_}} qw(archname useithreads usemultiplicity ivsize nvsize)})');
    die 'Configuration probe failed' if $config->{status} || length $config->{stderr};
    $evidence={format=>1,oracle=>{executable=>$perl,sha256=>sha256_hex(bytes($perl)),config=>$json->decode($config->{stdout})},cases=>[]};
    for my $source(@sources) {
        my $result=run($perl,$source);
        die "Unexpected probe failure: $source\n$result->{stderr}" if $result->{status} || length $result->{stderr};
        push @{$evidence->{cases}},{source=>basename($source),sha256=>sha256_hex(bytes($source)),
            stdout_base64=>encode_base64($result->{stdout},''),stderr_base64=>encode_base64($result->{stderr},''),exit_status=>0};
    }
    open my $f,'>:raw',$output or die $!; print {$f} $json->encode($evidence); close $f or die $!;
} else {
    $evidence=$json->decode(bytes($output));
    die 'Source inventory differs' unless @sources==@{$evidence->{cases}};
    my %cases=map {$_->{source}=>$_} @{$evidence->{cases}};
    for my $source(@sources) {
        my $case=$cases{basename($source)} or die "Missing case $source";
        die "Stale source $source" unless sha256_hex(bytes($source)) eq $case->{sha256};
        next if $mode eq 'integrity';
        die 'Live check requires --perl' unless defined $perl;
        my $exe=abs_path($perl); die 'Missing interpreter' unless $exe && -x $exe;
        my $actual=run($exe,$source);
        die "Mismatch $source" if encode_base64($actual->{stdout},'') ne $case->{stdout_base64}
            || encode_base64($actual->{stderr},'') ne $case->{stderr_base64} || $actual->{status} != $case->{exit_status}*256;
    }
}
if(defined $model) {
    require MIME::Base64;
    my @compared=grep {$_->{source}=~/\A(?:00[1-4]-|103-|107-|113-|114-|115-|116-|117-|118-|119-|120-|121-|122-|123-|124-|125-|126-|127-|128-|129-|130-|131-|134-|135-|136-|137-|138-|139-|140-|141-|142-|143-|144-|145-|146-|147-|148-|149-|150-|151-|152-|156-|157-|158-|160-|161-|162-|163-|164-|165-)/}
        @{$evidence->{cases}};
    my $expected=join '',map {$_->{source}."\n".MIME::Base64::decode_base64($_->{stdout_base64})} @compared;
    my $exe=abs_path($model); die 'Missing Lean executable' unless $exe && -x $exe;
    my $actual=run($exe);
    die "Lean observation mismatch\n$actual->{stderr}" unless !$actual->{status} && !length($actual->{stderr}) && $actual->{stdout} eq $expected;
    print scalar(@compared)," elaborated Lean examples match independently recorded Perl observations\n";
}
print scalar(@sources)," ordinary-Perl probes: $mode passed\n";
