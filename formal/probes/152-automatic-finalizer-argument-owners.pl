use strict;
use warnings;
use builtin qw(weaken);
{
    package FinalizerArgument;
    use builtin qw(weaken);
    our ($mode, $calls, $weak_cell, $weak_object, $value_rescue, $cell_rescue);
    sub DESTROY {
        ++$calls;
        print "D$calls ";
        return if $calls > 1;
        if ($mode eq 'cell') {
            my $assigned = eval { $_[0] = undef; 1 };
            my $assign_readonly = !$assigned && $@ =~ /read-only/;
            my $weakened = eval { weaken($_[0]); 1 };
            my $weaken_readonly = !$weakened && $@ =~ /read-only/;
            $_[0][0] = 'changed';
            { local $_[0] = 'local'; print "local=$_[0] "; @_ = (); }
            print 'readonly=', $assign_readonly ? 1 : 0, '/', $weaken_readonly ? 1 : 0,
              '/', $_[0][0], ' ';
        }
        $weak_cell = \$_[0]; weaken($weak_cell);
        $value_rescue = $_[0] if $mode eq 'value';
        $cell_rescue = \$_[0] if $mode eq 'cell';
        @_ = ();
        print 'during=', defined($weak_cell) ? 1 : 0, '/', defined($weak_object) ? 1 : 0, ' ';
    }
}
for my $mode (qw(none value cell)) {
    $FinalizerArgument::mode = $mode;
    $FinalizerArgument::calls = 0;
    my $object = bless(['original'], 'FinalizerArgument');
    $FinalizerArgument::weak_object = $object; weaken($FinalizerArgument::weak_object);
    print "$mode ";
    undef $object;
    print 'after=', defined($FinalizerArgument::weak_cell) ? 1 : 0, '/',
      defined($FinalizerArgument::weak_object) ? 1 : 0, ' ';
    if ($mode eq 'cell') {
        my $assigned = eval { ${$FinalizerArgument::cell_rescue} = undef; 1 };
        print 'escaped-readonly=', !$assigned && $@ =~ /read-only/ ? 1 : 0, ' ';
    }
    undef $FinalizerArgument::value_rescue;
    undef $FinalizerArgument::cell_rescue;
    print 'released=', defined($FinalizerArgument::weak_cell) ? 1 : 0, '/',
      defined($FinalizerArgument::weak_object) ? 1 : 0, '/', $FinalizerArgument::calls, "\n";
}
