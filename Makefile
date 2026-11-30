# make test     the compiler's unit tests, the golden tests (t/run.sh), and
#               the mechanical checks (t/checks.py: every model's files are
#               what it writes now; every test has its .expected; every
#               referee in t/referee/ agrees with every test it covers)
# make unit     the unit tests alone (node:test)
# make golden   the golden tests alone; JOBS=n runs n at once
# make checks   the mechanical checks alone
# make models   rerun every model and write its files (never patch them)
# make commits  every commit since origin/main that touches the
#               implementation names a decision or a plan step
# make hooks    install the commit-msg hook that checks that as you commit
# make sanitize the golden tests built with clang's UBSan and ASan, every
#               finding fatal; not part of make test, since it needs
#               clang's sanitizer runtime (Xcode has it; on Ubuntu,
#               apt-get install libclang-rt-18-dev). Run it after any
#               change to the runtime
# make check    type-check the compiler (needs `npm install` first)
# make decisions  the decision-log browser (tools/decisions/) for this
#               log and a64-slight's (A64=path, ../a64-slight by default),
#               as build/decisions-*.html
# make clean    remove build/
#
# Step 0 compiles to C and links with cc, so a binary runs on the machine
# that built it and nothing is cross-compiled. When a native target comes,
# TARGETS and a cross-compiler plus emulator go here, as a64-slight's
# Makefile has them.

test: unit golden checks

# The golden tests under another C compiler, since the cloud machine's cc
# is gcc and a Mac's is clang: LANG_CC=clang make golden, or this.
golden-clang:
	@LANG_CC=clang ./t/run.sh

sanitize:
	@LANG_CC="clang -fsanitize=undefined,address -fno-sanitize-recover=all" ./t/run.sh

unit:
	node --test "compiler/tests/**/*.test.ts"

golden:
	@./t/run.sh

checks:
	@python3 t/checks.py

models:
	@python3 t/checks.py models --write

commits:
	@python3 t/checks.py commits

# The hooks directory asked of git, since in a worktree .git is a file
# and the hooks are the main checkout's.
hooks:
	@dir=$$(git rev-parse --git-path hooks) && mkdir -p "$$dir" && \
	printf '#!/bin/sh\nexec python3 t/checks.py commit-msg "$$1" --staged\n' > "$$dir/commit-msg" && \
	chmod +x "$$dir/commit-msg" && echo "installed $$dir/commit-msg"

check:
	npx tsc --noEmit

A64 ?= ../a64-slight
DEC = tools/decisions
# The project's other documents, those of them that exist.
DOCS = $(foreach f,PLAN DESIGN LANGUAGE BACKGROUND,$(if $(wildcard $(1)/$(f).md),--doc $(1)/$(f).md))

decisions:
	@mkdir -p build
	@python3 $(DEC)/extract.py docs/DECISIONS.md -o build/decisions-workbench.json $(call DOCS,docs)
	@python3 $(DEC)/page.py build/decisions-workbench.json -o build/decisions-workbench.html --name workbench \
		--base https://github.com/pmmc-labs/esoteric-language-workbench/blob/main/docs/
	@if [ -f $(A64)/docs/DECISIONS.md ]; then \
		python3 $(DEC)/extract.py $(A64)/docs/DECISIONS.md -o build/decisions-a64-slight.json $(call DOCS,$(A64)/docs) && \
		python3 $(DEC)/page.py build/decisions-a64-slight.json -o build/decisions-a64-slight.html --name a64-slight \
			--base https://github.com/pmmc-labs/a64-slight/blob/main/docs/ \
			$(if $(wildcard $(A64)/editors/sublime/Slight/Slight.sublime-syntax),--syntax $(A64)/editors/sublime/Slight/Slight.sublime-syntax); \
	else echo "no $(A64)/docs/DECISIONS.md: set A64 to a64-slight's checkout"; fi

clean:
	rm -rf build

.PHONY: test unit golden golden-clang sanitize checks models commits hooks check decisions clean

# Independent ordinary-Perl/Lean study. The calculator remains a reference.
LAKE ?= lake
FORMAL_PERL ?= $(HOME)/perl5/perlbrew/perls/perl-5.44.0/bin/perl
FORMAL_DOCS = formal/README.md formal/docs/DESIGN-FRAMEWORK.md formal/docs/LEXICAL-HASH.md formal/docs/MIXED-ARRAYS.md formal/docs/UNWIND.md formal/docs/POOL.md formal/docs/EFFECTFUL-UNWIND.md formal/docs/ENTRY.md formal/docs/REENTRANCY.md formal/docs/CALLBACK-ROOTS.md formal/docs/LIFETIME.md formal/docs/WEAK-SLOTS.md formal/docs/CELL-OWNERS.md formal/docs/CELL-POOL.md formal/docs/COUNTERS.md formal/docs/ELEMENT-OWNERS.md formal/docs/ARRAY-OWNERS.md formal/docs/MIXED-OWNERS.md formal/docs/TARGET-LIFETIME.md formal/docs/PARENT-RELEASE.md formal/docs/BAR-CELL-ALIASES.md formal/docs/WRITABLE-ALIASES.md formal/docs/VIEW-LIFETIME.md formal/docs/VIEW-ADMISSION.md formal/docs/SHARED-PARENT-VIEW.md formal/docs/WRITABLE-PARENT-VIEW.md formal/docs/MIXED-LIFETIME.md formal/docs/WORKPLAN.md formal/docs/FINALIZATION-PLAN.md formal/docs/STRUCTURAL-PLAN.md formal/docs/STRUCTURAL-VIEW-POLICY.md formal/docs/ASYNC-FINALIZERS.md formal/docs/ALIASES.md formal/docs/CORE-DESIGN.md formal/docs/NATIVE-VIEWS.md formal/docs/MODEL.md formal/docs/CALLBACKS.md formal/docs/COVERAGE.md formal/docs/STATUS.md formal/docs/PROVENANCE.md

.PHONY: formal-proof formal-audit formal-test formal-oracle formal-review
formal-proof:
	cd formal/lean && $(LAKE) build

formal-audit: formal-proof
	perl formal/tools/audit.pl
	mkdir -p build
	cd formal/lean && $(LAKE) env lean Audit.lean > ../../build/formal-proof-audit.txt
	perl formal/tools/audit.pl --report build/formal-proof-audit.txt

formal-test: formal-audit
	perl formal/tools/oracle.pl integrity --output formal/evidence/perl-5.44.0.json --model formal/lean/.lake/build/bin/localExamples

formal-oracle:
	perl formal/tools/oracle.pl check --output formal/evidence/perl-5.44.0.json --perl "$(FORMAL_PERL)"

formal-review:
	mkdir -p build
	pandoc --standalone --embed-resources --toc --metadata title="Perl local and async — formal study" --metadata lang=en --css formal/docs/review.css $(FORMAL_DOCS) -o build/perl-local-async.html

.PHONY: formal-summary
formal-summary:
	mkdir -p build
	pandoc --standalone --embed-resources --metadata pagetitle="Perl async local — executive summary" --metadata lang=en --css formal/docs/executive-summary.css formal/docs/EXECUTIVE-SUMMARY.md -o build/perl-local-executive-summary.html

.PHONY: formal-summary-pdf
formal-summary-pdf: formal-summary
	pandoc --standalone -t ms -V papersize=a4 -V pointsize=11p -V lineheight=13.5p -V fontfamily=H formal/docs/EXECUTIVE-SUMMARY.md | perl formal/tools/executive-summary-layout.pl > build/perl-local-executive-summary.ms
	groff -Tpdf -ms build/perl-local-executive-summary.ms > build/perl-local-executive-summary.pdf
	pdfinfo build/perl-local-executive-summary.pdf | perl -ne 'if (/^Pages:\s+(\d+)/) { die "Summary exceeds two pages\n" if $$1 > 2; print "Verified $$1-page PDF\n"; $$seen = 1; } END { die "Missing PDF page count\n" unless $$seen; }'
