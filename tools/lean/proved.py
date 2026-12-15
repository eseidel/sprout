#!/usr/bin/python3
"""Which of an app's promises are proved.

    proved.py probe NS DIR          a Lean file that prints what each promise's theorem relies on
    proved.py report NS DIR OUTPUT  from what Lean printed: the promises, proved ones marked

A promise is proved when `promise_<name>` exists and depends on no axioms beyond Lean's own:
no sorry, no added axiom. report fails if a promise in DIR/proved.txt no longer is.
"""
import re, sys

mode, ns, app_dir = sys.argv[1:4]
names = []
for f in ('Promises.lean', 'Implicit.lean'):
    names += re.findall(r'^ *name := "(.*)"$', open(f'{app_dir}/{f}').read(), re.M)
names.append('never_crashes')

if mode == 'probe':
    print(f'import {app_dir.replace("/", ".")}.Proofs')
    for n in names:
        print(f'#print axioms {ns}.Proofs.promise_{n}')
    sys.exit()

LEANS_OWN = {'propext', 'Classical.choice', 'Quot.sound'}
proved = set()
text = open(sys.argv[4]).read()
for m in re.finditer(rf"'{ns}\.Proofs\.promise_(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
    if {a.strip() for a in (m.group(2) or '').split(',') if a.strip()} <= LEANS_OWN:
        proved.add(m.group(1))
for n in names:
    print(('✓ ' if n in proved else '  ') + n)
lost = sorted(set(open(f'{app_dir}/proved.txt').read().split()) - proved)
if lost:
    print('No longer proved: ' + ', '.join(lost))
    sys.exit(1)
