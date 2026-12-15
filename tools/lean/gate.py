#!/usr/bin/python3
"""What counts as proved. The build writes every theorem's statement; proofs only fill it in.

    gate.py theorems APP NS UNIT SPEC PROOF      Lean proving each `def X : Prop` of a spec file
                                                 from the proof of the same name
    gate.py promises APP NS PROVED PROOF...      the same for each `promise UNIT` line in PROVED
    gate.py probe APP NS PROVED SPEC...          Lean that prints what each of those relies on
    gate.py report PROBE PRINTED                 fails unless every one relies on Lean's own
                                                 axioms only

A proof file may not declare anything that could change what a statement means or let
Lean accept it unproved (FORBIDDEN).
"""
import re, sys

FORBIDDEN = ['sorry', 'admit', 'axiom', 'native_decide', 'ofReduceBool', 'trustCompiler', 'unsafe', 'partial',
             'implemented_by', 'extern', 'csimp', 'macro', 'macro_rules', 'syntax', 'notation', 'infix',
             'infixl', 'infixr', 'prefix', 'postfix', 'elab', 'elab_rules', 'declare_syntax_cat',
             'initialize', 'builtin_initialize', 'run_cmd', 'run_elab', 'run_meta', '#eval', 'set_option',
             'instance', 'lcProof', 'opaque', 'meta']
LEANS_OWN = {'propext', 'Classical.choice', 'Quot.sound'}


def read(path):
    return open(path).read()


def check(path):
    code = re.sub(r'/-.*?-/|--[^\n]*', '', read(path), flags=re.S)
    code = re.sub(r'^local (macro|macro_rules|syntax)\b', '', code, flags=re.M)  # seen by this file alone
    words = set(re.findall(r'#?[A-Za-z_][\w.]*', code))
    bad = sorted(w for w in words if w in FORBIDDEN or any(p in FORBIDDEN for p in w.split('.')))
    if bad:
        sys.exit(f"gate: {path} may not use {', '.join(bad)}")


def specs(path):
    return re.findall(r'^def (\w+) : Prop :=', read(path), re.M)


def camel(n):
    return re.sub(r'_(\w)', lambda m: m.group(1).upper(), n)


def unit_of(path):
    return re.search(r'(\w+)\.lean$', path).group(1)


mode = sys.argv[1]
if mode == 'theorems':
    app, ns, unit, spec, proof = sys.argv[2:]
    check(proof)
    print(f'module\npublic import apps.{app}.specs.{unit}\nimport apps.{app}.proofs.{unit}\npublic section')
    for n in specs(spec):
        print(f'theorem {ns}.Proved.{unit}.{n} : _root_.{ns}.Spec.{unit}.{n} := _root_.{ns}.Proof.{unit}.{n}')
elif mode == 'promises':
    app, ns, proved = sys.argv[2:5]
    for proof in sys.argv[5:]:
        check(proof)
    lines = [l.split() for l in read(proved).splitlines()]
    print(f'import apps.{app}.Model\nimport apps.{app}.Promises')
    for u in sorted({u for _, u in lines}):
        print(f'import apps.{app}.proofs.{u}')
    for n, u in lines:
        print(f'theorem {ns}.Proved.{n} : _root_.{ns}.model.Keeps _root_.Promises.{ns}.{camel(n)} := _root_.{ns}.Proof.{u}.promise_{n}')
elif mode == 'probe':
    app, ns, proved = sys.argv[2:5]
    names = [l.split()[0] for l in read(proved).splitlines()]
    units = {unit_of(p): specs(p) for p in sys.argv[5:]}
    print(f'import apps.{app}.proved.App')
    for u in units:
        print(f'import apps.{app}.proved.{u}')
    for n in [f'{u}.{n}' for u, ns_ in units.items() for n in ns_] + names:
        print(f'#print axioms {ns}.Proved.{n}')
elif mode == 'report':
    want = re.findall(r'^#print axioms (\S+)$', read(sys.argv[2]), re.M)
    got = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", read(sys.argv[3])):
        got[m.group(1)] = {a.strip() for a in (m.group(2) or '').split(',') if a.strip()}
    bad = [n for n in want if n not in got or not got[n] <= LEANS_OWN]
    for n in want:
        print(('✗ ' if n in bad else '✓ ') + n.split('.Proved.')[1])
    if bad:
        sys.exit(1)
