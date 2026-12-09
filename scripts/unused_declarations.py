#!/usr/bin/env python3
"""Report source declarations that no endpoint depends on.

Endpoints are listed in scripts/endpoints.txt: `paper Module decl` lines for the
declarations cited in the paper's index, and `audit - Name` lines for the names
whose axioms ABCAudit.lean, MovingAudit.lean and verification/SquareWindow.lean print.
Run `lake env lean scripts/DepGraph.lean` first. A declaration is used if some
constant in its source range is reachable from an endpoint through types and
proof terms. Definitional `@[simp]` lemmas and instances are exempt, since `simp`
and the elaborator (for example by unfolding a coercion) may use them without leaving
a trace in a proof term. With --strict, exit 1 if anything is unused.
"""
import collections
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
consts = {}
for line in (ROOT / 'verification/depgraph.jsonl').read_text().splitlines():
    if line.strip():
        d = json.loads(line)
        consts[d['n']] = d
endpoints, missing = [], []
for line in (ROOT / 'scripts/endpoints.txt').read_text().splitlines():
    kind, mod, name = line.split()
    if kind == 'audit':
        (endpoints if name in consts else missing).append(name)
    else:
        hits = [n for n, d in consts.items()
                if d['m'] == 'ABCFormal.' + mod and (n == name or n.endswith('.' + name))]
        (endpoints.extend(hits) if hits else missing.append(f'{mod}:{name}'))
for extra in ['ABCFormal.ProfileModel.Barrier.action', 'ABCFormal.ProfileModel.Barrier.length']:
    endpoints.append(extra)
missing = [m for m in missing if m != 'square_exact_window']  # defined in verification/, checked separately
if missing:
    sys.exit(f'Endpoints missing from the dependency graph: {missing}')
live, stack = set(), list(endpoints)
while stack:
    n = stack.pop()
    if n in live or n not in consts:
        continue
    live.add(n)
    stack.extend(consts[n]['deps'])
by_mod = collections.defaultdict(list)
for d in consts.values():
    if d['l1'] > 0:
        by_mod[d['m']].append(d)
total, unused = 0, []
for mod, ds in sorted(by_mod.items()):
    ranges = sorted({(d['l1'], d['l2']) for d in ds})
    maximal = [r for r in ranges if not any(o != r and o[0] <= r[0] and r[1] <= o[1] for o in ranges)]
    lines = (ROOT / (mod.replace('.', '/') + '.lean')).read_text().split('\n')
    for r in maximal:
        inside = [d for d in ds if r[0] <= d['l1'] and d['l2'] <= r[1]]
        total += 1
        if any(d['n'] in live for d in inside):
            continue
        text = '\n'.join(lines[r[0] - 1:r[1]])
        if any(d['inst'] for d in inside):
            kind = 'instance'
        elif '@[simp' in text and re.search(r':=\s*(by\s+)?rfl\s*$', text.strip()):
            kind = 'simp-rfl'
        else:
            kind = 'UNUSED  '
        unused.append((mod, r[0], r[1], min((d['n'] for d in inside), key=len), kind))
real = [u for u in unused if u[4] == 'UNUSED  ']
exempt = collections.Counter(u[4] for u in unused if u[4] != 'UNUSED  ')
print(f'{total} source declarations; {len(set(endpoints))} endpoints; {total - len(unused)} used; '
      f'{exempt["simp-rfl"]} definitional simp lemmas and {exempt["instance"]} instances exempt; '
      f'{len(real)} unused.')
for mod, l1, l2, name, kind in unused:
    print(f'  {kind} {mod}:{l1}-{l2} {name}')
sys.exit(1 if (real and '--strict' in sys.argv) else 0)
