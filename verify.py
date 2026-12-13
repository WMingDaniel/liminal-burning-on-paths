"""Build both proofs in a fresh directory and check the reported dependencies."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
lean = sys.argv[1] if len(sys.argv) == 2 else 'lean'
expected = {'exactTwo', 'lower', 'movesExist', 'generalUpper', 'asymptotic',
            'exactOne', 'evenCounterexample', 'proposedTwo'}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*args, env=None):
    proc = subprocess.run([lean, *args], cwd=root, env=env, text=True,
                          encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='')
    proc.check_returncode()
    return proc.stdout


if 'version 4.19.0,' not in run('--version'):
    raise SystemExit('Expected Lean 4.19.0')
with TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp)
    seen = set()
    for name in ('PathGame', 'General'):
        src = name + '.lean'
        print(src, hashlib.sha256((root/src).read_bytes()).hexdigest())
        output = run('-DwarningAsError=true', '-o', str(Path(tmp)/(name + '.olean')), src, env=env)
        for theorem, deps in re.findall(r"'PathGame\.(\w+)' depends on axioms: \[([^\]]*)\]", output):
            if set(deps.split(', ')) - allowed:
                raise SystemExit('Unexpected dependency in ' + theorem)
            seen.add(theorem)
    if seen != expected:
        raise SystemExit('Unexpected theorem list: ' + str(seen))
print('PASS: both files compiled, all 8 dependency checks passed.')
