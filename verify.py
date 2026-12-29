"""Rebuild chapter modules and check each declaration's axioms and exact target types."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / 'audit'
REPORT = AUDIT / 'verification.json'
CACHE = ROOT / '.lake' / 'last-success.json'
SRC = ROOT / 'KacChapterSeven'
VENDOR = ROOT / 'vendor/baseline'
PIN = 'leanprover/lean4:v4.30.0-rc2'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TARGETS = {
    'ExampleOne': 'example_one_verified',
    'ExampleTwo': 'example_two_verified',
    'ExampleThree': 'example_three_verified',
    'Theorem14': 'theorem_1_4_verified'
}
DECL = re.compile(r"^(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure|inductive) ([\w'.]+)", re.M)
BAD = re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b')
IMPORT = re.compile(r'^import ([\w.]+)\s*$', re.M)


def require(ok, reason):
    if not ok:
        raise RuntimeError(str(reason))


def read(p):
    return p.read_text(encoding='utf-8-sig')


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


def files():
    result = {'KacChapterSeven.' + p.stem: p for p in sorted(SRC.glob('*.lean'))}
    result['KacChapterSeven'] = ROOT / 'KacChapterSeven.lean'
    return result


def declarations():
    return sorted('KacChapterSeven.' + name for p in files().values() for name in DECL.findall(read(p)))


def audit_text():
    return 'import KacChapterSeven\n\n' + ''.join('#print axioms ' + n + '\n' for n in declarations())


def package_dir():
    local = ROOT / '.lake/packages'
    if (local / 'mathlib/.lake/build/lib/lean').is_dir():
        return local
    return Path('D:/llm/lean4/GeometryProject/.lake/packages')


def verify(args, old, started):
    lock = json.loads(read(ROOT / 'source/baseline-lock.json'))
    frozen = json.loads(read(ROOT / 'source/target-lock.json'))
    require(set(frozen) == {'KacChapterSeven/Laws.lean','KacChapterSeven/PaperStatements.lean'}, 'target lock')
    for name, digest in frozen.items():
        require(sha(ROOT / name) == digest, 'Changed target ' + name)
    require(sha(ROOT / 'source/manuscript.pdf') == lock['manuscript_sha256'], 'manuscript mismatch')
    require(read(ROOT / 'lean-toolchain').strip() == PIN, 'toolchain mismatch')
    require(len(lock['source_hashes']) == 1635 == len(lock['object_hashes']), 'baseline size')
    for name, digest in lock['source_hashes'].items():
        require(sha(VENDOR / name) == digest, 'Changed predecessor source ' + name)
    if not args.rebuild_baseline:
        for name, digest in lock['object_hashes'].items():
            require(sha(args.base / name) == digest, 'Use --rebuild-baseline for ' + name)
    require(read(ROOT / 'Audit.lean').strip() == audit_text().strip(), 'Refresh Audit.lean with --write-audit')
    lean = shutil.which('lean')
    require(lean, 'Lean not found')
    pkgs = args.cache_root.resolve()
    revision = subprocess.check_output(['git','-C', str(pkgs / 'mathlib'),'rev-parse','HEAD'], text=True).strip()
    require(revision == lock['mathlib_revision'], 'Mathlib revision mismatch')
    env = os.environ.copy()
    version = subprocess.check_output([lean, '+' + PIN, '--version'], cwd=ROOT, text=True).strip()
    require(version == lock['compiler'], 'Compiler mismatch: ' + version)
    out = ROOT / '.lake' / ('verified-with-base' if args.rebuild_baseline else 'verified') / 'lib/lean'
    libs = [out]
    if not args.rebuild_baseline:
        libs.append(args.base.resolve() / '.lake/build/lib/lean')
    libs.extend(p / '.lake/build/lib/lean' for p in sorted(pkgs.iterdir())
                if (p / '.lake/build/lib/lean').is_dir())
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in libs)
    sources = files()
    baseline = {n.removesuffix('.lean').replace('/','.'): VENDOR / n for n in lock['source_hashes']}
    if args.rebuild_baseline:
        sources.update(baseline)
    hashes = {p.relative_to(ROOT).as_posix(): sha(p) for p in sources.values()}
    for name in ['Audit.lean','Statements.lean','source/target-lock.json','source/baseline-lock.json']:
        hashes[name] = sha(ROOT / name)
    for p in [*files().values(), ROOT / 'Audit.lean', ROOT / 'Statements.lean']:
        require(not BAD.search(read(p)), 'Excluded term in ' + p.name)
    graph = {}
    for name, p in sources.items():
        imports = set(IMPORT.findall(read(p)))
        for i in imports:
            if i.startswith('Kac'):
                require(i in sources or i in baseline, 'Unknown project import ' + i)
            require(not i.startswith('tmp.'), 'Temporary import ' + i)
        graph[name] = imports & sources.keys()
    covered = {'KacChapterSeven'}
    while True:
        expanded = covered | {i for n in covered for i in graph[n]}
        if covered == expanded:
            break
        covered = expanded
    require(covered >= files().keys(), 'Unreachable modules ' + str(files().keys() - covered))

    def obj(n):
        return out / (n.replace('.', '/') + '.olean')

    def run(path, output=None):
        log = AUDIT / (path.stem + '.log')
        if path.is_relative_to(VENDOR):
            log = AUDIT / (path.relative_to(VENDOR).as_posix().replace('/','_') + '.log')
        cmd = [lean, '+' + PIN, '-j2']
        if output:
            output.parent.mkdir(parents=True, exist_ok=True)
            cmd += ['-o', str(output)]
        cwd = VENDOR if path.is_relative_to(VENDOR) else ROOT
        cmd.append(path.relative_to(cwd).as_posix())
        with log.open('wb') as f:
            result = subprocess.run(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT, timeout=2700,
                                    creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
        require(result.returncode == 0, 'Lean failed: ' + log.relative_to(ROOT).as_posix())
        if not path.is_relative_to(VENDOR):
            require('warning:' not in read(log), 'Warnings: ' + log.name)

    done = set()
    if (not args.fresh and not args.rebuild_baseline and old.get('proof_checks_passed')
            and old.get('compiler') == version and old.get('mathlib_revision') == revision
            and old['source_hashes']['source/baseline-lock.json'] == hashes['source/baseline-lock.json']):
        for n, p in sources.items():
            f = obj(n)
            if (old['source_hashes'].get(p.relative_to(ROOT).as_posix()) == sha(p) and f.is_file()
                    and old['object_hashes'].get(f.relative_to(ROOT).as_posix()) == sha(f)):
                done.add(n)
        while True:
            closed = {n for n in done if graph[n] <= done}
            if closed == done:
                break
            done = closed
    reused = len(done)
    print('Predecessor source files checked:', len(baseline), 'Reusable chapter modules:', reused, flush=True)
    pending = {n: p for n,p in sources.items() if n not in done}
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready = [n for n in pending if graph[n] <= done]
            for n in ready[:args.jobs - len(running)]:
                running[pool.submit(run, pending.pop(n), obj(n))] = n
            require(running, 'Cyclic imports')
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in finished:
                n = running.pop(task)
                task.result()
                done.add(n)
                print('OK', str(len(done)) + '/' + str(len(sources)), n, flush=True)
        list(pool.map(run,[ROOT / 'Audit.lean',ROOT / 'Statements.lean']))

    output = read(AUDIT / 'Audit.log')
    records = {n: [a.strip() for a in raw.split(',') if a.strip()]
               for n, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)}
    for n in re.findall(r"'([^']+)' does not depend on any axioms", output):
        records[n] = []
    require(sorted(records) == declarations(), 'Audit coverage mismatch: ' + str(set(declarations()) ^ set(records)))
    for n, axioms in records.items():
        require(set(axioms) <= ALLOWED, 'Unexpected axioms: ' + n + str(axioms))
    checks = {}
    lines = ['import KacChapterSeven', '']
    for t, witness in TARGETS.items():
        name = 'KacChapterSeven.' + witness
        checks[t] = name in records
        if checks[t]:
            lines.append('example : KacChapterSeven.' + t + ' := ' + name)
    if any(checks.values()):
        targets = AUDIT / 'WitnessChecks.lean'
        targets.write_text('\n'.join(lines) + '\n', encoding='utf-8')
        run(targets)
    require(all(sha(ROOT / n) == d for n,d in hashes.items()), 'Source changed during verification')
    require({n for n in files() if n not in done} == set(), 'Chapter modules added during verification')
    objects = {obj(n).relative_to(ROOT).as_posix(): sha(obj(n)) for n in sources}
    complete = all(checks.values())
    data = dict(status='complete' if complete else 'partial', started_at=started, completed_at=now(),
                compiler=version, mathlib_revision=revision, verified_chapter_modules=len(files()),
                newly_compiled_modules=len(done)-reused, verified_or_rebuilt_predecessor_modules=len(baseline),
                baseline_rebuilt=args.rebuild_baseline, audited_declarations=len(records),
                proof_checks_passed=True, unexpected_axioms=[], unconditional_witnesses=checks,
                theorem_1_4_complete=complete, open_targets=[t for t in checks if not checks[t]],
                axioms=records, source_hashes=hashes, object_hashes=objects)
    save(REPORT, data)
    if not args.rebuild_baseline:
        save(CACHE, data)
    print('Lean and axiom checks passed for', len(records), 'declarations.')
    print('Unconditional proofs:', checks)
    print('Chapter 7:', data['status'])
    return 0 if (complete or args.progress) else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, choices=range(1,5), default=3)
    parser.add_argument('--fresh', action='store_true', help='Recompile all new modules')
    parser.add_argument('--rebuild-baseline', action='store_true', help='Also compile the 1635 vendored modules')
    parser.add_argument('--base', type=Path, default=ROOT.parent / 'KacSecondMomentLimitSet')
    parser.add_argument('--cache-root', type=Path, default=package_dir())
    parser.add_argument('--progress', action='store_true', help='Allow exit 0 for verified partial progress')
    parser.add_argument('--write-audit', action='store_true', help='Regenerate Audit.lean only')
    args = parser.parse_args()
    if args.write_audit:
        (ROOT / 'Audit.lean').write_text(audit_text(), encoding='utf-8')
        print('Audit.lean:',len(declarations()),'declarations')
        return 0
    started = now()
    AUDIT.mkdir(exist_ok=True)
    old = json.loads(read(REPORT)) if REPORT.exists() else {}
    if not old.get('proof_checks_passed') and CACHE.exists():
        old = json.loads(read(CACHE))
    save(REPORT, dict(status='running', started_at=started, theorem_1_4_complete=False))
    try:
        return verify(args, old, started)
    except BaseException as e:
        save(REPORT, dict(status='failed', started_at=started, error=str(e), theorem_1_4_complete=False))
        raise


if __name__ == '__main__':
    raise SystemExit(main())
