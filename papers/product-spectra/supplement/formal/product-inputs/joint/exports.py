"""Export a problem and proof separately. The two environments have disjoint search paths
for questions and solutions, with only the application and library dependencies in common.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import MODULE, QUESTION_MODULES, environment, compile_module, proof_path, source, with_paths
from prepare import DEGREE_QUESTION, require
from replay import NAMES, fingerprints, compare, replay

PAIRS = {
    "zeta": ("ZetaQuestion", MODULE),
    "hilbert": ("HilbertQuestion", "Solution"),
    "both": (DEGREE_QUESTION, "ProductBoth"),
}
CHANGES = {
    "boundary": ("second.Q d 1 k ≤ qOf N", "second.Q d 1 k < qOf N"),
    "maximum": ("fits N j → j ≤ n", "fits N j → n ≤ j"),
    "degree": ("fieldDegree N ≠ 2*n N", "fieldDegree N ≠ 2*(n N+1)"),
    "count": ("        B * Real.sqrt Y * (Real.log Y)^4", "        B * Real.sqrt Y * (Real.log Y)^3"),
    "error": ("Real.log N - 38", "Real.log N - 0"),
    "limit": ("(𝓝 (2 / Real.log (414/95)))", "(𝓝 (2 / Real.log (414/96)))"),
    "field": ("ℚ⟮(dimH (fibre N)).toReal⟯", "ℚ⟮(dimH (fibre (N+1))).toReal⟯"),
}


def emit(folder, env, module, target, path):
    with path.open("xb") as dest:
        subprocess.run(["leanexport", module, "--", target], env=env, cwd=folder,
                       stdout=dest, check=True)
    fingerprints([path])


def question(work, env, kind, change, dest):
    statement = PAIRS[kind][0]
    # Check the original path before adding the temporary directory. A
    # shadowed import could otherwise become a cycle only after compilation.
    names = [*QUESTION_MODULES, statement] if kind == "both" else [statement]
    require(len(names) == len(set(names)), "Repeated comparison module")
    for name in names:
        require(not (work / "app" / (name + ".lean")).exists(),
                "Comparison would shadow application module " + name)
        for folder in env["LEAN_PATH"].split(os.pathsep):
            require(not (Path(folder) / (name + ".olean")).exists(),
                    "Comparison would shadow compiled module " + name)
    with TemporaryDirectory(dir=work) as folder:
        root = Path(folder)
        env = with_paths(env, root)
        if kind == "both":
            # Compile only the public definitions, with no proof modules on this path.
            for name in QUESTION_MODULES:
                s = source(name).read_text()
                if change and name == "ProductNatural":
                    a, b = CHANGES[change]
                    require(s.count(a) == 1, "Changed control location")
                    s = s.replace(a, b)
                (root / source(name).name).write_text(s)
                compile_module(root, name, env)
        f = statement + ".lean"
        (root / f).write_bytes((work / "questions" / f).read_bytes())
        compile_module(root, statement, env)
        emit(root, env, statement, NAMES[kind], dest)


def verify(work, jobs, kind, change, folder):
    env = environment(work, jobs)
    folder.mkdir(exist_ok=True)
    q = folder / (kind + ("-" + change if change else "") + "-question.ndjson")
    s = folder / (kind + "-solution.ndjson")
    question(work, env, kind, change, q)
    if not change:
        emit(work, proof_path(work, env), PAIRS[kind][1], NAMES[kind], s)
    compare(NAMES[kind], q, s, jobs, change)
    if not change:
        replay(s, jobs)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    cli.add_argument("kind", choices=PAIRS)
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--change", choices=CHANGES, help="reject a replacement in the joint statement")
    cli.add_argument("--dest", type=Path, help="directory for new exports, default WORK/exports")
    args = cli.parse_args()
    if args.change and args.kind != "both":
        cli.error("The substitutions apply only to 'both'")
    root = args.work.resolve()
    verify(root, args.jobs, args.kind, args.change,
           args.dest.resolve() if args.dest else root / "exports")
