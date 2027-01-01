"""Build the Star project and replay its proof export."""

from argparse import ArgumentParser
from json import dumps
from pathlib import Path
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
import tomllib

AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
TARGETS = ['StarExample.Initial.squarefree',
 'StarExample.Initial.leading_term',
 'StarExample.Initial.monic',
 'StarExample.Initial.initial_ideal',
 'StarExample.Initial.initial_radical',
 'StarExample.Initial.quotient_reduced',
 'StarExample.Initial.components',
 'StarExample.Initial.component_prime',
 'StarExample.Initial.components_distinct',
 'StarExample.Initial.component_minimal',
 'StarExample.xbar_on',
 'StarExample.all_fibers',
 'StarExample.endpoint_relation',
 'StarExample.lift_to_field',
 'StarExample.quartic_survives',
 'StarExample.counterexample',
 'StarExample.homogeneous',
 'StarExample.differences_generate',
 'StarExample.sigma_surjective',
 'StarExample.sigma_kernel',
 'StarExample.extend_zero_iff',
 'StarExample.special_iff',
 'StarExample.gamma_surjective',
 'StarExample.gamma_kernel',
 'StarExample.starMap_base',
 'StarExample.starMap_diff',
 'StarExample.starMap_unique',
 'StarExample.reduced_bijective',
 'StarExample.quadratic_counterexample']


def verify(work):
    project = Path(__file__).resolve().parent / "star"
    library = tomllib.loads((project / "lakefile.toml").read_text())["lean_lib"][0]
    module = library["name"]
    replay = [name for name in library["roots"] if name != module]
    targets = TARGETS

    def check(*args, stdout=None, expect_rejection=False):
        start = monotonic()
        result = run(
            args,
            check=False,
            cwd=work,
            stdout=stdout,
            text=True,
            capture_output=expect_rejection,
            timeout=1800,
        )
        if expect_rejection:
            if result.returncode == 0 or 'unpermitted axiom "propext"' not in (
                result.stderr + result.stdout
            ):
                raise RuntimeError(
                    "negative control did not reject propext as expected"
                )
        else:
            result.check_returncode()
        print(f"{' '.join(args)}   {monotonic() - start:.3f} s", flush=True)

    packages = project / ".lake" / "packages"
    if not (packages / "mathlib" / ".lake" / "build").is_dir():
        raise RuntimeError(f"Fetch the Mathlib cache first. See {project / 'README.md'}")
    (work / ".lake").mkdir()
    (work / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
    for f in (
        module + ".lean",
        *(item + ".lean" for item in replay),
        "Audit.lean",
        "lakefile.toml",
        "lean-toolchain",
        "lake-manifest.json",
    ):
        copy(project / f, work)
    check("lean", "--version")
    check("lake", "--wfail", "build")
    with (work / "audit.txt").open("w") as output:
        check(
            "lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", stdout=output
        )
    report = (work / "audit.txt").read_text()
    lines = [line for line in report.splitlines() if " depends on axioms:" in line]
    expected = [
        line.split()[-1]
        for line in (project / "Audit.lean").read_text().splitlines()
        if line.startswith("#print axioms ")
    ]
    if len(lines) != len(expected) or set(lines) != {
        f"'{name}' depends on axioms: [{', '.join(AXIOMS)}]"
        for name in expected
    }:
        raise RuntimeError(report)
    if not set(targets) <= set(expected):
        raise RuntimeError("an exported target lacks an axiom report")
    print(f"{len(lines)} exact axiom reports, all within {AXIOMS}", flush=True)
    # leanchecker schedules concurrent replays. Limit the number of large
    # Mathlib environments retained at once during multi-module proofs.
    modules = [*replay, module]
    for start in range(0, len(modules), 2):
        check("lake", "env", "leanchecker", "--verbose", *modules[start : start + 2])
    proof = work / "proof.ndjson"
    with proof.open("wb") as output:
        check("lake", "env", "leanexport", module, "--", *targets, stdout=output)
    print(f"Exported {proof.stat().st_size:,} bytes", flush=True)
    check("lake", "env", "leanchecker", "--from-export", proof.name)
    check("lake", "env", "con-ron", "--verified", proof.name)
    check("lake", "env", "con-leche", "--verified", proof.name)
    config = {
        "export_file_path": str(proof),
        "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "num_threads": 4,
    }
    (work / "pass.json").write_text(dumps(config))
    check("lake", "env", "nanoda_bin", "pass.json")
    config["permitted_axioms"] = AXIOMS[1:]
    (work / "reject.json").write_text(dumps(config))
    check("lake", "env", "nanoda_bin", "reject.json", expect_rejection=True)
    print(
        "Control passed. Nanoda rejected the same file without permission for propext."
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--star", action="store_true", required=True,
                        help="verify Star with cached Mathlib")
    parser.parse_args()
    with TemporaryDirectory(prefix="lean-check-") as folder:
        verify(Path(folder))
