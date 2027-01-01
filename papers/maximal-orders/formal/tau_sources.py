"""Stage exactly the Tau Ceti sources used by the prime number theorem.

Read the public GitHub .tar.gz twice to limit memory. No files from the
archive are executed or extracted as a tree. The fingerprint covers the
module names and the bytes of each source in the import closure.
"""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
from subprocess import run
import tarfile

REV = "a02847bdf0813dc023556012e50e2688e974750e"
PREFIX = "TauCeti-" + REV + "/"
TOP = "TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin"
PIN = "567234a369f483380560722d50b881f809573b279a24d5135f44e6636c9548e8"
IMPORT = re.compile(
    rb"(?m)^(?:public |meta |private )*import (?:all )?((?:Mathlib|TauCeti)(?:\.[A-Za-z0-9_']+)+)"
)
MODULE = re.compile(r"TauCeti(?:/[A-Za-z0-9_']+)+\.lean")


def read_sources(archive, select=None):
    with tarfile.open(archive, mode="r|gz") as files:
        for member in files:
            if not member.isfile() or not member.name.startswith(PREFIX):
                continue
            relative = member.name[len(PREFIX):]
            if not MODULE.fullmatch(relative):
                continue
            name = relative[:-5].replace("/", ".")
            if select is None or name in select:
                yield name, files.extractfile(member).read()


def select_sources(archive):
    imports = {}
    for mod, data in read_sources(archive):
        if mod in imports:
            raise ValueError("Duplicate module " + mod)
        imports[mod] = [s.decode("ascii") for s in IMPORT.findall(data)]
    todo = [TOP]
    modules, mathlib = set(), set()
    while todo:
        mod = todo.pop()
        if mod.startswith("Mathlib."):
            mathlib.add(mod)
        elif mod not in modules:
            modules.add(mod)
            todo.extend(imports[mod])
    sources = dict(read_sources(archive, modules))
    text = "".join(
        f"{sha256(sources[m]).hexdigest()}  {m.replace('.', '/')}.lean\n"
        for m in sorted(modules)
    )
    if sha256(text.encode()).hexdigest() != PIN:
        raise ValueError("Unexpected Tau Ceti dependency fingerprint")
    print(f"Verified {len(sources)} Tau Ceti sources at {REV}.", flush=True)
    return sources, sorted(mathlib)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("archive", type=Path)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--stage", type=Path, help="temporary Lean package directory")
    mode.add_argument("--cache", action="store_true", help="fetch Mathlib cache for these imports")
    args = ap.parse_args()
    sources, modules = select_sources(args.archive)
    if args.cache:
        project = Path(__file__).resolve().parent
        run(["lake", "exe", "cache", "get", *modules], cwd=project, check=True)
    else:
        (args.stage / "TauCeti").mkdir()
        for m, data in sources.items():
            dst = args.stage / (m.replace(".", "/") + ".lean")
            dst.parent.mkdir(exist_ok=True, parents=True)
            with dst.open("xb") as out:
                out.write(data)


if __name__ == "__main__":
    main()
