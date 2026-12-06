"""Check each theorem against its exact global axiom dependencies."""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / ".github" / "assumptions.json"
CLOSED = "Closed under the global context"
QUALID = r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*"
DECLARATION = re.compile(rf"({QUALID}) : .+")

FIXTURES = r"""
Axiom test_axiom : False.

Axiom test_allowed : False.

Corollary uses_axiom
  : False.
Proof.
  exact test_axiom.
Qed.

Lemma test_admitted
  : False.
Admitted.

Corollary uses_admitted
  : False.
Proof.
  exact test_admitted.
Qed.

Corollary uses_allowed
  : True.
Proof.
  exact (match test_allowed with end).
Qed.

Corollary uses_extra_axiom
  : False /\ False.
Proof.
  exact (conj test_allowed test_axiom).
Qed.

#[bypass_check(guard)]
Fixpoint test_unguarded (n : nat) : nat :=
  test_unguarded n.
"""
ALLOWED = ["CheckAssumptions.test_allowed"]
PROBES = {
    "uses_axiom": ([], 1, "CheckAssumptions.test_axiom : Corelib.Init.Logic.False"),
    "uses_admitted": ([], 1, "CheckAssumptions.test_admitted : Corelib.Init.Logic.False"),
    "uses_allowed": (ALLOWED, 0, "CheckAssumptions.test_allowed : Corelib.Init.Logic.False"),
    "uses_extra_axiom": (ALLOWED, 1, "CheckAssumptions.test_axiom : Corelib.Init.Logic.False"),
    "test_unguarded": ([], 2, "CheckAssumptions.test_unguarded is assumed to be guarded."),
}


def axiom_names(report):
    if report == CLOSED:
        return set()
    lines = report.splitlines()
    if len(lines) < 2 or lines[0] != "Axioms:":
        raise ValueError(f"Unexpected Print Assumptions report: {report!r}")
    names = set()
    entries = iter(lines[1:])
    for line in entries:
        # An axiom eliminated by an empty match also reports the goal it proved.
        if names and re.fullmatch(r"used in [\w']+ to prove", line):
            if not re.fullmatch(r" \S.*", next(entries, "")):
                raise ValueError(f"Missing goal after {line!r}")
            continue
        declaration = DECLARATION.fullmatch(line)
        if not declaration:
            raise ValueError(f"Unexpected Print Assumptions entry: {line!r}")
        names.add(declaration[1])
    return names


def audit(preamble, targets):
    with TemporaryDirectory() as temp:
        work = Path(temp)
        source = work / "CheckAssumptions.v"
        commands = [preamble, "Set Printing Fully Qualified.", "Set Printing Width 1000000."]
        for i, target in enumerate(targets):
            commands.append(f'Redirect "report{i}" Print Assumptions {target}.')
        source.write_text("\n".join(commands) + "\n", encoding="utf-8")
        subprocess.run(
            ["rocq", "compile", "-q", "-output-directory", ".", "-Q",
             str(ROOT / "theories"), "PnV", source.name],
            cwd=work, check=True,
        )
        status = 0
        for i, (target, allowed) in enumerate(targets.items()):
            report = (work / f"report{i}.out").read_text(encoding="utf-8").strip()
            print(f"{target}\n{report}", flush=True)
            if axiom_names(report) != set(allowed):
                print(f"Expected axioms for {target}: {allowed}", file=sys.stderr)
                status = 1
        return status


def unique_keys(pairs):
    entries = dict(pairs)
    if len(entries) != len(pairs):
        raise ValueError("Duplicate key in theorem manifest")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", choices=PROBES, help="audit a single checker control")
    args = parser.parse_args()
    if args.probe:
        return audit(FIXTURES, {args.probe: PROBES[args.probe][0]})

    for probe, (_, status, dependency) in PROBES.items():
        result = subprocess.run(
            [sys.executable, __file__, "--probe", probe], capture_output=True, text=True
        )
        if result.returncode != status or dependency not in result.stdout.splitlines():
            print(result.stdout, end="", flush=True)
            print(result.stderr, end="", file=sys.stderr)
            print(f"Assumption checker control failed for {probe}", file=sys.stderr)
            return 2
        outcome = "accepted" if status == 0 else "rejected"
        print(f"Control {probe} {outcome} as expected (exit {status}, {dependency})", flush=True)
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
    if not isinstance(manifest, dict) or not manifest:
        raise ValueError("Expected a nonempty theorem manifest")
    status = 0
    for module, entries in manifest.items():
        if not re.fullmatch(QUALID, module) or not isinstance(entries, dict) or not entries:
            raise ValueError(f"Invalid manifest entry for module {module!r}")
        targets = {}
        for name, allowed in entries.items():
            if not re.fullmatch(QUALID, name) or not isinstance(allowed, list) or not all(
                isinstance(axiom, str) and re.fullmatch(QUALID, axiom) for axiom in allowed
            ):
                raise ValueError(f"Invalid manifest entry for {module}.{name}")
            targets[f"{module}.{name}"] = allowed
        status |= audit(f"Require {module}.", targets)
    return status


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
