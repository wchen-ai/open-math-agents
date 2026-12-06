"""Rebuild the A389860 modules in a temporary directory under 'lake env'."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    directory = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=directory.parent.parent)
    parser.add_argument("--bound-only", action="store_true",
                        help="Check the three contributions and the direct A389860 bound.")
    args = parser.parse_args()
    sources = [
        ("statements", "oeis-a389860"),
        ("reductions", "oeis-a389860.R1"),
        ("reductions", "oeis-a389860.R1.H1.R1"),
        ("reductions", "oeis-a389860.R1.H1.R1.H1.R1"),
        ("reductions", "oeis-a389860.R1.H1.R1.H1.R1.H2.R1"),
        ("reductions", "oeis-a389860.R1.H3.R2"),
        ("reductions", "oeis-a389860.R1.H2.R1"),
        ("reductions", "oeis-a389860.R1.H3.R2.H1.R1"),
        ("reductions", "oeis-a389860.R1.H1.R2"),
        ("reductions", "oeis-a389860.R1.H3.R2.H2.R1"),
        ("reductions", "oeis-a389860.R1.H2.R2"),
    ]
    final_targets = {"three_integral_obstruction", "integral_mean_bound", "no_integral_mean_through"}
    if args.bound_only:
        required = {
            "oeis-a389860", "oeis-a389860.R1", "oeis-a389860.R1.H3.R2",
            "oeis-a389860.R1.H1.R2", "oeis-a389860.R1.H3.R2.H2.R1", "oeis-a389860.R1.H2.R2",
        }
        sources = [(category, name) for category, name in sources if name in required]
    targets = final_targets if args.bound_only else final_targets | {
        "residual_cases", "no_integral_mean", "selected_prime_values",
        "candidate_prime_divisor", "even_preimage_step",
        "four_at_coprime_totient", "four_at_arbitrary_prime", "singleton_below_bound",
        "bounded_cardinality", "bounded_mixed_triple", "bounded_counterexample",
    }
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    with tempfile.TemporaryDirectory(prefix="a389860-lean-") as temporary:
        root = Path(temporary)
        environment = os.environ.copy()
        existing_path = environment.get("LEAN_PATH")
        environment["LEAN_PATH"] = os.pathsep.join(filter(None, (str(root), existing_path)))
        for category, name in sources:
            library, prefix = ("OMAStatements", "S_") if category == "statements" else ("OMAReductions", "R_")
            module = prefix + re.sub(r"[^A-Za-z0-9]", "_", name)
            source = root / library / (module + ".lean")
            source.parent.mkdir(exist_ok=True)
            shutil.copyfile(args.repository / category / (name + ".lean"), source)
            print(f"Checking {library}.{module}", flush=True)
            subprocess.run(["lean", "-R", str(root), "-o", str(source.with_suffix(".olean")), str(source)],
                           env=environment, check=True)
        bound = root / "A389860Bound.lean"
        shutil.copyfile(directory / bound.name, bound)
        commands = [["lean", "-DautoImplicit=false", "-R", str(root), "-o",
                     str(bound.with_suffix(".olean")), str(bound)]]
        if not args.bound_only:
            commands.append(["lean", "-DautoImplicit=false", str(directory / "A389860Result.lean")])
        outputs = []
        for command in commands:
            result = subprocess.run(command, env=environment, capture_output=True, text=True)
            print(result.stdout, end="")
            print(result.stderr, end="")
            result.check_returncode()
            outputs.append(result.stdout)
        audited = {}
        for name, axioms in re.findall(r"'A389860\.(\w+)' depends on axioms: \[([^\]]*)\]", "\n".join(outputs)):
            audited[name] = set(re.split(r",\s*", axioms.strip())) if axioms else set()
        missing = targets - audited.keys()
        unexpected = {name: items - allowed_axioms for name, items in audited.items() if items - allowed_axioms}
        if missing or unexpected:
            raise RuntimeError(f"Incomplete axiom audit. Missing {missing}, unexpected {unexpected}")


if __name__ == "__main__":
    main()
