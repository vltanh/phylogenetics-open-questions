#!/usr/bin/env python3
"""Copy independent definitions and exact target signatures; --check is read only."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "terminal_misranking": "p hp r hr1 hr2 ha0 ha1 ha",
    "ambiguity_inverse": "u",
    "recover_pattern": "u x",
    "empirical_exact_correction": "u x",
    "pooled_uniform": "(α := α)",
    "witness_flattenings": "(α := α)",
    "inverse_witness_mul": "(α := α)",
    "inverse_witness_norm": "(α := α)",
    "deficient_rank_gap": "A V B hVA hAV L hL hV hB",
    "base_score_gap": "(α := α) r hr",
    "strict_score_comparison": "q r hr1 hr2 hclose",
    "stochastic_contraction": "hK p q",
    "pooled_contraction": "p q",
    "terminal_uniform_bound": "p hp ha0 ha1",
    "product_inverse": "M N h",
    "correct_mixture": "w p K R h",
    "correction_error_bound": "w p q K R L hInv hL",
}


def render():
    definitions = (ROOT / "Ambiguity/Defs.lean").read_text()
    definitions = definitions.replace("namespace Ambiguity", "namespace AmbiguityChallenge")
    definitions = definitions.rsplit("end Ambiguity", 1)[0]
    sources = "\n".join((ROOT / "Ambiguity" / f).read_text()
                        for f in ["Channels.lean", "Gap.lean", "Main.lean"])
    challenge = definitions
    solution = definitions.replace("import Mathlib", "import Ambiguity.Main", 1)
    audit = "import Lean.Elab.Command\nimport Ambiguity.Solution\nimport Ambiguity.Main\n\n"
    for name, arguments in TARGETS.items():
        match = re.search(r"^theorem " + re.escape(name) + r"\b([\s\S]*?) := by", sources, re.M)
        if not match:
            raise ValueError(f"No statement found: {name}")
        signature = "theorem " + name + match.group(1)
        challenge += "\n" + signature + " := by\n  sorry\n"
        solution += "\n" + signature + f" := by\n  exact Ambiguity.{name} {arguments}\n"
        audit += f"#print axioms Ambiguity.{name}\n"
    audit += '\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n  let modules : List Name := [`Ambiguity.Channels, `Ambiguity.Defs, `Ambiguity.Gap, `Ambiguity.Main, `Ambiguity.Solution]\n  let mut checked : Nat := 0\n  for (m, d) in env.header.moduleNames.zip env.header.moduleData do\n    if modules.contains m then\n      for c in d.constNames do\n        let axioms ← Lean.collectAxioms c\n        unless axioms.all allowed.contains do\n          throwError "{c} depends on {axioms}"\n        checked := checked + 1\n  unless checked > 0 do\n    throwError "No declarations audited"\n  logInfo m!"Audited {checked} public/private declarations."\n'
    challenge += "\nend AmbiguityChallenge\n"
    solution += "\nend AmbiguityChallenge\n"
    comparator = {
        "challenge_module": "Ambiguity.Challenge",
        "solution_module": "Ambiguity.Solution",
        "theorem_names": ["AmbiguityChallenge." + name for name in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {
        "palomar/Ambiguity/Challenge.lean": challenge,
        "palomar/Ambiguity/Solution.lean": solution,
        "palomar/Ambiguity/comparator.json": json.dumps(comparator, indent=2)+"\n",
        "scripts/Audit.lean": audit,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, expected in render().items():
        output = ROOT / path
        if args.check:
            if not output.exists() or output.read_text() != expected:
                raise SystemExit(f"Stale generated file: {path}")
        else:
            output.write_text(expected)
    print(f"{'checked' if args.check else 'generated'} {len(TARGETS)} exact matching targets")
