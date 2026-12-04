"""Regenerate standalone copies of the same Lean definitions and targets."""

from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
sources = lean / "LinkedPattern"
targets = lean / "palomar" / "LinkedPattern"
definitions = (sources / "Defs.lean").read_text()
main = (sources / "Main.lean").read_text()
namespace = "LinkedPattern"
standalone = namespace + "Challenge"
challenge = definitions.replace(namespace, standalone)
solution = main.replace("Defs", "Challenge").replace("namespace " + namespace, "namespace " + standalone)
solution = solution.replace("end " + namespace, "end " + standalone)
(targets / "Challenge.lean").write_text(challenge)
(targets / "Solution.lean").write_text(solution)
