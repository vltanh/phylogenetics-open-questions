"""Generate the independent Challenge and library-delegating Solution."""

from pathlib import Path
from re import sub

base = Path(__file__).resolve().parents[1] / "lean"
defs = (base / "MixtureRegions/Defs.lean").read_text()
source = (base / "MixtureRegions/Main.lean").read_text()
theorems = source.split("namespace MixtureRegions\n\n", 1)[1].rsplit("\nend MixtureRegions", 1)[0]
palomar = base / "palomar/MixtureRegions"
challenge = defs.replace("namespace MixtureRegions\n", "namespace MixtureRegionsChallenge\n")
challenge = challenge.replace("end MixtureRegions\n", "\n" + theorems + "\nend MixtureRegionsChallenge\n")
(palomar / "Challenge.lean").write_text(challenge)
solution = """module

public import MixtureRegions.Main

@[expose] public section

namespace MixtureRegionsChallenge

open MixtureRegions

"""
targets = {
    "invert_flips": "T q s",
    "tangent_upper": "D hD hSum T q m hq hm",
    "peak_center_scores": "",
    "excluded_center_scores": "",
    "positive_region": "a b ha hb",
    "negative_region": "a b ha hb",
    "rational_separator_iff": "D hD hSum k M hM represent",
}
bodies = iter(f"exact MixtureRegions.{name} {args}".rstrip() for name,args in targets.items())
proofs = sub(r"\bsorry\b", lambda _: next(bodies), theorems)
(palomar / "Solution.lean").write_text(solution + proofs + "\nend MixtureRegionsChallenge\n")
