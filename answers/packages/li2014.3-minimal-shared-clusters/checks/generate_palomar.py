"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "SharedClusters"
OUTPUT = LEAN / "palomar" / "SharedClusters"
MAP = Path(__file__).with_name("target-map.json")


def args(stmt):
    s = stmt.strip()
    names = []
    while s[0] in "({[":
        d = {"(": ")", "{": "}", "[": "]"}[s[0]]
        lev = 1
        for i in range(1, len(s)):
            lev += (s[i] == s[0]) - (s[i] == d)
            if not lev:
                break
        if s[0] == "(":
            names.extend(s[1:i].split(":")[0].strip().split())
        s = s[i + 1 :].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def signatures():
    interface = json.loads(MAP.with_name("interface.json").read_text())
    for item in json.loads(MAP.read_text()):
        source = item["source"]
        if source in interface:
            stmt, explicit = interface[source]
            if source in {"two_minima_pair_weight", "weighted_cardinality_tie_is_minimal"}:
                params = " {X : Type*} [Fintype X] [DecidableEq X]"
                yield item, "", "", params + stmt, explicit
                continue
            yield (
                item,
                "variable {X I J : Type*} [Fintype X] [DecidableEq X]",
                "",
                stmt,
                explicit,
            )
            continue
        name = source.split(".")[-1]
        text = (PROOF / (item["module"] + ".lean")).read_text()
        decl = re.search(
            r"^(?:@\[simp\] )?(?:theorem|lemma) " + re.escape(name) + r"\b",
            text,
            re.MULTILINE,
        )
        statement = text[decl.end() :].split(" :=", 1)[0].rstrip()
        assert "\ntheorem" not in statement
        prefix = text[: decl.start()]
        scope = "\n".join(
            re.findall(r"^variable [^\n]+(?:\n    [\[\{][^\n]*)*", prefix, re.MULTILINE)
        )
        omit = re.search(r"^omit [^\n]+ in\n\Z", prefix, re.MULTILINE)
        annotation = omit[0] if omit else ""
        explicit = args(statement)
        if name == "quotient_soft_iff":
            statement = statement.replace(
                "(quotientTree T hP).clades", "(quotientClades T P)"
            )
        if name in {"quotient_shared_iff_legal", "quotient_minimum_supplies_move"}:
            params = """    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
"""
            statement = statement.replace(
                "(quotientTree T hP) (quotientTree U hP)", "V W"
            )
            needle = "    (hP : BlockPartition (T.clades ∪ U.clades) P) "
            statement = (
                statement.replace(needle.rstrip() + "\n", needle)
                .replace(needle, needle.rstrip() + "\n" + params + "    ")
                .replace("\n        {A", "\n    {A")
            )
        assert "quotientTree" not in statement
        yield item, scope, annotation, statement, explicit


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        module = ".ShellDefs" if which == "Challenge" else ""
        code = (
            "module\n\npublic import SharedClusters"
            + module
            + "\n\n@[expose] public section\n"
        )
        code += "namespace SharedClustersChallenge\n\nopen Finset SharedClusters SharedClusters.UniformLength Relation\nopen scoped Classical\n"
        current = None
        for item, scope, annotation, statement, explicit in items:
            if current != scope:
                if current is not None:
                    code += "end\n"
                code += "\nsection\n\n"
                if scope:
                    code += scope + "\n\n"
                current = scope
            term = "sorry"
            if which == "Solution":
                term = (
                    "exact SharedClusters."
                    + item["source"]
                    + (" " + explicit if explicit else "")
                )
                if item["source"] in {
                    "quotient_shared_iff_legal",
                    "quotient_minimum_supplies_move",
                }:
                    term = (
                        """have hv : V = quotientTree T hP := SharedClusters.phyloTree_eq_of_clades V _ hV
  have hw : W = quotientTree U hP := SharedClusters.phyloTree_eq_of_clades W _ hW
  subst V
  subst W
  """
                        + term
                    )
            code += (
                annotation
                + "theorem "
                + item["target"]
                + statement
                + " := by\n  "
                + term
                + "\n\n"
            )
        code += "end\n\nend SharedClustersChallenge\n"
        yield OUTPUT / (which + ".lean"), code
    cfg = {
        "challenge_module": "SharedClusters.Challenge",
        "solution_module": "SharedClusters.Solution",
        "theorem_names": ["SharedClustersChallenge." + x["target"] for x, *_ in items],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUTPUT / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    for path, source in generated():
        if options.check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
