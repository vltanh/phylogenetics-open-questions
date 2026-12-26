#!/usr/bin/env python3
"""Generate/check independent Challenge and library-backed Solution.

Definitions are copied byte-for-byte from source commands; selected theorem
headers are copied exactly. This is a source-parity check, not Lean elaboration.
"""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODS = ["Defs", "Likelihood", "Sampling", "Risk", "Spectral"]
PROOFS = {
    "quartet_perturbation": "hd hu",
    "quartet_contrast": "i j k l p q hp hq",
    "separated_score": "c hk hr hp hq ht hsep hsmall",
    "tilted_event": "s p q hp hq",

    "divergence_eq_score_difference": "k r p q",
    "hellinger_le_divergence": "hp hq",
    "l1_sq_le_four_divergence": "hp hq",
    "divergence_le_chisquare": "hr hp",
    "l1_pushforward_le": "f p q",
    "covered_marginal_likelihood_bound": "I f hk hr hp hq hP hQ hscore",
    "product_expectation": "p h",
    "product_mass": "(I := I) hp",
    "histogram_variance": "(I := I) hp hn a",
    "histogram_probability": "sample hn",
    "histogram_score": "sample hn p",
    "expected_saturated_regret": "(I := I) hp hn",
    "expected_category_regret": "n sample hp hn hlaw",
    "simultaneous_marginal_risk": "n sample I f hw hp hq hn hη hε hK hcov hlaw hP hQ hscore",
    "risk_tends_to_zero": "hK hR hε hbound hKlim hηlim",
    "spectral_exp_injective": "hU hV h",
    "normalized_spectral_scale_identifiable": "hU hV hnU hnV ht h",
    "joint_pair_identifiable": "hU hV hrowP hrowR hrepP hrepR hnU hnV ht h",
}


def declarations(text):
    return list(re.finditer(r"(?m)^(?:(?:noncomputable )?def|theorem) ([\w]+)", text))


def read_source():
    defs = []
    targets = {}
    sources = {}
    for module in MODS:
        text = (ROOT / "GTRGaps" / f"{module}.lean").read_text()
        matches = declarations(text)
        for j, m in enumerate(matches):
            stop = matches[j+1].start() if j+1 < len(matches) else text.index("\nend GTRGaps",m.start())
            command = text[m.start():stop].strip()
            # Comments separating commands are outside the declaration itself.
            command = re.split(r"\n\n/[-*]",command,maxsplit=1)[0].rstrip()
            name = m.group(1)
            if m.group(0).startswith("theorem"):
                if name not in PROOFS:
                    continue
                # Named arguments such as `(I := I)` can occur in the
                # statement; all selected theorem proof bodies use `:= by`.
                header = command[:command.index(":= by")].rstrip()
                targets[name] = header
                sources[name] = module
            else:
                defs.append((name, command))
    return defs, targets, sources


def render(import_name, defs, selected, headers, solution):
    out = [f"import {import_name}", "", "open scoped BigOperators", "",
           "namespace GTRGapsChallenge", "",
           "attribute [local instance] Classical.propDecidable", ""]
    out.extend(command + "\n" for _,command in defs)
    for name in selected:
        proof = f"exact GTRGaps.{name} {PROOFS[name]}" if solution else "sorry"
        out.append(headers[name] + " := by\n  " + proof + "\n")
    out.append("end GTRGapsChallenge\n")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    selected = (ROOT/"TARGETS.txt").read_text().split()
    assert len(selected) == len(set(selected))
    assert set(selected) == set(PROOFS)
    defs,headers,sources = read_source()
    assert defs
    assert len(set(name for name,_ in defs)) == len(defs)
    assert all(name in headers for name in selected)
    for name in selected:
        stack=[]
        close={")":"(","]":"[","}":"{"}
        for ch in headers[name]:
            if ch in "([{":
                stack.append(ch)
            elif ch in close:
                assert stack and stack.pop()==close[ch], f"Unbalanced header: {name}"
        assert not stack, f"Truncated header: {name}"
    dest = ROOT/"palomar/GTRGaps"
    dest.mkdir(parents=True,exist_ok=True)
    outputs = {
      "Challenge.lean": render("Mathlib",defs,selected,headers,False),
      "Solution.lean": render("GTRGaps.Main",defs,selected,headers,True),
      "comparator.json": json.dumps({
          "challenge_module":"GTRGaps.Challenge",
          "solution_module":"GTRGaps.Solution",
          "theorem_names":[f"GTRGapsChallenge.{name}" for name in selected],
          "definition_names": [],
          "permitted_axioms":["propext","Quot.sound","Classical.choice"],
          "enable_nanoda":True,
      },indent=2)+"\n",
    }
    for name,content in outputs.items():
        path=dest/name
        if args.check:
            assert path.read_text()==content, f"Out of date: {path}"
        else:
            path.write_text(content)
    challenge=outputs["Challenge.lean"]
    solution=outputs["Solution.lean"]
    assert re.findall(r"(?m)^import (.+)$",challenge)==["Mathlib"]
    assert len(re.findall(r"\bsorry\b",challenge))==len(selected)
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",solution)
    # Compare the literal copied definition commands and theorem headers once
    # more after rendering, independently of output-file equality above.
    for _,command in defs:
        assert command in challenge and command in solution
    for name in selected:
        assert headers[name]+" := by" in challenge
        assert headers[name]+" := by" in solution
    report={"targets":len(selected),"copied_definitions":len(defs),
            "challenge_imports":["Mathlib"],"intentional_challenge_holes":len(selected),
            "solution_admissions":0,"source_mapping":sources,
            "scope":"source parity"}
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
