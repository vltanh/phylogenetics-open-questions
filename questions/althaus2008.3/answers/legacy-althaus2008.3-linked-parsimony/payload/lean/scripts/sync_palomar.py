#!/usr/bin/env python3
"""Regenerate standalone Palomar statements/solution; --check is read-only."""
from pathlib import Path
import argparse, re, json
root = Path(__file__).resolve().parents[1]
mods = ["Defs", "Minimum", "Transform", "Histories", "Structure", "Trees", "Subdivision"]
targets = ["selected_parent_reaches_root", "binary_vertex_count", "message_characterization",
    "column_elimination", "transform_exact", "transform_work_exact", "fast_step_exact",
    "forward_characterization", "all_histories_optimum", "trace_lower_bound", "safe_pruning",
    "subdivision_iff_triangle", "nonmetric_subdivision_counterexample",
    "simple_walk_replacement", "bounded_subdivision", "constant_padding_zero"]
source = {m:(root/"LinkedParsimony"/(m+".lean")).read_text() for m in mods}
ns = "LinkedParsimonyChallenge"
def rename(text):
    return text.replace("namespace LinkedParsimony", "namespace "+ns).replace("end LinkedParsimony", "end "+ns)
defs = rename(source["Defs"])
proofs = "\n".join(re.sub(r"^import .*\n", "", rename(source[m]), flags=re.M) for m in mods[1:])
solution = defs + "\n" + proofs
def theorem_headers(text):
    """Find proof assignments outside binders, comments, and string literals.

    In particular, a named argument such as ``(q := q)`` belongs to the
    statement and must never terminate it.  The accepted modules use ``:= by``
    proofs; reject a different declaration shape rather than guessing.
    """
    result = {}
    for match in re.finditer(r"(?m)^theorem\s+(\w+)\b", text):
        stack, depth, string, i = [], 0, False, match.end()
        while i < len(text):
            pair = text[i:i+2]
            ch = text[i]
            if depth:
                if pair == "/-":
                    depth += 1; i += 2; continue
                if pair == "-/":
                    depth -= 1; i += 2; continue
                i += 1; continue
            if string:
                if ch == "\\":
                    i += 2; continue
                if ch == '"':
                    string = False
                i += 1; continue
            if pair == "/-":
                depth = 1; i += 2; continue
            if pair == "--":
                i = text.find("\n", i)
                assert i >= 0, "unterminated theorem header"
                continue
            if ch == '"':
                string = True
            elif ch in "([{":
                stack.append(ch)
            elif ch in ")]}":
                assert stack and stack.pop() == {")":"(", "]":"[", "}":"{"}[ch]
            elif pair == ":=" and not stack:
                assert re.match(r":=\s*by\b", text[i:]), match.group(1)
                result[match.group(1)] = text[match.start():i].rstrip()
                break
            i += 1
        else:
            raise AssertionError("missing proof for " + match.group(1))
    return result

# Regression for the failure mode that can silently truncate independent targets.
assert theorem_headers("theorem named (q : Nat) : f (q := q) = q := by\n  rfl\n") == {
    "named":"theorem named (q : Nat) : f (q := q) = q"}
headers = {}
for text in source.values():
    headers.update(theorem_headers(text))
challenge = defs + "\nnamespace " + ns + "\nopen scoped BigOperators\n"
challenge += "variable {A B I S : Type*}\n"
for name in targets:
    h = headers[name]
    challenge += "\n" + h + " := by\n  sorry\n"
challenge += "\nend " + ns + "\n"
# Solution module variables are inherited in each namespace exactly as in the library.
outputs = {root/"palomar/LinkedParsimony/Challenge.lean":challenge,
           root/"palomar/LinkedParsimony/Solution.lean":solution,
           root/"palomar/LinkedParsimony/comparator.json":json.dumps({
               "challenge_module":"LinkedParsimony.Challenge",
               "solution_module":"LinkedParsimony.Solution",
               "theorem_names":[ns+"."+n for n in targets],
               "definition_names":[],
               "permitted_axioms":["propext","Quot.sound","Classical.choice"],
               "enable_nanoda":True},indent=2)+"\n"}
parser=argparse.ArgumentParser();parser.add_argument("--check",action="store_true");args=parser.parse_args()
for path,data in outputs.items():
    if args.check:
        assert path.read_text()==data, str(path)+" is stale"
    else:
        path.write_text(data)
all_theorems = list(dict.fromkeys(re.findall(r"(?m)^theorem\s+(\w+)", "\n".join(source.values()))))
audit = "import LinkedParsimony.Main\n\n" + "\n".join("#print axioms LinkedParsimony."+n for n in all_theorems)+"\n"
if args.check:
    assert (root/"scripts/Audit.lean").read_text()==audit
else:
    (root/"scripts/Audit.lean").write_text(audit)
for m,text in source.items():
    assert not re.search(r"\b(sorry|admit|axiom)\b",text), m
assert not re.search(r"\b(sorry|admit|axiom)\b",solution)
print(f"{len(targets)} independent targets; {len(all_theorems)} library declarations; definitions and proofs synchronized")
