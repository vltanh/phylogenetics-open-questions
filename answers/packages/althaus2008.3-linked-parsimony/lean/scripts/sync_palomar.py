#!/usr/bin/env python3
"""Regenerate standalone Palomar statements and solutions."""
from pathlib import Path
import argparse, re, json
root = Path(__file__).resolve().parents[1]
mods = ["Defs", "Minimum", "Transform", "Histories", "Structure", "Trees", "Subdivision", "Joint", "Chains"]
rows = json.loads((root / "scripts/targets.json").read_text())
targets = [n for _,n,_ in rows]
source = {m:(root/"LinkedParsimony"/(m+".lean")).read_text() for m in mods}
ns = "LinkedParsimonyChallenge"
def rename(text):
    return text.replace("namespace LinkedParsimony", "namespace "+ns).replace("end LinkedParsimony", "end "+ns)
model = rename(source['Defs'])
defs = 'module\n\npublic import LinkedParsimony.Interface\n\nset_option autoImplicit false\n\n@[expose] public section\n'
proofs = "\n".join("namespace " + ns + rename(source[m]).split("namespace "+ns, 1)[1] for m in mods[1:])
solution = defs + "\n" + proofs
def theorem_headers(text):
    """Find proof assignments outside binders, comments, and string literals.

    In particular, a named argument such as ``(q := q)`` belongs to the
    statement and must never terminate it.  The accepted modules use ``:= by``
    proofs. Reject a different declaration shape rather than guessing.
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

# Named arguments inside binders are part of the statement.
assert theorem_headers("theorem named (q : Nat) : f (q := q) = q := by\n  rfl\n") == {
    "named":"theorem named (q : Nat) : f (q := q) = q"}
headers = {}
contexts = {}
for text in source.values():
    found = theorem_headers(text)
    headers.update(found)
    variables = re.findall(r"(?m)^variable .*", text)
    for name in found:
        contexts[name] = variables
challenge = defs + "\nnamespace " + ns + "\nopen scoped BigOperators\n"
for name in targets:
    h = headers[name]
    # Each independent statement inherits exactly its source module's variables.
    # Keeping unrelated variables in one shared context changes universe names.
    challenge += "\nsection\n" + "\n".join(contexts[name]) + "\n"
    challenge += "\n" + h + " := by\n  sorry\nend\n"
challenge += "\nend " + ns + "\n"
# Solution module variables are inherited in each namespace exactly as in the library.
outputs = {root / "LinkedParsimony/Interface.lean": model}
outputs.update({root/"palomar/LinkedParsimony/Challenge.lean":challenge,
           root/"palomar/LinkedParsimony/Solution.lean":solution,
           root/"palomar/LinkedParsimony/comparator.json":json.dumps({
               "challenge_module":"LinkedParsimony.Challenge",
               "solution_module":"LinkedParsimony.Solution",
               "theorem_names":[ns+"."+n for n in targets],
               "definition_names":[],
               "permitted_axioms":["propext","Quot.sound","Classical.choice"],
               "enable_nanoda":True},indent=2)+"\n"})
parser=argparse.ArgumentParser();parser.add_argument("--check",action="store_true");args=parser.parse_args()
for path,data in outputs.items():
    if args.check:
        assert path.read_text()==data, str(path)+" is stale"
    else:
        path.write_text(data)
for m,text in source.items():
    assert not re.search(r"\b(sorry|admit|axiom)\b",text), m
assert not re.search(r"\b(sorry|admit|axiom)\b",solution)
print("Comparison targets and standalone definitions agree.")
