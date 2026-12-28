"""Static alignment/admission checks. Does not compile or verify Lean terms."""

from pathlib import Path
import json
import re


def main():
    lean = Path(__file__).resolve().parents[1]
    pal = lean / "palomar/NelpRecognition"
    defs = (lean / "NelpRecognition/Defs.lean").read_text()
    challenge = (pal / "Challenge.lean").read_text()
    solution = (pal / "Solution.lean").read_text()

    def shared(s):
        return s.split("-- BEGIN SHARED DEFINITIONS")[1].split("-- END SHARED DEFINITIONS")[0]

    assert shared(defs) == shared(challenge), "shared definition drift"
    theorem = re.compile(r"^theorem (\w+)\b", re.M)

    def headers(s):
        result = {}
        pairs = {')': '(', ']': '[', '}': '{'}
        for m in theorem.finditer(s):
            depth = []
            quoted = False
            i = m.end()
            while i < len(s):
                c = s[i]
                if quoted:
                    if c == '\\':
                        i += 2
                        continue
                    if c == '"':
                        quoted = False
                elif c == '"':
                    quoted = True
                elif c in '([{':
                    depth.append(c)
                elif c in ')]}':
                    assert depth and depth.pop() == pairs[c], m.group(1)
                elif not depth and s.startswith(':=', i):
                    result[m.group(1)] = re.sub(r"\s+", " ", s[m.end():i]).strip()
                    break
                i += 1
            else:
                raise AssertionError('No top-level proof assignment: ' + m.group(1))
        return result

    ch, so = headers(challenge), headers(solution)
    library = {}
    for p in (lean / "NelpRecognition").glob("*.lean"):
        text = p.read_text()
        library.update(headers(text))
        clean = re.sub(r"/-.*?-/", "", text, flags=re.S)
        clean = re.sub(r"--[^\n]*", "", clean)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", clean), p
    assert ch == so
    assert all(library[k] == v for k, v in ch.items())
    assert solution.count("NelpRecognition.") >= len(ch)
    config = json.loads((pal / "comparator.json").read_text())
    assert set(config["theorem_names"]) == {"NelpRecognitionChallenge." + k for k in ch}
    assert re.findall(r"\bsorry\b", challenge) == ["sorry"] * len(ch)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", solution)
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    print(json.dumps({"status": "passed", "targets": len(ch),
                      "definition_blocks": "exact match",
                      "proof_admissions": 0, "invokes_lean": False, "measured_verification": "checks/kernel-verification.json"}, indent=2))


if __name__ == "__main__":
    main()
