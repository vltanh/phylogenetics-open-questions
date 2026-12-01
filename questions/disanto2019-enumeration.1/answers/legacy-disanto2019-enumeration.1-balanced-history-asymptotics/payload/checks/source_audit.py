#!/usr/bin/env python3
"""Check the preserved PR interfaces and exact current mathematical sources."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def headers(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    result = {}
    for match in re.finditer(r"(?m)^(?:@\[[^\n]*\] )?theorem ([\w.]+)", text):
        depth, index = 0, match.end()
        while index < len(text):
            if text[index:index + 2] == ":=" and depth == 0:
                result[match.group(1)] = " ".join(text[match.end():index].split())
                break
            if text[index] in "([{":
                depth += 1
            elif text[index] in ")]}":
                depth -= 1
            index += 1
        else:
            raise AssertionError("Missing theorem body: " + match.group(1))
    return result


fidelity = json.loads((ROOT / "checks/target-fidelity.json").read_text())
assert fidelity["original_public_theorem_headers_preserved"] == 46
assert fidelity["submission_target_headers_preserved"] == 13
for entry in fidelity["original_files"]:
    path = ROOT / entry["file"]
    assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["sha256"], path
    assert headers(path.read_text()) == entry["theorem_headers"], path
receipt = json.loads((ROOT / "checks/kernel-verification.json").read_text())
assert receipt["whole_library_audit"]["declarations"] == 306
assert receipt["comparator"]["targets"] == 13
assert receipt["comparator"]["nanoda"] and receipt["comparator"]["lean_default"]
print("PASS: 46 original library headers, 13 original target statements and exact mathematical source hashes")
