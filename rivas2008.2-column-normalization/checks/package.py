#!/usr/bin/env python3
"""Validate metadata and build an isolated deterministic archive, without running Lean."""
from pathlib import Path
import hashlib
import json
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = {"submission.zip", "submission.sha256", "PACKAGE_MANIFEST.json"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    pal = ROOT / "lean/palomar/ColumnNormalization"
    meta = yaml.safe_load((pal / "formalization.yaml").read_text())
    jsonschema.Draft7Validator(schema).validate(meta)
    config = json.loads((pal / "comparator.json").read_text())
    assert {t["lean"] for t in meta["alignment"]["statements"]} == set(config["theorem_names"])
    assert config["definition_names"] == []
    files = {}
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        name = path.relative_to(ROOT)
        if (name.as_posix() in OUTPUTS or path.suffix in {".aux", ".log", ".out", ".toc", ".pyc", ".pyo"}
                or any(p in {".lake", "__pycache__", ".git"} for p in name.parts)):
            continue
        files[name.as_posix()] = path.read_bytes()
    manifest = {"question":"rivas2008.2", "record_date":"2026-11-29",
        "format":"complete-normalization-result-with-uncompiled-formal-draft",
        "formal_targets":len(config["theorem_names"]),
        "all_new_numbered_results_have_complete_proof_drafts":True,
        "broader_arbitrary_rate_ctmc_question_solved":False,
        "lean_compiled":False, "kernel_verified":False, "comparator_run":False,
        "external_submission":False, "metadata_schema":schema["$id"],
        "metadata_schema_valid":True, "archive_timestamp":"1980-01-01T00:00:00",
        "files":[{"path":n,"bytes":len(d),"sha256":digest(d)} for n,d in files.items()]}
    data = (json.dumps(manifest,indent=2,ensure_ascii=False)+"\n").encode()
    (ROOT/"PACKAGE_MANIFEST.json").write_bytes(data)
    files["PACKAGE_MANIFEST.json"] = data
    archive = ROOT/"submission.zip"
    with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for n,d in sorted(files.items()):
            info = zipfile.ZipInfo(n,(1980,1,1,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info,d,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for n,d in files.items():
            assert z.read(n) == d
    sha = digest(archive.read_bytes())
    (ROOT/"submission.sha256").write_text(sha+"  submission.zip\n")
    print(json.dumps({"metadata_schema_valid":True,"formal_targets":len(config["theorem_names"]),
        "archive_files":len(files),"archive_sha256":sha,"lean_compiled":False},indent=2))


if __name__ == "__main__":
    main()
