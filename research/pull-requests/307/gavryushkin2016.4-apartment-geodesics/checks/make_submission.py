"""Build/verify the deterministic review and Palomar submission archive."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile
import yaml
import jsonschema

ROOT=Path(__file__).resolve().parents[1]
EXCLUDE={"palomar-submission.zip","palomar-submission.sha256","MANIFEST.sha256"}
BAD_SUFFIXES={".aux",".log",".out",".fdb_latexmk",".fls",".pyc"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def content():
    assert (ROOT/"docs/paper.pdf").is_file(), "Build and inspect docs/paper.pdf first"
    files={}
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():continue
        rel=p.relative_to(ROOT)
        if p.name in EXCLUDE or p.suffix in BAD_SUFFIXES:continue
        if any(x in {".lake","__pycache__",".git"} for x in rel.parts):continue
        files[str(rel)]=p.read_bytes()
    manifest="".join(digest(data)+"  "+name+"\n" for name,data in files.items())
    files["MANIFEST.sha256"]=manifest.encode()
    data=io.BytesIO()
    with zipfile.ZipFile(data,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,blob in sorted(files.items()):
            entry=zipfile.ZipInfo(ROOT.name+"/"+name,(2026,11,29,0,0,0))
            entry.compress_type=zipfile.ZIP_DEFLATED
            entry.external_attr=0o100644<<16
            z.writestr(entry,blob,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    return data.getvalue(),manifest,files


def main():
    p=argparse.ArgumentParser();p.add_argument("--check",action="store_true");args=p.parse_args()
    meta=yaml.safe_load((ROOT/"lean/palomar/ApartmentGeodesics/formalization.yaml").read_text())
    schema=json.loads((ROOT/"checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(meta,schema)
    blob,manifest,files=content()
    archive=ROOT/"palomar-submission.zip"
    hashline=digest(blob)+"  palomar-submission.zip\n"
    if args.check:
        assert archive.read_bytes()==blob, "Archive differs from current source"
        assert (ROOT/"MANIFEST.sha256").read_text()==manifest
        assert (ROOT/"palomar-submission.sha256").read_text()==hashline
    else:
        archive.write_bytes(blob)
        (ROOT/"MANIFEST.sha256").write_text(manifest)
        (ROOT/"palomar-submission.sha256").write_text(hashline)
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        assert set(z.namelist())=={ROOT.name+"/"+n for n in files}
        for name,data in files.items():assert z.read(ROOT.name+"/"+name)==data
    print(json.dumps({"status":"archive and metadata PASS","members":len(files),
                      "sha256":digest(blob),"bytes":len(blob)}))


if __name__=="__main__":main()
