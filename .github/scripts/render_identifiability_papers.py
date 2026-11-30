#!/usr/bin/env python3
"""Render manuscripts and preserve immutable Git blobs for human/agent review.

This job creates blobs only. It never commits, updates refs, or opens PRs.
The caller reviews page images and commits the selected PDF through Git data.
"""
import base64
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import urllib.request

ALLOWED = {"drafts/allman2010.3-filtered-five-taxon-fibres/variants/allman2010.3-filtered-binary-identifiability", "drafts/willson2012.1-hybrid-indegree"}
project = sys.argv[1]
if project not in ALLOWED:
    raise SystemExit("unsupported project")
docs = Path(project) / "docs"
for _ in range(2):
    result = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"], cwd=docs, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout[-14000:])
        raise SystemExit(result.returncode)
log = (docs / "paper.log").read_text(errors="replace")
warnings = [line for line in log.splitlines() if "Overfull" in line or "undefined" in line.lower()]
print("LATEX_REVIEW " + json.dumps({"project":project, "warnings":warnings, "source_commit":os.environ["GITHUB_SHA"]}))

def preserve(path, name, mime):
    content = path.read_bytes()
    payload = json.dumps({"content":base64.b64encode(content).decode(), "encoding":"base64"}).encode()
    request = urllib.request.Request("https://api.github.com/repos/" + os.environ["GITHUB_REPOSITORY"] + "/git/blobs", data=payload, method="POST", headers={"Authorization":"Bearer " + os.environ["GITHUB_TOKEN"],"Accept":"application/vnd.github+json","Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
    with urllib.request.urlopen(request) as response:
        blob = json.load(response)
    print("ARTIFACT " + json.dumps({"path":name,"sha":blob["sha"],"bytes":len(content),"mime":mime,"source_commit":os.environ["GITHUB_SHA"]}), flush=True)

preserve(docs/"paper.pdf", project+"/docs/paper.pdf", "application/pdf")
with tempfile.TemporaryDirectory(prefix="paper-review-") as temp:
    prefix = Path(temp)/"page"
    subprocess.run(["pdftoppm","-r","105","-png",str(docs/"paper.pdf"),str(prefix)],check=True)
    pages = sorted(Path(temp).glob("page-*.png"), key=lambda p:int(re.search(r"(\d+)\.png$",p.name).group(1)))
    for page in pages:
        preserve(page,project+"/review/"+page.name,"image/png")
    print("PAGE_COUNT " + json.dumps({"project":project,"pages":len(pages)}))
