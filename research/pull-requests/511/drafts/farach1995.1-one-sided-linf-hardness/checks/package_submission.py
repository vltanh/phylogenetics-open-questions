from pathlib import Path
import zipfile
root=Path(__file__).resolve().parents[1]
output=root/'palomar-source.zip'
with zipfile.ZipFile(output,'w',zipfile.ZIP_DEFLATED) as z:
    for p in sorted(root.rglob('*')):
        if p.is_file() and p != output and '.lake' not in p.parts and '__pycache__' not in p.parts:
            z.write(p,p.relative_to(root))
print(output)
