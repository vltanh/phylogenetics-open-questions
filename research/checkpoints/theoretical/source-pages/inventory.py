"""Find catalogued quotations in local primary PDFs. Page numbers are physical, one-based."""
import argparse
import csv
import hashlib
import re
import sqlite3
import subprocess
import tomllib
import unicodedata
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

def words(s):
    s = unicodedata.normalize('NFKC', s).casefold().replace('\xad','')
    return re.findall(r'[^\W_]+', re.sub(r'(\w)-\s*\n\s*(\w)',r'\1\2', s))

def key(s):
    return ' '.join(words(s))

def digest(s):
    return hashlib.sha256(s).hexdigest()

def loadtoml(f):
    return tomllib.loads(f.read_text()) if f.is_file() else {}

def extract(pdf):
    work = subprocess.run(['pdftotext', '-layout', str(pdf), '-'], capture_output=True)
    flow = subprocess.run(['pdftotext', str(pdf), '-'], capture_output=True)
    pages = work.stdout.decode('utf-8',errors='replace').split('\f')
    if pages and not pages[-1].strip():
        pages.pop()
    return pdf, pages, flow.stdout.decode('utf-8',errors='replace').split('\f')[:len(pages)], work.returncode, digest(pdf.read_bytes())

def tsv(path,records):
    with path.open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(records[0]),delimiter='\t',lineterminator='\n')
        w.writeheader()
        w.writerows(records)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('catalogue',type=Path)
    ap.add_argument('papers',type=Path)
    ap.add_argument('out',type=Path)
    args=ap.parse_args()
    with args.catalogue.open() as f:
        qs=[r for r in csv.DictReader(f,delimiter='\t') if r['kind']=='theoretical']
    ids=defaultdict(list)
    for r in qs:
        ids[r['id'].rsplit('.',1)[0]].append(r)
    by_id=defaultdict(list)
    db=sqlite3.connect(args.out/'pages.sqlite')
    db.execute('CREATE VIRTUAL TABLE IF NOT EXISTS pages USING fts5(paper UNINDEXED, page UNINDEXED, body)')
    db.execute('DELETE FROM pages')
    pdfs=sorted(next(f for f in (d/'paper.pdf',d/'arxiv.pdf') if f.exists())
                for d in args.papers.glob('*/*') if (d/'paper.pdf').exists() or (d/'arxiv.pdf').exists())
    with ThreadPoolExecutor(max_workers=4) as pool:
        for pdf,pages,flow,rc,sha in pool.map(extract,pdfs,buffersize=12):
            base=pdf.parent
            meta=loadtoml(base/'files.toml').get('files',{}).get(pdf.name,{})
            keyid=base.name
            db.executemany('INSERT INTO pages VALUES (?,?,?)',((base.parent.name+'/'+keyid,i,t) for i,t in enumerate(flow,1)))
            questions=loadtoml(base/'questions.toml').get('question',[])
            normalized=[[' '+key(t)+' ' for t in pg] for pg in (pages,flow)]
            for r in ids.get(keyid,[]):
                candidates=[q for q in questions if key(q.get('text',''))==key(r['question']) and q.get('kind')=='theoretical']
                basis = 'catalogue text matches source index'
                if not candidates and r['id'] in {'pplacer.1','evans2004.2','lin2018.1'}:
                    q = questions[int(r['id'].rsplit('.',1)[1])-1]
                    if q.get('kind') == 'theoretical' and q.get('location') == r['where']:
                        candidates = [q]
                        basis = 'wording differs; original passage identified by paper, item and location'
                if len(candidates)!=1:
                    continue
                q=candidates[0]
                quote=q.get('quote','')
                phrase=key(quote)
                where=sorted({i for ordering in normalized for i,t in enumerate(ordering,1) if len(phrase.split()) >= 6 and (' '+phrase+' ') in t})
                matched = len(phrase.split()) if where else 0
                fragment = False
                if not where:
                    tokens = phrase.split()
                    for count in (32,24,16,12):
                        if len(tokens)<count: continue
                        windows={' '+' '.join(tokens[j:j+count])+' ' for j in range(len(tokens)-count+1)}
                        pages_seen={i for ordering in normalized for i,t in enumerate(ordering,1)
                                    if any(w in t for w in windows)}
                        if len(pages_seen)==1:
                            where=sorted(pages_seen); matched=count; fragment=True; break
                by_id[r['id']].append(dict(id=r['id'], original_location=r['where'], paper_source=r['link'],
                    pdf_source=meta.get('url',''), pdf_sha256=sha, pdf_page=' '.join(map(str,where)),
                    mapping_basis=basis,matched_words_at_least=matched,quotation_words=len(phrase.split()),
                    formulation_check=('quotation fragment found; verify full text' if fragment else 'normalized full quotation found' if len(where)==1 else
                    'quotation found on multiple pages' if where else
                    'PDF extraction failed' if rc else 'quotation requires manual page check'),
                    quotation_sha256=digest(quote.encode()) if quote else ''))
    db.commit();db.close()
    rows=[]
    for r in qs:
        candidates=by_id[r['id']]
        if candidates and len({(c['pdf_sha256'],c['pdf_page'],c['quotation_sha256']) for c in candidates})==1:
            rows.append(candidates[0])
        else:
            rows.append(dict(id=r['id'],original_location=r['where'],paper_source=r['link'],
                pdf_source='',pdf_sha256='',pdf_page='',mapping_basis='',matched_words_at_least='',quotation_words='',formulation_check='source mapping requires review',
                quotation_sha256=''))
    tsv(args.out/'source-locations.tsv',rows)
    from collections import Counter
    print(len(pdfs),len(rows),Counter(r['formulation_check'] for r in rows))
if __name__=='__main__':
    main()
