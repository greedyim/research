"""Create a paper draft locally. No catalogue or existing paper is modified."""
import argparse
from datetime import date
import json
from pathlib import Path
import re

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('paper_id')
ap.add_argument('slug')
ap.add_argument('title')
args = ap.parse_args()
pid = args.paper_id
if not re.fullmatch(r'[0-9]{4,}-[A-Z]+', pid) or not re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*',args.slug):
    ap.error('Use an ID such as 0002-A and a lower-case hyphenated slug')
root = Path(__file__).resolve().parents[1]
fid = pid.split('-')[0]
catalogue = json.loads((root/'catalogue.json').read_text(encoding='utf-8'))
if any(p['id']==pid for f in catalogue for p in f['papers']) or any((root/'preprints').glob(pid+'-*')):
    ap.error('Paper ID already exists')
if not args.title.strip() or '\n' in args.title or '\r' in args.title:
    ap.error('Use a one-line title')
dest = root/'preprints'/(pid+'-'+args.slug)
dest.mkdir()
source = dest / 'build' / 'source'
source.mkdir(parents=True)
def write(name, contents):
    (dest/name).write_text(contents,encoding='utf-8')

title = args.title
safe = ''.join({'\\':r'\textbackslash{}','~':r'\textasciitilde{}','^':r'\textasciicircum{}'}.get(c,'\\'+c if c in '&%$#_{}' else c) for c in title)
today = date.today().isoformat()
entry = dict(id=pid,folder=dest.name,title=title,version='0.1',date=today,
             status='Draft',depends=[],checks='',abstract='')
if not any(f['id']==fid for f in catalogue):
    entry = dict(id=fid,area='',title='',summary='',papers=[entry])
write('entry.json',json.dumps(entry,indent=2,ensure_ascii=False)+'\n')
for template in (root / 'tools' / 'template').iterdir():
    data = template.read_text(encoding='utf-8')
    data = data.replace('@@TITLE@@',safe).replace('@@DATE@@',date.today().strftime('%B %d, %Y'))
    (source/template.name).write_text(data,encoding='utf-8')

write('README.md',f"""# [{title}](article.pdf)

{pid} · v0.1 · {today} · Draft

## Contribution and dependencies

## Verification and provenance

## Build

Run in the manuscript directory after adding citations and bibliography entries.

```sh
cd build/source
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cp main.pdf ../../article.pdf
```

## Citation

```bibtex
@misc{{math{pid.replace('-','')}v01,
  title = {{{{{safe}}}}},
  year = {{{today[:4]}}},
  note = {{Mathematics preprint {pid}, version 0.1}}
}}
```

## Version notes
""")
print(dest.relative_to(root))
