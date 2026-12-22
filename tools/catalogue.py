"""Build CONTENTS.md and overview.pdf. Run with --check for a read-only validation."""
from pathlib import Path
from html import escape
from datetime import date
import argparse
import json
import re
from io import BytesIO

ROOT = Path(__file__).resolve().parents[1]
families = json.loads((ROOT / 'catalogue.json').read_text(encoding='utf-8'))
papers = {}
seen = set()
paths = set()

def require(ok, message):
    if not ok:
        raise SystemExit(message)

for f in families:
    i = f['id']
    require(i.isdigit() and len(i) >= 4 and i not in seen and f['papers'], 'Invalid family ' + i)
    require(f['area'].strip() and f['title'].strip() and f['summary'].strip(), 'Missing family metadata ' + i)
    seen.add(i)
    for p in f['papers']:
        key = p['id']
        require(re.fullmatch(i+r'-[A-Z]+', key) and key not in papers, 'Invalid paper ' + key)
        require(re.fullmatch(r'[A-Za-z0-9-]+', p['folder']), 'Invalid folder')
        path = ROOT / 'preprints' / p['folder']
        require(path not in paths, 'Duplicate folder')
        paths.add(path)
        for file in ['article.pdf', 'build/source/main.tex', 'build/source/references.bib', 'README.md']:
            require((path / file).is_file(), 'Missing ' + str(path / file))
        date.fromisoformat(p['date'])
        require(all(p[k].strip() for k in ('title','version','status','checks','abstract')), 'Incomplete ' + key)
        papers[key] = p

finished = set()
def visit(key, active):
    require(key in papers and key not in active, 'Missing or circular dependency ' + key)
    if key in finished:
        return
    for dep in papers[key]['depends']:
        visit(dep, active | {key})
    finished.add(key)

for key in papers:
    visit(key, set())

def count(n, one, many):
    return str(n)+' '+(one if n == 1 else many)

totals = count(len(families),'family','families')+'  /  '+count(len(papers),'manuscript','manuscripts')
lines = ['# Manuscript map', '', totals, '', '[Overview PDF](overview.pdf) · [History](history.md)', '']
for f in families:
    i = f['id']
    lines += [f"- [{i} · {f['title']}](#family-{i}) — {f['area']}"]
for f in families:
    i = f['id']
    lines += ['', '## Family '+i, '', '**'+f['title']+'** · '+f['area'], '', f['summary']]
    for p in f['papers']:
        d = 'preprints/'+p['folder']
        lines += ['', f"### [{p['id']} · {p['title']}]({d}/article.pdf)", '', p['abstract'], '',
                  f"v{p['version']} · {p['date']} · {p['status']} · [Source and citation]({d}/README.md)", '',
                  p['checks']]
        if p['depends']:
            lines += ['', 'Depends on '+', '.join(f"[{x}](preprints/{papers[x]['folder']}/article.pdf)" for x in p['depends'])+'.']
    if (ROOT / 'implementations' / i / 'README.md').exists():
        lines += ['', f'[Implementation](implementations/{i}/README.md)']
    if (ROOT / 'verification' / i / 'README.md').exists():
        lines += ['', f'[Verification materials](verification/{i}/README.md)']
md = ('\n'.join(lines)+'\n').encode('utf-8')

def make_pdf():
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.lib import colors
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.styles import ParagraphStyle
    from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, KeepTogether
    from reportlab.pdfgen import canvas
    from reportlab import rl_config
    rl_config.invariant = 1
    for alias, file in [('Body','Vera.ttf'),('Bold','VeraBd.ttf')]:
        pdfmetrics.registerFont(TTFont(alias,file))
    import os
    mathfont = Path(os.environ.get('MATH_OVERVIEW_FONT','/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf'))
    if mathfont.is_file():
        pdfmetrics.registerFont(TTFont('Greek', str(mathfont)))
    buf = BytesIO()
    doc = SimpleDocTemplate(buf,pagesize=A4,leftMargin=48,rightMargin=48,topMargin=64,bottomMargin=60,
                            title='Mathematics | Research overview',author='')
    green, dark, grey = '#006960','#18324A','#42596C'
    def para(text, size=10.4, face='Body', color=dark, gap=8):
        text = escape(text)
        if mathfont.is_file():
            text = text.replace('ω', '<font name="Greek">ω</font>')
        else:
            text = text.replace('ωm','omega m').replace('ω²n','omega² n').replace('ω','omega')
        return Paragraph(text,ParagraphStyle('Text',fontName=face,fontSize=size,leading=1.44*size,
                          textColor=colors.HexColor(color),spaceAfter=gap))
    story=[para('Mathematics',27,'Bold',gap=1),para(totals,11,'Body',grey,19)]
    for f in families:
        story.append(KeepTogether([para(f['id']+'   /   '+f['area'].upper(),9,'Bold',green,4),
                         para(f['title'],18,'Bold'),para(f['summary'],11,gap=16)]))
        for p in f['papers']:
            meta = p['id']+'   /   v'+p['version']+'   /   '+p['status']+'   /   '+p['date']
            if p['depends']:
                meta += '   /   Uses '+', '.join(p['depends'])
            story.append(KeepTogether([para(meta,8.8,'Bold',green,5),para(p['title'],13,'Bold',dark,6),
                        para(p['abstract']),para(p['checks'],9.5,'Body',grey,17)]))
    def decorate(c,doc):
        c.setFont('Bold',8)
        c.setFillColor(colors.HexColor(green))
        c.drawString(54,804,'RESEARCH OVERVIEW')
        c.drawRightString(541,804,'MATHEMATICS')
        c.setStrokeColor(colors.HexColor('#BED2D1'))
        c.line(54,794,541,794)
        c.setFont('Body',8)
        c.drawString(54,34,'See CONTENTS.md for the papers, sources and verification materials.')
        c.drawRightString(541,34,str(doc.page))
    doc.build(story,onFirstPage=decorate,onLaterPages=decorate)
    return buf.getvalue()

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--check',action='store_true')
ap.add_argument('--markdown-only',action='store_true')
args=ap.parse_args()
outputs={'CONTENTS.md':md}
if not args.markdown_only:
    outputs['overview.pdf']=make_pdf()
for file,data in outputs.items():
    path=ROOT/file
    if args.check:
        require(path.exists() and path.read_bytes()==data, 'Out of date: '+file)
    else:
        path.write_bytes(data)
print(totals)
