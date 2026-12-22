from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as C
navy='#162F44'; teal='#047970'; orange='#AB4C1B'; muted='#567086'; rule='#8B9FAD'; pale='#EEF4F7'; light='#E1F3ED'; peach='#FCEADD'
def start(file,h):
 global c,H
 H=h
 c=canvas.Canvas(file+'.pdf',pagesize=(450,h))
 c.setTitle(file);c.setLineCap(1)
def txt(x,y,s,col=navy,sz=10,b=True):
 c.setFillColor(C(col));c.setFont('Helvetica-Bold' if b else 'Helvetica',sz);c.drawCentredString(x,H-y-sz*0.35,s)
def line(x,y,u,v,col=rule,lw=1.4):
 c.setStrokeColor(C(col));c.setLineWidth(lw);c.line(x,H-y,u,H-v)
def rect(x,y,w,h,col):
 c.setFillColor(C(col));c.roundRect(x,H-y-h,w,h,6,fill=1,stroke=0)
def node(x,y,s,col=teal,r=9):
 c.setFillColor(C(col));c.circle(x,H-y,r,fill=1,stroke=0)
 if s:txt(x,y,s,'#FFFFFF',9)
def graph(pts,edges,colors):
 for a,b in edges:
  same=colors[a]==colors[b]==teal
  line(*pts[a],*pts[b],teal if same else rule,2 if same else 1.35)
 for i,p in enumerate(pts):node(*p,str(i),colors[i])
start('example',133)
rect(0,0,211,133,pale);rect(225,0,225,133,pale)
txt(105,14,'G    /    S = {0, 1, 2}',teal,10)
E=[(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,5),(3,4)]
graph([(105,36),(77,111),(139,111),(35,89),(35,36),(108,82)],E,[teal]*3+[navy,orange,navy])
rect(352,4,95,125,light)
for i,x in enumerate([248,307,400]):txt(x,14,"L"+str(i),muted,9)
graph([(307,39),(373,39),(373,108),(307,108),(248,73),(429,73)],E,[teal]*3+[navy,orange,navy])
txt(248,95,'root',orange,9)
c.save()
start('root',99)
rect(0,0,450,99,pale)
for i,(lab,sub) in enumerate([('{c}','w'),('{a}',''),('{a,b}','r'),('{b}',''),('{a,b}','v')]):
 x=34+i*95
 if i:line(x-95,51,x,51,orange if i<=2 else rule,2)
for i,(lab,sub) in enumerate([('{c}','w'),('{a}',''),('{a,b}','r'),('{b}',''),('{a,b}','v')]):
 x=34+i*95
 node(x,51,sub,orange if i==0 else teal if i in (2,4) else muted)
 txt(x,22,lab,teal if i in (2,4) else navy,11)
 if i in (0,2,4):txt(x,79,['outside P','','first P','','P'][i],muted,9)
c.save()
start('layers',123)
for x,s in [(0,'d'),(66,'d + 1'),(132,'> d + 1'),(279,'d + 1'),(369,'contracted')]:
 rect(x,0,62 if x<130 else 75,123,pale if x else peach);txt(x+(31 if x<130 else 37),13,s,muted,9)
for p in [(31,58,31,93),(31,58,97,38),(31,93,97,38)]:line(*p,teal,2)
for p in [(31,58,97,77),(31,93,97,106),(97,38,97,77),(97,77,149,54),(97,106,184,96),(149,54,184,96),(149,54,186,43),(186,43,184,96),(316,38,316,77),(316,77,406,84),(316,106,406,84)]:line(*p)
for x,y,s in [(31,58,'a'),(31,93,'b'),(97,38,'f'),(316,38,'f')]:node(x,y,s)
for x,y,s in [(97,77,'x'),(97,106,'y'),(149,54,'u'),(186,43,'v'),(184,96,'w'),(316,77,'x'),(316,106,'y')]:node(x,y,s,navy)
node(406,84,'D',navy,13);txt(405,43,'{u,v,w}',muted,9)
line(222,65,263,65,teal,1.8);line(256,59,263,65,teal);line(256,71,263,65,teal)
c.save()
start('reduce',100)
def bag(x,y,s,color):
 rect(x-41,y-14,82,28,light if color==teal else peach)
 txt(x,y,s,color,10)
for x in [50,169]:line(109,18,x,79)
bag(109,18,'{a,b}',orange);bag(50,79,'{a,b,x}',teal);bag(169,79,'{a,b,y}',teal)
txt(56,44,'{a,b}',muted,9);txt(162,44,'{a,b}',muted,9)
line(220,51,253,51,navy,1.4);line(246,46,253,51,navy);line(246,56,253,51,navy)
line(353,17,353,82);bag(353,17,'{a,b,x}',teal);bag(353,82,'{a,b,y}',teal);txt(380,50,'{a,b}',muted,9)
c.save()
