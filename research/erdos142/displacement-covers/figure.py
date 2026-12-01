"""Draw four witnesses in the same integer set. Requires ReportLab."""
import argparse
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from reportlab import rl_config
from audit import SMALL, covered

rl_config.useA85 = False

INK, TEAL, RUST, GRAY, LINE, PAPER = '#203435','#116658','#a64729','#62716a','#d2d7cf','#f8f7f1'

def label(c,x,y,text,size,shade=INK,font='Helvetica',center=False):
    c.setFont(font,size); c.setFillColor(HexColor(shade))
    (c.drawCentredString if center else c.drawString)(x,y,text)

def diagram(c,x,y,width,height,large):
    starts=covered(SMALL,4)
    lead=75 if large else 55
    at=lambda i:x+lead+(width-lead-10)*i/42
    step=(height-26)/4
    for d in range(1,5):
        s,a=starts[d]; b=a+d; yy=y+height-13-(d-1)*step
        label(c,x,yy-3,f'd = {d}',16 if large else 10,INK,'Helvetica-Bold')
        label(c,x,yy-14,f'step {s}',11 if large else 7,GRAY)
        c.setStrokeColor(HexColor(LINE));c.setLineWidth(1 if large else .6);c.line(at(0),yy,at(42),yy)
        for j in SMALL:
            c.setFillColor(HexColor(GRAY));c.circle(at(j),yy,2.4 if large else 1.3,stroke=0,fill=1)
        for t,shade,dirn in ((a,TEAL,1),(b,RUST,-1)):
            c.setStrokeColor(HexColor(shade));c.setFillColor(HexColor(shade));c.setLineWidth(1.8 if large else 1.05)
            delta=10 if large else 6
            c.line(at(t),yy+dirn*delta,at(t+2*s),yy+dirn*delta)
            for j in (t,t+s,t+2*s):
                c.line(at(j),yy,at(j),yy+dirn*delta)
                c.circle(at(j),yy,3.8 if large else 2.1,stroke=0,fill=1)
    for i in (0,10,20,30,42):label(c,at(i),y-2,str(i),12 if large else 8,GRAY,center=True)

def draw(path,social):
    width,height=(720,378) if social else (480,157)
    c=Canvas(str(path),pagesize=(width,height),invariant=True)
    c.setTitle('Four displacements in one progression-free set');c.setAuthor('Igor Silva')
    if social:
        c.setFillColor(HexColor(PAPER));c.rect(0,0,width,height,fill=1,stroke=0)
        label(c,36,329,'Covering every displacement',32,INK,'Helvetica-Bold')
        label(c,38,298,'Pairs of triples in sets avoiding four-term progressions',16,GRAY)
        diagram(c,38,47,645,205,True)
        label(c,38,18,'Igor Silva  /  igorsilva.pro',10,GRAY)
    else:diagram(c,4,9,470,140,False)
    c.showPage();c.save()

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);p.add_argument('--social',action='store_true');a=p.parse_args();draw(a.output,a.social)
