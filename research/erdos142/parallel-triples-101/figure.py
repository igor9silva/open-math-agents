"""Draw the article's checked cyclic and interval witnesses as vector figures."""
import argparse
from math import cos,pi,sin
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

INK="#192E30"
TEAL="#12635A"
RUST="#A94C27"
GRAY="#A8B5AF"
PAPER="#F7F6F0"
STARTS=(0,5,10,20,39,44,53,63,68)
INTERVAL=(0,1,2,5,6,7,9,10,12)


def color(hexcode):
    return HexColor(hexcode)


def text(c,x,y,body,size=9,font="Helvetica",shade=INK,align="left"):
    c.setFont(font,size)
    c.setFillColor(color(shade))
    {"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}[align](x,y,body)


def clock(c,x,y,r):
    def at(j,rad):
        a=pi/2-2*pi*j/101
        return x+rad*cos(a),y+rad*sin(a)
    c.setStrokeColor(color(GRAY))
    c.setLineWidth(r*.008)
    c.circle(x,y,r,stroke=1,fill=0)
    for j in range(101):
        c.line(*at(j,r*.947),*at(j,r*1.028))
    for a in STARTS:
        c.setStrokeColor(color(TEAL))
        c.setLineWidth(r*.037)
        p=c.beginPath()
        p.moveTo(*at(a,r))
        for i in range(1,11):p.lineTo(*at(a+i/5,r))
        c.drawPath(p)
        for j in range(3):
            c.setFillColor(color(RUST if j==0 else TEAL))
            c.circle(*at(a+j,r),r*(.028 if j==0 else .024),stroke=0,fill=1)
    for j in (0,25,50,75):
        px,py=at(j,r*1.143)
        text(c,px,py-r*.032,str(j),r*.095,align="center")


def grid(c,x,y,spacing):
    for row in range(3):
        yy=y-row*spacing*2
        text(c,x-spacing*.85, yy-2.5,str(row*21)+"+",7.6,align="right")
        for j in range(13):
            xx=x+j*spacing
            c.setStrokeColor(color(GRAY))
            c.setLineWidth(.55)
            if j in INTERVAL:
                c.setFillColor(color(RUST if not row else TEAL))
                c.circle(xx,yy,2.4,stroke=0,fill=1)
            else:
                c.circle(xx,yy,1.35,stroke=1,fill=0)
            if not row and j in INTERVAL:
                c.setStrokeColor(color("#B8CBC5"));c.setLineWidth(.45)
                c.line(xx,yy-3.1,xx,yy-4*spacing+3.1)
    for j in (0,2,5,7,10,12):
        text(c,x+j*spacing,y+7,str(j),7.3,align="center")


def figures(out):
    out.mkdir(parents=True,exist_ok=True)
    c=Canvas(str(out/"nine-triples.pdf"),pagesize=(445,149),invariant=True)
    text(c,105,137,"The 101-cycle, step 1",10,"Helvetica-Bold",align="center")
    clock(c,105,69,50)
    text(c,328,137,"The 55-point interval, step 21",10,"Helvetica-Bold",align="center")
    grid(c,257,95,11.1)
    text(c,324,20,"Each filled column gives one triple.",8.2,align="center")
    c.showPage();c.save()
    c=Canvas(str(out/"cycle-display.pdf"),pagesize=(440,440),invariant=True)
    c.setFillColor(color(PAPER));c.rect(0,0,440,440,stroke=0,fill=1)
    clock(c,220,220,165)
    text(c,220,224,"9",55,"Helvetica-Bold",align="center")
    text(c,220,197,"parallel triples",14,align="center")
    c.showPage();c.save()
    c=Canvas(str(out/"social-display.pdf"),pagesize=(1200,630),invariant=True)
    c.setFillColor(color(PAPER));c.rect(0,0,1200,630,stroke=0,fill=1)
    text(c,68,510,"Igor Silva",25)
    text(c,65,387,"Nine parallel triples",52,"Helvetica-Bold")
    text(c,65,320,"on the 101-cycle",52,"Helvetica-Bold")
    text(c,69,227,"Every extremal set has exactly 27 points.",25)
    text(c,69,80,"igorsilva.pro",22,"Helvetica-Bold",TEAL)
    clock(c,913,312,194)
    c.showPage();c.save()


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    figures(p.parse_args().out)
