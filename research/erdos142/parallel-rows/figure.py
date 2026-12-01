"""Draw the three exact examples in the paper as a vector diagram."""
import sys
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

def draw(path):
    c=canvas.Canvas(str(path),pagesize=(490,122),invariant=True)
    c.setTitle('Three pairs of arithmetic progressions with start gap five')
    ink,teal,orange,muted=map(HexColor,['#183B47','#146963','#9E4A2D','#73848B'])
    x0,dx=120,23
    for row,n in enumerate((4,5,6)):
        y=99-35*row
        c.setFillColor(ink)
        c.setFont('Helvetica-Bold',9)
        c.drawString(0,y+1,f'{n} sites in each row')
        c.setFont('Helvetica',8)
        c.drawString(0,y-9,f'longest has {2*n-4} terms')
        c.setStrokeColor(HexColor('#C2CED1'));c.setLineWidth(.48);c.line(x0,y,x0+15*dx,y)
        evens={2*i for i in range(n)};odds={5+2*i for i in range(n)}
        for j in range(16):
            x=x0+j*dx
            if j in evens|odds:
                c.setFillColor(teal if j in evens else orange);c.circle(x,y,3.0,fill=1,stroke=0)
            else:
                c.setStrokeColor(muted);c.setLineWidth(.45);c.line(x,y-2,x,y+2)
            if row==2 and j in [0,4,5,7,9,11,15]:
                c.setFillColor(ink);c.setFont('Helvetica',7);c.drawCentredString(x,y-12,str(j))
        lo,hi=x0+4*dx,x0+(2*n-1)*dx
        c.setStrokeColor(ink);c.setLineWidth(.8)
        c.line(lo,y+5,lo,y+9);c.line(lo,y+9,hi,y+9);c.line(hi,y+9,hi,y+5)
    c.showPage();c.save()

if __name__=='__main__':draw(sys.argv[1])
