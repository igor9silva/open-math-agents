"""Draw the 44-site lower-bound coloring with eight singleton colors."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

out = Path(__file__).with_name("holes.pdf")
c = Canvas(str(out), pagesize=(492, 124), invariant=1)
ink = HexColor("#203f41")
teal = HexColor("#166c71")
gold = HexColor("#a94e31")
muted = HexColor("#577074")
rule = HexColor("#d1dcd6")
holes = {7, 14, 21, 28, 35, 42, 43, 44}
for row in range(7):
    y = 110 - row * 15
    end = min(7 * row + 7, 44)
    c.setFillColor(muted)
    c.setFont("Helvetica", 8)
    c.drawRightString(44, y-2, str(7*row+1) + " to " + str(end))
    c.setStrokeColor(rule)
    c.line(68, y, 68+24*(end-7*row-1), y)
    for x in range(row * 7 + 1, end + 1):
        cx = 68 + (x-1)%7*24
        c.setFillColor(gold if x in holes else teal)
        c.circle(cx,y,4.2,fill=1,stroke=0)
c.setFillColor(ink)
c.setFont("Helvetica-Bold", 11)
c.drawString(257,94,"7-term target, 9 colors")
c.setFillColor(teal)
c.circle(261,71,4.2,fill=1,stroke=0)
c.setFillColor(ink)
c.setFont("Helvetica",9)
c.drawString(273,68,"36 sites in one color")
c.setFillColor(gold)
c.circle(261,50,4.2,fill=1,stroke=0)
c.setFillColor(ink)
c.drawString(273,47,"8 sites, each with its own color")
c.setFillColor(muted)
c.drawString(257,25,"Last full row ends at 42.")
c.save()
