"""Generate a schematic of the two motions, not a numerical solution."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from math import sin, cos, pi
c=canvas.Canvas('paths.pdf',pagesize=(470,153))
def ink(color):
    c.setFillColor(HexColor(color))
    c.setStrokeColor(HexColor(color))
green='#07695F'
gold='#AB572C'
ink('#F1F6F4')
c.roundRect(0,0,470,153,9,stroke=0,fill=1)
def path(fn,a,b,width,col,arrow=False):
    ink(col)
    c.setLineWidth(width)
    p=c.beginPath()
    p.moveTo(*fn(a))
    for i in range(1,151):
        p.lineTo(*fn(a+(b-a)*i/150))
    c.drawPath(p)
    if arrow:
        x,y=fn(b)
        x1,y1=fn(b-.002)
        dx,dy=x-x1,y-y1
        norm=(dx**2+dy**2)**.5
        dx,dy=dx/norm,dy/norm
        p=c.beginPath()
        p.moveTo(x+4*dx,y+4*dy)
        for sign in [1,-1]:
            p.lineTo(x-5*dx+sign*4*dy,y-5*dy-sign*4*dx)
        p.close()
        c.drawPath(p,stroke=0,fill=1)
for i in range(35,-1,-1):
    col=('#B3D4CB' if i>33 else '#CDE6DF' if i>18 else '#D9EEE7')
    path(lambda a:(115+78*cos(a),88+32*sin(a)+.07*(35-i)),0,2*pi,i+1,col)
path(lambda a:(115+78*cos(a),88+32*sin(a)),-2.95,-.5,2.5,green,True)
path(lambda a:(193+17*cos(a),88+17*sin(a)),0,2*pi,1.8,gold)
ink('#879F99')
c.setDash([3,3])
c.setLineWidth(.8)
c.line(210,88,301,88)
c.setDash([])
for r in [48,36,24,12]:
    fn=lambda a:(348+r*cos(a)+.002*r*r,88+r*sin(a))
    path(fn,0,2*pi,1.2,'#DCA987')
    if r>20:
        path(fn,-1.5,1,1.9,gold,True)
ink(gold)
c.circle(348,88,2,fill=1)
for x,col,title in [(115,green,'Around the symmetry axis'),(350,gold,'Through the cross section')]:
    ink(col)
    c.setFont('Helvetica-Bold',11)
    c.drawCentredString(x,14,title)
c.save()
