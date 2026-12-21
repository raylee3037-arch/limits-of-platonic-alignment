"""Regenerate the vector figures. Only the Python standard library and ReportLab."""
from pathlib import Path
from math import exp, log1p, log10, log, ceil
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent / "figures"
HERE.mkdir(exist_ok=True)
for name, tt in [("Body","Vera.ttf"),("Head","VeraBd.ttf")]:
    pdfmetrics.registerFont(TTFont(name,str(Path(reportlab.__file__).parent / "fonts" / tt)))

INK, SLATE, RULE = "#142F46", "#425B6C", "#C6D2D6"
TEAL, LIGHT, RED, PALE = "#006761", "#E2F2EF", "#A54429", "#FAE7DE"
WHITE = "#FFFFFF"
W = 444

def chart(name,height):
    c = Canvas(str(HERE / (name + ".pdf")),pagesize=(W,height),invariant=1)
    c.setTitle(name)
    c.setAuthor("")
    return c

def txt(c, x, y, text, size=9, color=INK, face="Body", align="c"):
    c.setFont(face,size)
    c.setFillColor(HexColor(color))
    {"l":c.drawString,"c":c.drawCentredString,"r":c.drawRightString}[align](x,y,text)

def line(c, x1,y1,x2,y2, color=RULE, width=.6):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x1,y1,x2,y2)

def panel(c, x, noise):
    txt(c,x,132, "Exact parity" if not noise else "10% uniform replacement",10.2,INK,"Head","l")
    txt(c,x,114, "A",8.5,SLATE,"Head","l")
    u=43.8
    for j,b in enumerate([(0,0),(1,1),(0,1),(1,0)]):
        x0 = x+22+j*u
        txt(c,x0+u/2,114, str(b[0])+str(b[1]),9,SLATE,"Head")
        for a in range(2):
            y = 78-30*a
            w=(1-noise)*((b[0]^b[1])==a) + noise/2
            if j == 0:
                txt(c,x+4,y+10,str(a),9,SLATE,"Head")
            c.setFillColor(HexColor(TEAL if w>.5 else PALE if w else "#F1F4F5"))
            c.rect(x0+1, y+1, u-2,28,fill=1,stroke=0)
            txt(c,x0+u/2,y+10.4, f"{w:.2f}" if noise else str(round(w)),
                10,WHITE if w>.5 else RED if w else SLATE,"Head" if w else "Body")
    line(c,x+22+2*u,45,x+22+2*u,109,INK,.55)
    txt(c,x+22,28,"Two support components" if not noise else "One support component",
        9.1,TEAL if not noise else RED,"Head","l")
    txt(c,x+22,12,"1 shared direction" if not noise else "0 shared directions",9.1,SLATE,"Body","l")

def parity():
    c = chart("parity",149)
    panel(c,6,0)
    panel(c,237,.1)
    line(c,220,6,220,144)
    c.save()

def no_break(e,n=10_000,d=64):
    return exp(n*log1p(-e*(d-1)/d))

def sample():
    c=chart("samples",172)
    x=lambda a: 39+389*(a+7)/5
    y=lambda b: 28+110*b
    txt(c,39,157,"Probability that all 10,000 triples satisfy the clean relation",9.9,INK,"Head","l")
    for v in [0,.25,.50,.75,1]:
        line(c,x(-7),y(v),x(-2),y(v))
        txt(c,31,y(v)-3,str(round(100*v))+"%",8.2,SLATE,align="r")
    for a,lab in zip(range(-7,-1),["0.1 ppm","1 ppm","10 ppm","100 ppm","0.1%","1%"]):
        line(c,x(a),28,x(a),24,SLATE)
        txt(c,x(a),11,lab,8.3,SLATE)
    c.setLineWidth(2)
    c.setStrokeColor(HexColor(TEAL))
    curve=c.beginPath()
    for n in range(401):
        a=-7+5*n/400
        (curve.moveTo if n==0 else curve.lineTo)(x(a),y(no_break(10**a)))
    c.drawPath(curve,stroke=1,fill=0)
    for a,delta,delta_y in [(-6,6,-15),(-4,10,6)]:
        p=no_break(10**a)
        c.setLineWidth(.8)
        c.setFillColor(HexColor(RED))
        c.setStrokeColor(HexColor(WHITE))
        c.circle(x(a),y(p),3.6,fill=1,stroke=1)
        txt(c,x(a)+delta,y(p)+delta_y,f"{100*p:.2f}%",9,RED,"Head","l")
    c.save()

if __name__=="__main__":
    parity()
    sample()
    print("Two figures written. Sample size for a 95% chance of a violation at 1 ppm:",
          ceil(log(.05)/log1p(-1e-6*63/64)))
