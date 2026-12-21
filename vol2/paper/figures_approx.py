"""Vector figures, calculated directly from the exact formulas in the note."""
from math import pi, sqrt, cos, sin, log10, log
from pathlib import Path
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(exist_ok=True)
for name,file in [("Body","Vera.ttf"),("Bold","VeraBd.ttf")]:
    pdfmetrics.registerFont(TTFont(name,str(Path(reportlab.__file__).parent/"fonts"/file)))

W=444
ink,slate,line,teal,rust,light,white=("#142F46","#455E70","#CCD8DC","#006761","#A54429","#E1F2EF","#FFFFFF")

def start(name,h):
    c=Canvas(str(OUT/(name+".pdf")),pagesize=(W,h),invariant=1)
    c.setTitle(name.replace("-"," ").title())
    c.setAuthor("")
    c.setLineJoin(1)
    c.setLineCap(1)
    return c

def txt(c,x,y,s,sz=9,col=ink,b=False,side="center"):
    c.setFont("Bold" if b else "Body",sz)
    c.setFillColor(HexColor(col))
    {"center":c.drawCentredString,"left":c.drawString,"right":c.drawRightString}[side](x,y,s)

def seg(c,x,y,u,v,col=line,w=.6):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(w)
    c.line(x,y,u,v)

def dot(c,x,y,r,col,fill=white,width=1.1):
    c.setStrokeColor(HexColor(col))
    c.setFillColor(HexColor(fill))
    c.setLineWidth(width)
    c.circle(x,y,r,fill=1,stroke=1)

def trace(c,xy,col,width):
    path=c.beginPath()
    path.moveTo(*xy[0])
    for point in xy[1:]:
        path.lineTo(*point)
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(col))
    c.drawPath(path)

def gap():
    c=start("gap",179)
    xx=lambda k:35+k*69
    yy=lambda d:31+d*76
    txt(c,1,168,"Mean squared error per coordinate",9.3,slate,True,"left")
    for value in (0,.5,1,1.5):
        y=yy(value)
        seg(c,34,y,385,y,line,.6)
        txt(c,26,y-3,f"{value:.1f}",8.5,slate,False,"right")
    for i in range(6):
        x=xx(i)
        seg(c,x,28,x,31,slate)
        txt(c,x,17,str(3**(i+1)),8.5,slate)
    txt(c,208,2,"Columns in the grid (log scale)",8.6,slate)
    for f,color in [(lambda n:1+3/(n+2),rust),(lambda n:6/(n+2),teal)]:
        vals=[f(3**(i+1)) for i in range(6)]
        trace(c,[(xx(i/60),yy(f(3**(i/60+1)))) for i in range(301)],color,1.9)
        for i,v in enumerate(vals):
            dot(c,xx(i),yy(v),2.7,color,white,1.5)
        txt(c,391,yy(vals[-1])-3,f"{vals[-1]:.4f}",9.7,color,True,"left")
    txt(c,209,119,"Separate inputs on the triangle",9.2,rust,True,"left")
    txt(c,170,63,"Same input on both incident edges",9.2,teal,True,"left")
    txt(c,170,50,"Also the optimum on any edge alone",8.5,slate,False,"left")
    c.save()

def wiring():
    c=start("wiring",170)
    for ix,x in enumerate((109,333)):
        col=(teal,rust)[ix]
        txt(c,x,158,["Shared input","Separate inputs"][ix],10.9,col,True)
        centers=[(x,121),(x+65,42),(x-65,42)]
        labels=[(x,137),(x+65,17),(x-65,17)]
        def points(j):
            X,Y=centers[j]
            return ((X-10,Y),(X+10,Y))
        # In the second drawing outgoing a and incoming b occupy different ports.
        orders=[(1,0),(0,1),(0,1)]
        P=[]
        for j in range(3):
            ps=points(j)
            if ix==0:
                P.append((ps[0],ps[1]))
            else:
                P.append((ps[orders[j][0]],ps[orders[j][1]]))
        for j in range(3):
            k=(j+1)%3
            a=P[j][0]
            b=P[k][ix]
            seg(c,*a,*b,col,1.75)
        for j in range(3):
            X,Y=centers[j]
            c.setFillColor(HexColor(white))
            c.setStrokeColor(HexColor(line))
            c.setLineWidth(.75)
            c.roundRect(X-22,Y-11,44,22,11,stroke=1,fill=1)
            for k,(x1,y1) in enumerate(P[j]):
                active=(k==0 or ix==1)
                dot(c,x1,y1,7.65,col if active else line,col if active else white,.6)
                txt(c,x1,y1-2.85,"ab"[k],8.4,white if active else slate,True)
            txt(c,*labels[j],f"View {j+1}",8.6,slate)
    seg(c,222,12,222,163,line,.55)
    c.save()

def board():
    c=start("grid",105)
    for k in range(3):
        for j in range(9):
            x=7+22*j
            y=18+22*(2-k)
            cell=teal if (k,j)==(1,3) else light if k==1 or j==3 else "#F1F4F5"
            c.setFillColor(HexColor(cell))
            c.rect(x,y,20.3,20.3,stroke=0,fill=1)
            if (k,j)==(1,3):
                txt(c,x+10.15,y+6.3,"x",10.7,white,True)
            elif k==1 or j==3:
                dot(c,x+10.15,y+10.15,1.7,teal,teal,.4)
    txt(c,7,91,"A grid of 3 rows and 9 columns",9.6,ink,True,"left")
    txt(c,227,80,"11 possible partners of x",10,ink,True,"left")
    txt(c,227,60,"9 in the same row, including x",9,teal,True,"left")
    txt(c,227,45,"2 more in the same column",9,teal,True,"left")
    txt(c,227,22,"All allowed pairs carry equal mass.",8.8,slate,False,"left")
    c.save()

def modes():
    c=start("modes",161)
    a=pi*(sqrt(5)-1)/2
    def X(k):return 37+342*log(k)/log(144)
    def Y(z):return 36+24.3*(log10(z)+4)
    txt(c,0,150,"Best scalar error (log scale)",9.3,slate,True,"left")
    for j in range(5):
        y=Y(10**(-j))
        txt(c,31,y-3,["1","0.1","0.01","0.001","0.0001"][j],7.8,slate,False,"right")
        seg(c,36,y,380,y,line)
    for k in (1,2,3,5,8,13,21,34,55,89,144):
        txt(c,X(k),19,str(k),8.4,slate)
    txt(c,208,3,"Maximum polynomial degree (log scale)",8.6,slate)
    first=2*(1-abs(cos(a)))
    seg(c,X(1),Y(first),X(144),Y(first),rust,1.6)
    txt(c,386,Y(first)-3,"1.2753",9,rust,True,"left")
    txt(c,142,Y(first)-13,"Preserve the first harmonic",9,rust,True,"left")
    best=first
    path=[(X(1),Y(best))]
    dots=path.copy()
    for k in range(2,145):
        nextv=2*(1-abs(cos(k*a)))
        if nextv < best:
            path.append((X(k),Y(best)))
            best=nextv
            path.append((X(k),Y(best)))
            dots.append(path[-1])
    trace(c,path,teal,1.8)
    for xy in dots:
        dot(c,*xy,2.25,teal,white,1.3)
    txt(c,386,Y(best)-3,"0.000095",8.7,teal,True,"left")
    txt(c,68,51,"Choose any harmonic",9,teal,True,"left")
    txt(c,68,40,"up to the degree limit",9,teal,True,"left")
    c.save()

if __name__=="__main__":
    gap()
    wiring()
    board()
    modes()
