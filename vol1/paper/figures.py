"""Render the explicit order-four examples as vector diagrams for main.tex."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
import reportlab

HERE = Path(__file__).resolve().parent / 'figures'
HERE.mkdir(exist_ok=True)
for name, file in [('Sans','Vera.ttf'),('Bold','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(name, str(Path(reportlab.__file__).parent/'fonts'/file)))
INK='#183247'
GRAY='#485E6D'
LINE='#C1CCD0'
DARK='#006661'
RUST='#A44128'
N=4
I=range(N)

def label(c,x,y,s,size=9,col=INK,face='Sans',align='c'):
    c.setFillColor(HexColor(col))
    c.setFont(face,size)
    {'l':c.drawString,'c':c.drawCentredString,'r':c.drawRightString}[align](x,y,s)

def grid(c,x,y,u,entries,color):
    for j in I:
        for k in I:
            v=entries(j,k)
            px,py=x+u*k,y+(3-j)*u
            c.setFillColor(HexColor(color if v else '#F5F8F8'))
            c.rect(px,py,u,u,stroke=0,fill=1)
            if v: label(c,px+u/2,py+u/2-3.05,str(v),8.9,'#FFFFFF','Bold')
    c.setStrokeColor(HexColor(LINE))
    c.setLineWidth(.42)
    for l in range(5):
        c.line(x+u*l,y,x+u*l,y+4*u)
        c.line(x,y+u*l,x+4*u,y+u*l)

def slices():
    c=Canvas(str(HERE/'slices.pdf'),pagesize=(428,161),invariant=1)
    c.setTitle('Squared entries by first index')
    for i in I:
        x=98+85*i
        label(c,x+29,149,f'a = {i}',9,GRAY,'Bold')
        grid(c,x,80,14.5,lambda j,k: (3 if i==0 else 2) if i==j==k else 0,DARK)
        grid(c,x,9,14.5,lambda j,k: int((i==0 and j==k!=0) or
            (j==0 and i==k!=0) or (k==0 and i==j!=0)),RUST)
    for y,name,col in [(110,'Diagonal',DARK),(39,'CW',RUST)]:
        label(c,0,y+2,name,10,col,'Bold','l')
        label(c,0,y-11,'squared',8.5,GRAY,'Sans','l')
    c.save()

def masked():
    H=[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]
    K=[r[:3]+[-r[3]] for r in H]
    def entry(a,j,k):
        q=sum(x*y for x,y in zip(H[j],K[k]))
        return (q-1)**2 if a==0 else (H[j][a]+K[k][a])**2
    c=Canvas(str(HERE/'mixed.pdf'),pagesize=(428,157),invariant=1)
    c.setTitle('Equal two-coordinate masses after the common change of basis')
    for i in range(5):
        x=61+74*i
        label(c,x+28,145,f'a = {i}' if i<4 else 'Sum',9,GRAY,'Bold')
        if i==4:
            c.setStrokeColor(HexColor(LINE))
            c.line(x-9,8,x-9,138)
        grid(c,x,79,14,lambda j,k: (3 if i==0 else 2) if i<4 else 9,DARK if i<4 else INK)
        grid(c,x,9,14,lambda j,k: entry(i,j,k) if i<4 else sum(entry(a,j,k) for a in I),
             RUST if i<4 else INK)
    for yy,name,col in [(107,'First',DARK),(37,'Second',RUST)]:
        label(c,0,yy+1,name,9.1,col,'Bold','l')
        label(c,0,yy-11,'squared',8.5,GRAY,'Sans','l')
    c.save()

if __name__ == '__main__':
    slices()
    masked()
