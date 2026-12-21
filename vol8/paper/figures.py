"""Vector figures from the checked data and the stated finite examples.
Requires ReportLab with its bundled Vera fonts. No network or system fonts.
"""
from pathlib import Path
from math import cos,sin,pi,hypot,log2,sqrt
import json
import reportlab
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'figures'
OUT.mkdir(exist_ok=True)
INK='#173146'
DARK='#00685E'
SEA='#058574'
AQUA='#DBEFEB'
RUST='#9B432C'
RED='#B55235'
SAND='#F8E8E1'
BLUE='#446888'
SLATE='#465D70'
GREY='#8399A5'
HAIR='#C3D1D4'
LIGHT='#ECF1F3'
WHITE='#FFFFFF'
WIDTH=452
for k,f in [('R','Vera.ttf'),('B','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(k,str(Path(reportlab.__file__).parent/'fonts'/f)))

def from_results(stem):
    return json.loads((ROOT.parent/'results'/(stem+'.json')).read_text(encoding='utf8'))

def start(name,h):
    global c
    c=canvas.Canvas(str(OUT/(name+'.pdf')),pagesize=(WIDTH,h),invariant=1,pageCompression=1)
    c.setTitle(name)
    c.setLineCap(1)
    c.setLineJoin(1)

def label(x,y,s,size=9,color=INK,bold=False,side='l'):
    k='B' if bold else 'R'
    c.setFillColor(HexColor(color))
    c.setFont(k,size)
    f={'l':c.drawString,'r':c.drawRightString,'m':c.drawCentredString}[side]
    w=pdfmetrics.stringWidth(str(s),k,size)
    at=x-w*dict(l=0,m=.5,r=1)[side]
    assert at>=-.3 and at+w<=WIDTH+.3,(s,x,w)
    f(x,y,str(s))

def line(x,y,u,v,color=HAIR,width=.8,dash=None):
    c.setStrokeColor(HexColor(color));c.setLineWidth(width)
    c.setDash(dash or [])
    c.line(x,y,u,v)
    c.setDash([])

def dot(x,y,r,fill=INK,edge=None,s=.8):
    c.setLineWidth(s);c.setStrokeColor(HexColor(edge or fill))
    c.setFillColor(HexColor(fill))
    c.circle(x,y,r,fill=1,stroke=int(edge is not None))

def rect(x,y,w,h,col,stroke=None,r=0):
    c.setFillColor(HexColor(col));c.setStrokeColor(HexColor(stroke or col))
    c.setLineWidth(.7)
    c.roundRect(x,y,w,h,r,stroke=int(stroke is not None),fill=1)

def arrow(x,y,u,v,col=DARK,width=1.25,dash=None):
    r=hypot(u-x,v-y);a=(u-x)/r;b=(v-y)/r
    line(x,y,u-2*a,v-2*b,col,width,dash)
    p=c.beginPath();p.moveTo(u,v);p.lineTo(u-5*a-2.3*b,v-5*b+2.3*a)
    p.lineTo(u-5*a+2.3*b,v-5*b-2.3*a);p.close()
    c.setFillColor(HexColor(col));c.drawPath(p,fill=1,stroke=0)

def path(xy,col,w=1.5,dash=None):
    xy=list(xy)
    if len(xy)<2:return
    p=c.beginPath()
    p.moveTo(*xy[0])
    for a in xy[1:]:p.lineTo(*a)
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.setDash(dash or [])
    c.drawPath(p,stroke=1,fill=0)
    c.setDash([])

def mid(x,y,s,size=9,color=INK,bold=False):
    label(x,y,s,size,color,bold,'m')

def finish():
    c.showPage()
    c.save()

def axis(xx,yy,xt,yt,w,h,xtitle,title,font=8.5):
    x0,x1=xx;y0,y1=yy
    x=lambda a:x0+(x1-x0)*a/w
    y=lambda b:y0+(y1-y0)*b/h
    label(x0,y1+11,title,9.1,INK,True)
    for t,s in yt:
        line(x0,y(t),x1,y(t),HAIR,.55)
        label(x0-6,y(t)-2.9,s,font,SLATE,False,'r')
    for t,s in xt:
        line(x(t),y0-3,x(t),y0,SLATE,.75)
        mid(x(t),y0-13,s,font,SLATE)
    line(x0,y0,x1,y0,SLATE,.8)
    mid((x0+x1)/2,y0-27,xtitle,8.8,INK)
    return x,y

def choices():
    start('choices',152)
    X=(147,264,381)
    for x,name,r,col in zip(X,('Apple','Elephant','Rat'),(8,18,8),(RED,'#77848F','#77848F')):
        dot(x,126,r,col)
        mid(x,94,name,9.7,INK,True)
    label(6,90,'Question',8.9,SLATE,True)
    line(4,82,448,82)
    for y,l,vars_,pair,col,fill in [(58,'Same colour',('red','grey','grey'),(1,2),DARK,AQUA),
                                    (21,'Same size',('small','large','small'),(0,2),RUST,SAND)]:
        label(6,y-3,l,9.2,col,True)
        a,b=[X[i] for i in pair]
        if pair[0]==1:line(a,y,b,y,col,1.4)
        else:path([(a,y),(a,y-16),(b,y-16),(b,y)],col,1.35)
        for i,x in enumerate(X):
            if i in pair:
                rect(x-33,y-10,66,20,fill,None,4)
            mid(x,y-3.1,vars_[i],9.5,col if i in pair else SLATE,i in pair)
    finish()

def hbinary(x):
    return -x*log2(x)-(1-x)*log2(1-x) if 0<x<1 else 0.

def request():
    start('request',216)
    r=from_results('request')
    D=sorted(r['controller'],key=lambda a:a['B'])
    a,b=r['crossing']['budget'],r['crossing']['mse']
    x,y=axis((33,438),(36,181),[(0,'0'),(.2,'.2'),(.4,'.4'),(2/3,'2/3'),(.8,'.8'),(1,'1')],
            [(0,'0'),(.1,'.1'),(.2,'.2'),(.3,'.3')],1,.30,'Request information (bits)','Worst mean squared error')
    T=[1-i/2000 for i in range(2001)]
    B=[(1-hbinary(t/2),2-2*sqrt(.75+.25*(1-t)**2)) for t in T]
    path([(x(t),y(v))for t,v in B],BLUE,1.45,[4,3])
    line(x(a),y(0),x(a),y(b),SLATE,.85,[2,2])
    path(((x(d['B']),y(d['positive']))for d in D if d['B']>=a-1e-12),SEA,1,[2.1,2.8])
    V=[((1-hbinary(t/2))*2/3,2-2*sqrt(.25+.75*(1-t)**2))for t in T]
    path(((x(t),y(v))for t,v in V if t<=a and v<=.30),RUST,1,[2.1,2.8])
    path([(x(d['B']),y(d['positive']))for d in D if d['B']<=a+1e-12],DARK,2.35)
    path([(x(a),y(b))]+[(x(t),y(v))for t,v in V if t>=a]+[(x(1),y(0))],RED,2.35)
    dot(x(a),y(b),3,INK)
    dot(x(2/3),y(0),3,RED)
    # Direct labels, with leaders to the two pieces of the lower envelope.
    label(356,183,'No object',8.8,BLUE,True)
    line(329,186,350,186,BLUE,1.3,[4,3])
    label(65,84,'Closer orientation',8.9,DARK,True)
    arrow(165,90,x(.36),y(min(D,key=lambda d:abs(.36-d['B']))['positive'])-4,DARK,.95)
    label(322,92,'Reversed sign',8.9,RUST,True)
    arrow(325,86,x(.615)+2,y(min(V,key=lambda d:abs(.615-d[0]))[1])+4,RUST,.95)
    label(x(a)-6,y(b)-15,'0.562',8.7,INK,True,'r')
    label(x(.735),y(.26),'Dotted extensions',8.5,SLATE)
    label(x(.735),y(.26)-11,'show the other sign.',8.5,SLATE)
    finish()

def jump():
    from math import atan
    start('jump',190)
    for j in range(2):
        l=30+229*j
        x,y=axis((l,l+180),(32,159),[(i/5,'0' if not i else '1' if i==5 else '.'+str(2*i))for i in range(6)],
            [(i/10,'0' if not i else '.'+str(i))for i in range(5)]if not j else [(i/100,'0' if not i else '.%02d'%i)for i in (0,4,8,12)],
            1,.4 if not j else .12,'Reliability r',
            ('Current tilt (radians)','Discrepancy between copies')[j])
        def curve(t):
            a=.5*atan(2*sqrt(3)*t/(3+t*t))
            return 2*(1-t*t)*sin(a)**2 if j else a
        rows=[z for z in from_results('jump')if z['z']==.4 and z['beta']==.5]
        lo,hi=.4,next(z['reliability']for z in rows if z['fraction']==.999999)
        path([(x(t/400),y(curve(t/400)))for t in range(161)],GREY,1.25,[3,2])
        path([(x(t/400),y(curve(t/400)))for t in range(160,401)],DARK,1.9)
        if j:
            line(l,y(curve(lo)),l+180,y(curve(lo)),RUST,1,[4,2])
            label(l+1,y(curve(lo))+5,'0.0707',8.3,RUST,True)
            mid(x(.56),y(.025),'Two choices',8.6,INK,True)
            mid(x(.56),y(.025)-11,'at the boundary',8.6,SLATE)
        else:
            label(l+3,y(.34),'Same error limit',8.5,SLATE)
            label(l+3,y(.34)-11,'different tilts',8.6,SLATE)
        for v in (lo,hi):
            line(x(v),y(0),x(v),y(curve(v)),GREY,.85,[2,2])
            dot(x(v),y(curve(v)),3,RED,WHITE,.55)
    finish()

def access():
    start('access',173)
    for x,s in [(3,'1   Write once'),(174,'2   Learn now'),(329,'3   Ask later')]:
        label(x,155,s,9.5,INK,True)
    line(3,145,448,145)
    # Same public record has two consumers. The private path never enters the learner.
    rect(3,63,100,51,LIGHT,None,4)
    mid(53,95,'Object and',9.2,INK,True)
    mid(53,81,'request i',9.2,INK,True)
    mid(53,51,'Object released',8.4,SLATE)
    rect(168,75,118,28,AQUA,None,4)
    mid(227,86,'Public record',9.3,DARK,True)
    arrow(103,89,168,89,DARK)
    line(135,89,135,24,RUST,1.25)
    arrow(135,24,168,24,RUST,1.25)
    dot(135,89,2.4,INK)
    rect(168,10,118,28,SAND,None,4)
    mid(227,21,'Private state',9.3,RUST,True)
    arrow(227,103,227,116,DARK)
    rect(168,116,118,22,DARK,None,4)
    mid(227,124,'JEPA encoder',9.2,WHITE,True)
    label(160,124,'Late hint',8.7,SLATE,False,'r')
    arrow(162,127,168,127,SLATE,1)
    rect(346,46,102,30,INK,None,4)
    mid(397,58,'Later answer',9.1,WHITE,True)
    path([(286,89),(315,89),(315,68)],DARK,1.25)
    arrow(315,68,346,68,DARK)
    path([(286,24),(315,24),(315,54)],RUST,1.25)
    arrow(315,54,346,54,RUST)
    mid(397,109,'New request j',9.2,SLATE)
    arrow(397,103,397,76,SLATE)
    finish()

def bit():
    start('bit',210)
    x,y=axis((30,201),(43,168),[(i,str(i))for i in range(0,9,2)],[(i,str(i+32))for i in range(0,9,2)],
             8,8,'Individually addressed observations','Private bits for 8 observations',8.3)
    for i in list(range(7))+[8]:
        if i:line(x(i),y(0),x(i),y(i),HAIR,1.14)
        dot(x(i),y(i),3,DARK)
        if i:dot(x(i),y(0),2.55,WHITE,RUST,1.3)
    label(39,y(6.8),'Cyclic',9,DARK,True)
    label(39,y(5.9),'one more bit per singleton',8.25,SLATE)
    label(x(4),y(.55),'Split',8.8,RUST,True)
    x,y=axis((261,442),(43,168),[(i,str(i))for i in (1,8,16,24,32)],[(i/4,k)for i,k in enumerate(('4','4.25','4.5','4.75','5'))],
             32,1,'Observations, all addressed separately','Cyclic bits per observation',8.3)
    line(x(1),y(1),x(32),y(1),DARK,1.75)
    path([(x(n),y(min(1,4/n))) for n in range(1,33)],RED,1.75)
    for n in (4,8,16,24,32):dot(x(n),y(min(1,4/n)),2.2,RED)
    label(438,y(.88),'Exact',8.8,DARK,True,'r')
    label(343,y(.62),'Feasible',8.8,RUST,True)
    label(343,y(.52),'at C up to 1/16',8.4,SLATE)
    arrow(358,y(.48),x(17),y(4/17)+5,RUST,.95)
    mid(225,4,'All future answers must be exactly recoverable in both panels.',8.5,SLATE)
    finish()

def ring():
    start('ring',212)
    rings=from_results('rings')
    assert [r['valid'] for r in rings]==[2,8]
    for j,r in enumerate(rings):
        cx=110+231*j
        mid(cx,198,'One shared orientation' if not j else 'Six additional sign patterns',9.65,INK,True)
        v=lambda a,t:(cx+t*cos(a),112+t*sin(a))
        A=[pi/2-2*pi*i/5 for i in range(5)]
        S=[v(a,59)for a in A];S.append(S[0])
        path(S,HAIR,1.65)
        for k,a in enumerate(A):
            col=RUST if j and k in (1,4)else DARK
            dot(*S[k],10.2,col)
            mid(S[k][0],S[k][1]-2.75,str(k+1),8.5,WHITE,True)
            u,z=v(a-pi/5,59*cos(pi/5))
            dot(u,z,12,WHITE)
            angle=r['k'][k]*pi/6
            d,h=9*cos(angle),9*sin(angle)
            col=RUST if j and k==4 else INK
            line(u-d,z-h,u+d,z+h,col,2)
            u,z=v(a-pi/5,69)
            mid(u,z-3,str(r['k'][k]),9,col,True)
        mid(cx,113,'+ + + + +' if not j else '+ – + + –',10.5,RUST if j else DARK,True)
        mid(cx,99,'determinants',8.2,SLATE)
        mid(cx,27,'0, 1, 2, 3, 4' if not j else '0, 1, 2, 3, 2',9,INK,True)
        mid(cx,11,'No mixed reflection' if not j else 'Reflect requests 2 and 5',8.9,SLATE)
    finish()

def answer_point(A,w):
    R=D=0.
    for t,count in A['hist'].items():
        h=[int(i)for i in t.split(',') if int(i)]
        p=[i/sum(h)for i in h];mass=count*sum(h)/A['questions']
        if w==0:
            R-=mass*sum(a*log2(a)for a in p)
            continue
        for k in range(1,len(p)+1):
            t=sum(p[:k])/(1+(k-1)*w)
            if k==len(p)or p[k]<=w*t:break
        D+=mass*(1-t)
        R+=mass*((1-t)*log2(w)-sum(i*log2(max(w,i/t))for i in p))
    return R,D

def answers():
    start('answers',192)
    rows=from_results('triplets')
    x,y=axis((38,438),(33,163),[(i/5,'0' if not i else '1' if i==5 else '.'+str(2*i))for i in range(6)],
             [(i/10,str(10*i)+'%')for i in range(4)],1.08,.36,'Information about the answer (bits)','Wrong answers')
    for key,col in [('odd-one-out',DARK),('2afc',RED)]:
        A=rows[key]['majority']
        for w,b,d in A['curve']:
            h,g=answer_point(A,w)
            assert abs(h-b)+abs(g-d)<1e-10
        pts=[answer_point(A,(i/400)**2) for i in range(400,-1,-1)]
        path([(x(t),y(v))for t,v in pts],col,2)
        for t,v in [pts[0],pts[-1]]:dot(x(t),y(v),2.9,col)
        label(x(t),y(0)+7,'%.3f'%t,8.5,col,True,'r')
    label(x(.40),y(.22),'Odd image out of three',9,DARK,True)
    label(x(.40),y(.22)-12,'17,538 strict majorities',8.55,SLATE)
    label(x(.49),y(.338),'Two-alternative choice',9,RUST,True)
    label(x(.49),y(.338)-12,'4,771 strict majorities',8.55,SLATE)
    line(x(.47),y(.34)+2,x(.40),y(.34)+2,RED,2)
    line(x(.38),y(.22)+2,x(.31),y(.22)+2,DARK,2)
    finish()

def component():
    start('component',168)
    label(3,150,'Three possible answer pairs',9.1,INK,True)
    left,right=28,157
    for v,t,color in [(left,'Colour',DARK),(right,'Size',RUST)]:
        mid(v,126,t,8.9,color,True)
    for yn,yn2,name in [(103,103,'Elephant'),(103,45,'Rat'),(45,45,'Apple')]:
        x1,x2=left+21,right-21
        line(x1,yn,x2,yn2,BLUE,1.25)
        xx,yy=(left+right)/2,(yn+yn2)/2
        w=pdfmetrics.stringWidth(name,'R',8.8)
        rect(xx-w/2-4,yy-6,w+8,12,WHITE)
        mid(xx,yy-2.8,name,8.8)
    for x,txt,col,bg in [(left,['Grey','Red'],DARK,AQUA),(right,['Large','Small'],RUST,SAND)]:
        for y,t in zip([103,45],txt):
            rect(x-21,y-9,42,18,bg,None,3)
            mid(x,y-2.8,t,8.6,col,True)
    mid((left+right)/2,12,'3 edges, maximum degree 2',8.5,SLATE)
    line(197,6,197,159)
    x,y=axis((230,435),(35,139),[(0,'0'),(.25,'.25'),(.5,'.5'),(.75,'.75'),(1,'1')],
             [(0,'0'),(.1,'.1'),(.2,'.2'),(.3,'.3'),(.4,'.4'),(.5,'.5')],
             1,.5,'Same-object share on switches','Outside the requested class space',8.2)
    rates=from_results('across')['mix']
    for b,col,style in [(.12,SLATE,[3,2]),(.40,DARK,None),(.80,RUST,[5,2])]:
        pts=[(x(t['same']),y(t['r']))for t in rates if t['beta']==b]
        path(pts,col,1.65,style)
        t,v=pts[-1]
        dot(t,v,2.4,col)
        label(t-9,v+4.3,'Switch %.0f%%'%(100*b),8.7,col,True,'r')
    finish()

def early():
    from math import atan
    data=from_results('prewrite')
    start('early',186)
    x,y=axis((23,202),(40,155),[(0,'0'),(.03,'.03'),(.06,'.06'),(.09,'.09'),(.12,'.12')],
        [(i-15,str(i)) for i in (15,17,19,21)],.12,6,'Discrepancy allowed (MSE)','Best worst angle (degrees)',8.0)
    a,b,g=data['angles_deg'];t=data['threshold'];s=data['threshold_limit_x']
    arc=[]
    for i in range(251):
        v=1-(1-s)*i/250
        angle=atan(sqrt(3*v)/(1.5+.5*v))/2
        arc.append((x(2*(1-v)*sin(angle)**2),y(angle*180/pi-15)))
    path(arc,DARK,1.7)
    line(x(t),y(b-15),x(t),y(a-15),GREY,.85,[2,2])
    line(x(t),y(a-15),x(.12),y(a-15),DARK,1.7)
    dot(x(t),y(b-15),3,WHITE,DARK,1.1)
    dot(x(t),y(a-15),3,DARK)
    dot(x(0),y(g-15),2.5,DARK)
    label(30,y(g-15)+2,'20.45',8.5,DARK,True)
    label(x(t)-7,y(b-15)+2,'16.68',8.5,DARK,True,'r')
    label(x(t)-7,y(a-15)-1,'15.48',8.5,DARK,True,'r')
    line(224,10,224,177)
    xx,yy=axis((258,442),(40,155),[(0,'1/3'),(1/6,'1/2'),(1/3,'2/3'),(.5,'5/6'),(2/3,'1')],
        [(i/4,str(i/4).rstrip('0').rstrip('.'))for i in range(5)],2/3,1,'Squared strength of disclosure','Entropy per object (bits)',8)
    def ent(*p):return -sum(v*log2(v) for v in p if v>1.e-14)
    def h(v):return ent(v,1-v)
    costs=[]
    for i in range(301):
        z=1/3+i/450
        w=(1-z)/(1+z)
        write=ent(w,w,1-2*w)/3
        hold=(h(z)/z if z<=.5 else 4*(1-z))/3
        extra=(1+2*h((1-z)/(2*z)) if z<=.5 else ent(1-z,1-z,2*z-1)+2*h(1-z))/3
        costs.append((xx(z-1/3),yy(hold),yy(write),yy(extra)))
    for j,col,style in [(1,DARK,None),(2,RUST,None),(3,BLUE,[3,2])]:
        path([(a[0],a[j])for a in costs],col,1.45,style)
    for x0,x1,col,txt,st in [(16,43,DARK,'Angle or stored information',None),
            (180,204,RUST,'Write randomness',None),(305,329,BLUE,'Storage minimized first',[3,2])]:
        line(x0,5,x1,5,col,1.5,st)
        label(x1+4,2.5,txt,7.7,col,True)
    finish()

if __name__=='__main__':
    for f in (choices,request,jump,access,bit,ring,answers,component,early):
        f()
        print('Vector figure',f.__name__)
