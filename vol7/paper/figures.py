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
    for a,b in zip(xy,xy[1:]):line(*a,*b,col,w,dash)

def flow():
    start('flow',100)
    line(0,98,452,98,HAIR,.7)
    label(0,84,'ONE RUN',8.4,DARK,True)
    label(117,84,'CONTROLLER',8.4,DARK,True)
    label(281,84,'ACTUATOR',8.4,DARK,True)
    label(452,84,'LEARNER',8.4,DARK,True,'r')
    rect(0,34,83,31,LIGHT,None,3)
    label(41.5,51,'Observation',9,INK,True,'m');label(41.5,39,'and history',8.5,SLATE,False,'m')
    path([(83,49),(99,49),(99,65)],DARK,1.2)
    arrow(99,65,114,65)
    path([(99,49),(99,32)],DARK,1.2)
    arrow(99,32,114,32)
    rect(117,54,108,22,AQUA,None,3)
    label(171,62,'Private state',9.4,DARK,True,'m')
    rect(117,21,108,22,SAND,None,3)
    label(171,29,'Public symbol',9.4,RUST,True,'m')
    path([(225,65),(249,65),(249,49)],DARK,1.2)
    path([(225,32),(249,32),(249,49)],DARK,1.2)
    arrow(249,49,278,49)
    rect(281,34,72,31,INK,None,3)
    label(317,51,'Select',9,WHITE,True,'m')
    label(317,39,'and read',8.5,WHITE,False,'m')
    arrow(353,49,380,49)
    rect(383,34,69,31,AQUA,None,3)
    label(417.5,51,'Signal',9,DARK,True,'m')
    label(417.5,39,'and log',8.5,DARK,False,'m')
    path([(171,21),(171,8),(272,8)],RED,1.15,[3,2])
    label(315,5,'permanent log',8.3,RUST,False,'m')
    line(358,8,417,8,RED,1.15,[3,2]);arrow(417,8,417,32,RED,1.1,[3,2])
    c.save()

def ledger():
    start('ledger',143)
    line(218,0,218,139,HAIR,.6)
    label(0,130,'A   Fixed pairs',10.1,INK,True)
    label(234,130,'B   Rotating pairs',10.1,INK,True)
    for col,offset in enumerate((0,234)):
        for t in range(5):
            y=107-18*t
            pivot=t if col else 0
            label(offset,y-2,'I = '+str(t),8.7,SLATE)
            for j in range(3):
                a,b=(pivot,5) if j==0 else tuple(sorted(((pivot-j)%5,(pivot+j)%5)))
                x=offset+47+j*56
                rect(x,y-6,44,14,SAND if pivot==0 else AQUA,None,3)
                for z,l in [(a,x+10),(b,x+34)]:label(l,y-2.2,z,9,RUST if pivot==0 else DARK,True,'m')
                line(x+17,y+1,x+27,y+1,RED if pivot==0 else SEA,1.1)
    label(0,7,'Private score  0.75',9.6,RUST,True);label(203,7,'Error  2',9.6,RUST,True,'r')
    label(234,7,'Private score  0.30',9.6,DARK,True);label(447,7,'Error  0',9.6,DARK,True,'r')
    c.save()

def serial():
    data=from_results('serial')['curve'][:10]
    start('serial',206)
    label(0,194,'Hidden trajectory given the public prefix',10.2,INK,True)
    label(WIDTH,194,'bits',8.8,SLATE,False,'r')
    X=lambda d:27+(d-1)*31
    Y=lambda h:35+35*h
    for v in range(5):
        line(26,Y(v),309,Y(v),HAIR,.55)
        label(17,Y(v)-3,v,8.6,SLATE,False,'r')
    for v in range(1,11):label(X(v),20,v,8.3,SLATE,False,'m')
    for key,col,dash in [('strict_inf',GREY,[3,2]),('trit',BLUE,None),('lower_trit',BLUE,[1,2]),('conditional',DARK,None)]:
        points=[(X(q['d']),Y(q[key])) for q in data]
        path(points,col,1.8 if key=='conditional' else 1.25,dash)
        for x,y in points:
            if key!='trit':dot(x,y,2.5 if key=='conditional' else 2,WHITE if dash else col,col,1)
    label(319,173,'Two states',9.3,DARK,True)
    label(319,160,'1 + (d − 1) / 3',8.8,DARK)
    line(308,Y(data[-1]['trit']),314,106,BLUE,.7)
    label(319,109,'Three states',9.3,BLUE,True)
    label(319,96,'Limit  1.351',8.7,BLUE)
    label(319,84,'Upper and lower bounds',8.3,SLATE)
    line(308,70,314,64,GREY,.7)
    label(319,61,'Exact optima only',9,SLATE,True)
    label(319,48,'Infimum tends to 1',8.3,SLATE)
    label(167,2,'Number of paid cuts, d',9,INK,True,'m')
    c.save()

def triangle():
    start('triangle',178)
    label(0,165,'A   Legal one-shot observations',10,INK,True)
    label(236,165,'B   Best worst-edge error',10,INK,True)
    line(218,0,218,160,HAIR,.7)
    for j in range(3):
        x=81+48*j
        label(x,139,'W'+str(j+1),9,SLATE,True,'m')
        for i in range(3):
            y=115-32*i
            if j==0:label(0,y-3,'Device '+str(i+1),8.8,INK)
            if i==j:
                dot(x,y,9,WHITE,HAIR,1.2)
                line(x-4,y-4,x+4,y+4,RUST,1.3);line(x-4,y+4,x+4,y-4,RUST,1.3)
            else:
                dot(x,y,9,AQUA,DARK,1)
                path([(x-4,y),(x-1,y-3),(x+4,y+3)],DARK,1.3)
    label(0,15,'Select one of two before observing.',8.6,SLATE)
    x0=237;sc=97
    for i,(title,v,color) in enumerate([('One added access',0,DARK),('Hidden choice',1.5,BLUE),('Public choice',2,RUST)]):
        y=125-41*i
        label(x0,y+9,title,9.2,color,True)
        label(451,y+9,str(v),9.6,color,True,'r')
        line(x0,y,x0+2*sc,y,LIGHT,4.8)
        if v:line(x0,y,x0+v*sc,y,color,4.8)
        dot(x0+v*sc,y,3.5,color)
    label(236,15,'All independent population optima.',8.6,SLATE)
    c.save()

def updates():
    data=from_results('updates')['runs']
    start('updates',193)
    label(0,181,'Population updates for error at most 1.60',10.2,INK,True)
    label(WIDTH,181,'B = 1',8.7,SLATE,False,'r')
    X=lambda j:39+(j-1)*50
    Y=lambda t:36+12.8*log2(t/2)
    for v in [2,8,32,128,512,1024]:
        line(37,Y(v),342,Y(v),HAIR,.52)
        label(29,Y(v)-2.7,v,8,SLATE,False,'r')
    for j in range(1,8):label(X(j),21,'1/'+str(2**j),8.6,SLATE,False,'m')
    for mode,col,name in [('erase',DARK,'Erase'),('flip',RUST,'Flip')]:
        h=[(round(-log2(r['h'])),r['cases'][0]['first']) for r in data if r['channel']==mode]
        p=[(X(j),Y(v)) for j,v in h]
        path(p,col,1.6)
        for x,y in p:dot(x,y,2.7,WHITE,col,1.4)
        x,y=p[-1]
        label(x+11,y-3,name+'  '+str(h[-1][1]),9.3,col,True)
    label(189,2,'Hidden information per label (bits)',8.9,INK,True,'m')
    label(451,36,'Both scales log',8.3,SLATE,False,'r')
    c.save()

def walking():
    data=from_results('triad_null')['results']
    start('walking',182)
    label(0,170,'Within-cell correlations for the held one-bit policy',10.2,INK,True)
    dot(8,148,3.7,DARK)
    label(17,145,'Real pairing',8.7,SLATE)
    dot(110,148,2.7,'#A9BDC8')
    label(119,145,'199 matched permutations',8.7,SLATE)
    X=lambda v:128+304*v/.13
    for j in range(7):
        x=X(j*.02);line(x,28,x,130,LIGHT,.7)
        label(x,15,format(j*.02,'.2f'),8.3,SLATE,False,'m')
    for i,(k,txt,l2,col) in enumerate([('pair','Weakest pair','optimized separately',DARK),('upper','All three','joint upper bound',DARK),('difference','Difference','pair minus bound',RUST)]):
        y=116-37*i
        label(0,y+2,txt,9.3,INK,True)
        label(0,y-9,l2,8.2,SLATE)
        line(128,y,432,y,HAIR,.65)
        v=sorted([r[k] for r in data[1:]])
        # Deterministic offsets maintain exact horizontal data positions.
        for j,x in enumerate(v):
            dot(X(x),y+9*sin((j+1)*2.4),1.55,'#A9BDC8')
        z=data[0][k]; x=X(z)
        dot(x,y,4.1,col,WHITE,.9)
        label(x,y+9,format(z,'.4f'),8.1,col,True,'m')
    label(449,1,'Correlation units',8.2,SLATE,False,'r')
    c.save()
def parity():
    vals={u['p']:u['mean_storage'] for u in from_results('entropy_price')['costs']
          if u['d']==64 and u['cap']==64 and u['alpha']=='0' and 'pattern' in u}
    assert set(vals)==set(range(4))
    start('parity',176)
    line(218,3,218,174,HAIR,.6)
    label(0,162,'A   Which bits to keep',10.2,INK,True)
    label(0,145,'Does the mode use any of bits 1 to 4?',8.5,SLATE)
    for i in range(8):
        x=62+19*i
        label(x+8,122,i+1,8.1,SLATE,False,'m')
        for j in range(2):
            y=97-27*j
            keep=i//4==j
            rect(x,y,16,20,DARK if keep else SAND,None,2)
            label(x+8,y+7,'K' if keep else 'D',8.2,WHITE if keep else RUST,True,'m')
    for j,name in enumerate(['Yes','No']):
        label(0,104-27*j,name,9.2,INK,True)
        arrow(27,107-27*j,54,107-27*j,SLATE)
    for j,(txt,col) in enumerate([('K   Keep privately for the command',DARK),
                                  ('D   Deliver to the learner',RUST)]):
        label(0,46-14*j,txt,8.4,col,True)
    label(0,7,'8 low bits, 1 question, 4 private bits',8.4,SLATE)
    label(232,162,'B   How much to keep',10.2,INK,True)
    label(232,145,'64 low bits, with free questions',8.5,SLATE)
    X=lambda j:266+j*39.5
    Y=lambda n:31+15*log2(n)
    for u in (1,2,4,8,16,32,64):
        line(260,Y(u),391,Y(u),HAIR,.5)
        label(252,Y(u)-2.7,u,8,SLATE,False,'r')
    for j in range(4):label(X(j),17,j,8.2,SLATE,False,'m')
    for col,data,kind in ((RUST,[64,32,16,8],'Peak'),(DARK,vals,'Mean')):
        pts=[(X(i),Y(data[i])) for i in range(4)]
        path(pts,col,1.55)
        for i,(x,y) in enumerate(pts):dot(x,y,3.3 if col==RUST else 2.4,WHITE,col,1.35)
        label(397,pts[-1][1]-2.6,kind,8.6,col,True)
    label(328,2,'Question limit',8.4,INK,True,'m')
    label(449,120,'bits',8.3,SLATE,False,'r')
    c.save()

def relay():
    data=from_results('coordinated')
    start('relay',165)
    line(227,3,227,161,HAIR,.6)
    label(0,151,'A   One shared schedule',10.2,INK,True)
    label(241,151,'B   What each learner gets',10.2,INK,True)
    label(0,133,'In this state the edge AB is sampled twice.',8.5,SLATE)
    label(241,133,'Tag probabilities, given the local role',8.5,SLATE)
    # The schedule picks AB. The third device faces forward to A.
    line(29,103,156,103,DARK,2.1)
    line(156,103,93,35,HAIR,1.15)
    line(29,103,93,35,HAIR,1.15)
    arrow(46,109,82,109,DARK,1.5)
    arrow(139,109,103,109,DARK,1.5)
    arrow(77,43,45,77,RUST,1.5)
    for s,x,y,col in [('A',29,103,DARK),('B',156,103,DARK),('C',93,35,RUST)]:
        dot(x,y,11.8,col)
        label(x,y-3.2,s,9.8,WHITE,True,'m')
    dot(92.5,103,4.3,WHITE,DARK,1.5)
    dot(61,69,3.8,WHITE,RUST,1.3)
    label(174,100,'paired',8.2,DARK)
    label(110,32,'alone',8.2,RUST)
    label(0,4,'Each station cycles through all three roles.',8.5,SLATE)
    dot(246,113,3.5,DARK);label(255,110,'Send 1',8.6,DARK,True)
    dot(315,113,3.5,RED);label(324,110,'Send 0',8.6,RUST,True)
    for j,(k,v) in enumerate(zip('ABC',[1,data['u'],0])):
        y=84-24*j
        label(241,y+3,k,9.4,INK,True)
        if v:rect(260,y,121*v,13,DARK)
        if v<1:rect(260+121*v,y,121*(1-v),13,RED)
        label(449,y+3,('100%' if v==1 else '0%' if v==0 else '8.255%')+'  to 1',8.5,INK,False,'r')
    label(241,4,'Two possible actions remain at either tag.',8.5,SLATE)
    c.save()

def resets():
    src=from_results('reset_joint')
    assert src['tariffs']['2/3']['cost']=='28/45'
    start('resets',214)
    line(0,212,452,212,HAIR)
    label(0,195,'A   Two bits, total cost',10,INK,True)
    label(239,195,'B   Many bits, private cost',10,INK,True)
    line(226,0,226,201,HAIR)
    for x0,y0,u in [(25,40,197),(263,40,179)]:
        X=lambda x:x0+x*(u-3)
        Y=lambda y:y0+125*y
        for n in [0,.25,.5,.75,1]:
            line(X(0),Y(n),X(1),Y(n),LIGHT)
            label(X(0)-5,Y(n)-2.4,('%g'%n),7.5,SLATE,False,'r')
        line(X(0),Y(0),X(1),Y(0),HAIR)
        line(X(0),Y(0),X(0),Y(1),HAIR)
        if x0==25:
            for j,t in enumerate([0,.3,.6,.8,1.]):
                label(X(t),26,'%g'%t,8,SLATE,False,'m')
            for x in [.6,.8]:
                line(X(x),Y(0),X(x),Y(.4+x/3),GREY,.8,[2,2])
            for a,b,col in [(0,2/3,BLUE),(1,0,RED),(1/3,.4,DARK)]:
                line(X(0),Y(b),X(1),Y(b+a),col,1.)
            path([(X(0),Y(0)),(X(.6),Y(.6)),(X(.8),Y(2/3)),(X(1),Y(2/3))],INK,2.45)
            for i,(t,col) in enumerate([('Store',BLUE),('Reset',RED),('Mix',DARK)]):
                x=24+i*67
                line(x,181,x+13,181,col,1.8)
                label(x+17,178,t,8.2,col,True)
            for t in [.6,.8]:dot(X(t),Y(.4+t/3),3,WHITE,INK,1.6)
            label(X(.5),5,'Cost of resetting one bit',8.7,SLATE,False,'m')
        else:
            def H(r):
                return 2*(.5-r)**2/(2/3-r*(1-r)) if r<=r0 else (.5-r)/(1-r)
            r0=1-sqrt(2/3)
            for t in [0,.1,.2,.3,.4,.5]:
                label(X(2*t),26,'%.0f%%'%(t*100),8,SLATE,False,'m')
            zz=[(X(2*r),Y(H(r))) for r in [0,r0,.5]]
            path(zz,RED,.9)
            path([(X(i/200),Y(H(i/400))) for i in range(201)],DARK,2.)
            line(X(2*r0),Y(0),*zz[1],GREY,.85,[2,2])
            for pos in zz:dot(*pos,3.4,WHITE,DARK,1.5)
            line(zz[1][0]+3,zz[1][1]+4,zz[1][0]+23,zz[1][1]+33,SLATE,.75)
            label(zz[1][0]+27,zz[1][1]+35,'18.35% reset',8.3,DARK,True)
            label(zz[1][0]+27,zz[1][1]+22,'0.388 bits',8.3,INK)
            label(264,178,'Mean bits per use',8.2,DARK,True)
            label(X(.5),5,'Fraction of coordinates reset',8.7,SLATE,False,'m')
    c.save()

def wires():
    # Each panel draws the four possible low inputs. Consistent labels
    # retain their positions across the additional physical permission.
    d=from_results('local_reset')
    assert d['budgets']['1']['full_gap']=='1/7'
    start('wires',167)
    line(0,165,452,165)
    line(150,0,150,151,LIGHT)
    line(302,0,302,151,LIGHT)
    for k,(name,foot) in enumerate([('Split','All six transitions'),('Carry','11 is conserved'),
                                   ('Carry + one block','11 becomes reachable')]):
        center=[73,226,379][k]
        label(center,149,name,9.5,INK,True,'m')
        label(center,135,['Two wires','Two wires','One extra triple'][k],8.1,SLATE,False,'m')
        xy=[(center-42,109),(center+42,109),(center-42,38),(center+42,38)]
        for i,j in [(0,1),(0,2),(1,2),(1,3),(2,3),(0,3)]:
            if k and j==3:continue
            line(*xy[i],*xy[j],DARK,1.45)
        if k==2:
            line(*xy[0],*xy[3],RED,2.3)
            line(*xy[1],*xy[2],RED,2.3)
        for i,(x,y) in enumerate(xy):
            col=RUST if i==3 and k else DARK
            dot(x,y,11.7,SAND if i==3 and k else WHITE,col,1.45)
            label(x,y-3,format(i,'02b'),8.7,col,True,'m')
        label(center,5,foot,8.2,RUST if k==1 else DARK,True,'m')
    c.save()

def arrival():
    start('arrival',172)
    tab=from_results('pulses')['pair_tables']
    label(0,159,'A   Three moves with feedback',10.0,INK,True)
    label(234,159,'B   Score of the report',10.0,INK,True)
    line(0,151,217,151)
    line(234,151,452,151)
    line(226,4,226,151)
    label(0,136,'Only state A admits both marks.',8.3,SLATE)
    for y,b,st,col,fc in [(109,'+','D or A',DARK,AQUA),(79,'−','B, C or A',RUST,SAND)]:
        rect(0,y-9,23,21,fc,None,2)
        label(11.5,y-3,b,11,col,True,'m')
        label(29,y-2,st,8.2,col,True)
        arrow(80,y,98,y,col)
        label(104,y-2,'J' if b=='+' else 'AB or AC',8.2,INK,True)
        arrow(153,y,168,y,col)
        label(173,y-2,'J or AB' if b=='+' else 'J or BC',8.3,col,True)
    label(113,54,'Move 1',8.0,SLATE,False,'m')
    label(189,54,'Move 2',8.0,SLATE,False,'m')
    line(0,44,217,44)
    label(0,28,'Move 3 uses AC in either case.',8.6,INK,True)
    label(0,9,'The four outcomes are now equally likely.',8.3,SLATE)
    xa=239;xb=444;delta=(xb-xa)/.5
    for t in (0,.125,.25,.375,.5):
        p=xa+delta*t
        line(p,21,p,145,RUST if t==.375 else LIGHT,1 if t==.375 else .6,[2,2] if t==.375 else None)
        label(p,8,('%g'%t).lstrip('0') or '0',7.5,RUST if t==.375 else SLATE,t==.375,'m')
    for y,name,v,col in [(118,'Arrival, public mark',tab['public_only']['log_score'],RUST),
                          (78,'Arrival, optimal three tags',tab['closed_price']['log_score'],DARK),
                          (38,'Departure, public mark',tab['public_only']['first_outgoing'][2],BLUE)]:
        v=abs(v)
        label(xa,y+11,name,8.2,col,True)
        label(452,y+11,'%.4f'%v,8.2,col,True,'r')
        line(xa,y,xb,y,LIGHT,6)
        if v>0:rect(xa,y-3,v*delta,6,col)
        else:dot(xa,y,3,col)
    c.save()

if __name__=='__main__':
    arrival();wires();resets();flow();ledger();serial();triangle();updates();walking();parity();relay()
