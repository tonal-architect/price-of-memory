# Draws every figure of paper.tex as a PDF in this folder.  Run: py -3 make_figures.py
import os, math
import matplotlib; matplotlib.use('pdf')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Circle, FancyBboxPatch
plt.rcParams.update({'mathtext.fontset':'cm','font.family':'serif','font.serif':['cmr10','DejaVu Serif'],'font.size':10,'pdf.fonttype':42,'axes.formatter.use_mathtext':True})
here=os.path.dirname(os.path.abspath(__file__)); FC={'C':'#dcebf7','D':'#f6d9c6'}; R=.34
def canvas(w,h):
    f=plt.figure(figsize=(w,h)); a=f.add_axes([0,0,1,1]); a.set_xlim(0,w); a.set_ylim(0,h); a.set_aspect('equal'); a.axis('off'); return f,a
def node(a,p,act,name='',start=False,r=.25,dy=None):
    a.add_patch(Circle(p,r,fc=FC[act],ec='black',lw=1.1,zorder=3)); a.text(*p,f'${act}$',ha='center',va='center',fontsize=12,zorder=4)
    if name: a.text(p[0],p[1]+(dy if dy is not None else -r-.14),name,ha='center',va='center',fontsize=9,zorder=4)
def edge(a,p,q,lab,rad=0.,r=.25,bold=False,light=False,t=.5,off=.12,ls='-'):
    c='#8a8a8a' if light else 'black'; dx,dy=q[0]-p[0],q[1]-p[1]; d=math.hypot(dx,dy)
    a.add_patch(FancyArrowPatch(p,q,connectionstyle=f'arc3,rad={rad}',arrowstyle='-|>',mutation_scale=10,lw=2. if bold else 1.,color=c,ls=ls,shrinkA=r*72+1,shrinkB=r*72+1,zorder=2))
    if lab:
        mx,my=(p[0]+q[0])/2,(p[1]+q[1])/2; nx,ny=dy/d,-dx/d; b=rad*d/2; s=1 if rad>=0 else -1
        a.text(mx+nx*(b+s*off)+dx*(t-.5),my+ny*(b+s*off)+dy*(t-.5),lab,ha='center',va='center',fontsize=9.5,color=c,zorder=5)
def loop(a,p,lab,ang=90,r=.25,bold=False,light=False):
    c='#8a8a8a' if light else 'black'; s=math.radians(ang); w=math.radians(28)
    A=(p[0]+r*math.cos(s+w),p[1]+r*math.sin(s+w)); B=(p[0]+r*math.cos(s-w),p[1]+r*math.sin(s-w))
    a.add_patch(FancyArrowPatch(A,B,connectionstyle='arc3,rad=-1.7',arrowstyle='-|>',mutation_scale=10,lw=2. if bold else 1.,color=c,shrinkA=0,shrinkB=0,zorder=2))
    a.text(p[0]+(r+.33)*math.cos(s),p[1]+(r+.33)*math.sin(s),lab,ha='center',va='center',fontsize=9.5,color=c,zorder=5)
def save(f,n): f.savefig(os.path.join(here,n+'.pdf'),metadata={'CreationDate':None}); plt.close(f)
C,D,CD='$C$','$D$','$C,D$'
def title(a,x,y,t): a.text(x,y,t,ha='center',va='center',fontsize=10)
# 1 turn-taker and password machine
f,a=canvas(6.2,2.1); p,q=(.75,1.05),(2.15,1.05); node(a,p,'C','$c$'); node(a,q,'D','$d$'); edge(a,p,q,CD,-.35); edge(a,q,p,C,-.35); loop(a,q,D,0); title(a,1.5,.2,'(a) the turn-taker $U$')
u,v,w=(3.75,1.05),(4.75,1.05),(5.75,1.05)
node(a,u,'D','$q_1$',dy=-.42); node(a,v,'D','$q_2$',dy=-.37); node(a,w,'C','$q_C$',dy=-.42); edge(a,u,v,D); edge(a,v,w,D); loop(a,u,C,180); loop(a,w,C,90); edge(a,v,u,C,.55); edge(a,w,u,D,-.62,off=.1); title(a,4.75,.07,'(b) the password machine'); save(f,'two-machines')
# 2 block machine
def Z2(a,x0,y0):
    y1,y2,x1,x2=(x0,y0+1.25),(x0+1.7,y0+1.25),(x0+1.7,y0),(x0,y0)
    node(a,y1,'D','$y_1$',dy=.4); node(a,y2,'D','$y_2$',dy=.4); node(a,x1,'C','$x_1$',dy=-.4); node(a,x2,'C','$x_2$',dy=-.4)
    edge(a,y1,y2,C,bold=True,off=-.13); edge(a,y2,x1,C,bold=True,off=-.13); edge(a,x1,x2,D,bold=True,off=-.13); edge(a,x2,y1,CD,bold=True,off=-.24); loop(a,y1,D,180); edge(a,y2,y1,D,rad=.32); edge(a,x1,y1,C,off=-.12,t=.42)
f,a=canvas(3.3,2.35); Z2(a,.95,.55); save(f,'block')
# 3 timeline
f,a=canvas(6.2,2.2); rows=[('opponent','DDCC',None,''),('player, before','CCDD','0055',r'average $\frac{5}{2}$, four states'),('player, after','CCDC','0053',r'average $2$, three states')]
for j,(n,w,pay,txt) in enumerate(rows):
    y=1.95-.72*j; a.text(1.2,y,n,ha='right',va='center',fontsize=10)
    for i in range(8):
        ch=w[i%4]; new=j==2 and i%4==3; x=1.35+.39*i
        a.add_patch(FancyBboxPatch((x,y-.14),.28,.28,boxstyle='round,pad=0.02',fc=FC[ch],ec='#b00000' if new else 'black',lw=1.9 if new else .8)); a.text(x+.14,y,f'${ch}$',ha='center',va='center',fontsize=11)
        if pay: a.text(x+.14,y-.3,f'${pay[i%4]}$',ha='center',va='center',fontsize=9)
    if pay: a.text(1.2,y-.3,'payoff',ha='right',va='center',fontsize=8.5)
    a.text(4.55,y,txt,ha='left',va='center',fontsize=9.5)
save(f,'timeline')
# 4 phases
f,a=canvas(5.2,1.75); P=[(.45,.95),(1.35,.95)]; cx,cy,rr=3.4,.95,.62; K=[(cx+1.0*math.cos(t),cy+rr*math.sin(t)) for t in (math.pi,math.pi/3,-math.pi/3)]
K=[(2.4,.95),(3.6,1.4),(4.6,.95),(3.6,.5)]
for z in P: a.add_patch(Circle(z,.19,fc='white',ec='black',lw=1.1,zorder=3))
for z in K: a.add_patch(Circle(z,.19,fc='#e6e6e6',ec='black',lw=1.1,zorder=3))
for x,y in ((P[0],P[1]),(P[1],K[0]),(K[0],K[1]),(K[1],K[2]),(K[2],K[3]),(K[3],K[0])): edge(a,x,y,'',r=.19)
a.text(.9,.5,'start-up',ha='center',fontsize=10); a.text(3.55,.9,'cycle',ha='center',fontsize=10); a.text(.9,1.38,'used once',ha='center',fontsize=9); save(f,'phases')
# 5 merging
f,a=canvas(6.2,1.75); xs=[.35,1.15,1.95,2.75]; y=.85
a.text(xs[0],y,'$\\cdots$',ha='center',va='center',fontsize=13); node(a,(xs[1],y),'D','$q_j$'); node(a,(xs[2],y),'C','$q_{j+1}$'); a.text(xs[3],y,'$q_{j+2}\\cdots$',ha='center',va='center',fontsize=11)
edge(a,(xs[0],y),(xs[1],y),''); edge(a,(xs[1],y),(xs[2],y),C); edge(a,(xs[2],y),(xs[3],y),D); title(a,1.55,.12,'before')
a.text(3.75,y,r'$\longrightarrow$',ha='center',va='center',fontsize=16); a.text(4.3,y,'$\\cdots$',ha='center',va='center',fontsize=13); node(a,(5.05,y),'C','$q^*$'); a.text(5.85,y,'$q_{j+2}\\cdots$',ha='center',va='center',fontsize=11); edge(a,(4.3,y),(5.05,y),''); edge(a,(5.05,y),(5.85,y),D); loop(a,(5.05,y),C,90,r=.25); title(a,5.05,.12,'after'); save(f,'merge')
# 6 four-state replies
f,a=canvas(6.2,1.95)
for x0,k in ((.75,0),(3.6,1)):
    s=[(x0,1.05),(x0+.95,1.05),(x0+1.9,1.05)]; nm=('$a$','$b$','$d$') if k==0 else ('$b_1$','$b_2$','$d$')
    for z,t,n in zip(s,'CCD',nm): node(a,z,t,n,dy=.4 if n!='$a$' or True else None)
    edge(a,s[0],s[1],D); edge(a,s[1],s[2],D)
    if k==0: loop(a,s[0],C,180); edge(a,s[2],s[0],C,-.35)
    else: loop(a,s[2],C,0); edge(a,s[2],s[0],D,-.35)
title(a,1.7,.12,'(a) plays $C,C,D,C$'); title(a,4.55,.12,'(b) plays $C,C,D,D,D$'); save(f,'replies')
# 7 three-state machines
f,a=canvas(6.2,1.95); s=[(.8,1.05),(1.75,1.05),(2.7,1.05)]
node(a,s[0],'D','$y_1$',dy=.4); node(a,s[1],'D','$y_2$',dy=.4); node(a,s[2],'C','$x$',dy=.4); edge(a,s[0],s[1],C,off=-.12); edge(a,s[1],s[2],C,off=-.12); edge(a,s[1],s[0],D,-.35,off=.1); edge(a,s[2],s[0],CD,-.64,off=.12); loop(a,s[0],D,180); title(a,1.75,.1,'(a) $M$')
s=[(3.9,1.05),(4.85,1.05),(5.65,1.05)]; s=[(3.75,1.05),(4.65,1.05),(5.55,1.05)]
node(a,s[0],'C','$x_1$',dy=.4); node(a,s[1],'C','$x_2$',dy=.4); node(a,s[2],'D','$y$',dy=-.42); edge(a,s[0],s[1],CD,off=-.12); edge(a,s[1],s[2],CD,off=-.12); edge(a,s[2],s[0],C,-.45); loop(a,s[2],D,90); title(a,4.65,.1,"(b) $M'$"); save(f,'three-states')
# 8 win-stay lose-shift
f,a=canvas(3.4,1.35); p,q=(1.,.75),(2.4,.75); node(a,p,'C','$c$',dy=-.42); node(a,q,'D','$d$',dy=-.42); edge(a,p,q,D,-.3); edge(a,q,p,D,-.3); loop(a,p,C,180); loop(a,q,C,0); save(f,'wsls')
# 9 start-up machines: only the moves made in the equilibrium play
f,a=canvas(6.2,2.65)
for x0,outs,lab in ((1.75,'DCDDDC','(a) $M_1$'),(4.85,'CDCCCD','(b) $M_2$')):
    z=[(x0-1.35,1.45)]+[(x0+.15+.78*math.cos(math.pi-2*math.pi*k/5),1.45+.78*math.sin(math.pi-2*math.pi*k/5)) for k in range(5)]
    for k in range(6): node(a,z[k],outs[k],'',r=.21); a.text(z[k][0]+(.33 if k in(3,4) else 0),z[k][1]+(.33 if k in(0,1,2) else -.33 if k==5 else 0),str(k),ha='center',va='center',fontsize=9)
    other=lambda o:'$D$' if o=='C' else '$C$'
    edge(a,z[0],z[1],other(outs[0]),r=.21)
    for k in range(1,6): edge(a,z[k],z[k%5+1],other(outs[k]),r=.21,bold=True,off=-.12 if True else 0)
    title(a,x0,.12,lab)
save(f,'startup')
