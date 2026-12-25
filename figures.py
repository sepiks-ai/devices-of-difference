import matplotlib as mpl
mpl.use('pgf')
mpl.rcParams.update({'pgf.texsystem':'pdflatex','pgf.rcfonts':False,'font.family':'serif','axes.unicode_minus':False,'axes.formatter.use_mathtext':True})
import matplotlib.pyplot as plt
from matplotlib.patches import Circle,FancyArrowPatch
import numpy as np
ink='#092645'; sea='#13668B'; red='#B84B16'; pale='#DCEFEA'; sand='#F8E6CB'; grey='#C5D2D4'
mpl.rcParams.update({'pdf.fonttype':42,'font.size':8.6,'text.color':ink,'axes.labelcolor':ink,'xtick.color':ink,'ytick.color':ink,'axes.edgecolor':grey,'axes.spines.top':False,'axes.spines.right':False,'xtick.major.size':0,'ytick.major.size':0})
def save(n):
 plt.savefig(n+'.pdf',bbox_inches='tight',pad_inches=.05);plt.close()
def title(a,s): a.set_title(r'\textbf{'+s[0]+'}'+s[1:],loc='left',fontsize=10,weight='normal',pad=10)
f,axes=plt.subplots(1,3,figsize=(7.1,2.1))
for j,a in enumerate(axes):
 a.set(xlim=(-1.5,1.5),ylim=(-1.5,1.42),aspect='equal');a.axis('off')
 title(a,['A   Two signals','B   Hierarchy','C   Cycle'][j])
 pos=[(-.98,.12),(.98,.12)] if not j else [(0,1),(-1,-.68),(1,-.68)]
 for u,v in [[(0,1)],[(0,1),(0,2),(1,2)],[(0,1),(1,2),(2,0)]][j]:
  a.add_patch(FancyArrowPatch(pos[u],pos[v],shrinkA=17,shrinkB=17,arrowstyle='-|>',mutation_scale=12,lw=1.5,color=ink))
 for i,(x,y) in enumerate(pos):
  c=[ink,sea,red][i]
  a.add_patch(Circle((x,y),.34,color=c))
  t=np.linspace(-.24,.24,150);a.plot(x+t,y+.105*np.sin((2+i)*np.pi*t/.24),color='white',lw=1)
 a.text(0,-1.47,['Fixed roles','One flexible signal','Three flexible signals'][j],ha='center',fontsize=8.2)
save('roles')
pale='#D6E9F2';sand='#FBE4CD'
f,axes=plt.subplots(1,3,figsize=(7.6,2.35))
f.subplots_adjust(wspace=.12)
for j,a in enumerate(axes):
 a.axis('off');a.set(xlim=(-.95,2.52),ylim=(-1.5,2.55),aspect='equal')
 title(a,['A   Independent','B   Two sounds','C   Distinct pitches'][j])
 for i in range(2):
  a.text(.5+i,2.3,['$X$','$Y$'][i],ha='center')
  a.text(-.32,1.5-i,['$X$','$Y$'][i],va='center',ha='center')
  for l in range(2):
   same=i==l
   c=([sand,'#FCF1E6','#F2F4F6'] if same else [pale,sea,ink])[j]
   a.add_patch(plt.Rectangle((l+.02,1-i+.02),.96,.96,color=c,lw=0))
   v=([r'$1/4$',r'$1/8$','$0$'] if same else ['$1/4$','$3/8$','$1/2$'])[j]
   a.text(l+.5,1.5-i,v,ha='center',va='center',color='white' if j and not same else ink,fontsize=11)
  a.text(2.38,1.5-i,'$1/2$',ha='center',va='center')
  a.text(.5+i,-.32,'$1/2$',ha='center',va='center')
 a.barh(-.75,2,height=.12,left=0,color='#F3C69C')
 a.barh(-.75,1+.5*j,height=.12,left=0,color=ink)
 a.text(1,-1.29,str(50+25*j)+r'\% success',ha='center',fontsize=10)
save('pairs')
f,a=plt.subplots(figsize=(5.9,2.55))
t=np.linspace(0,12)
a.fill_between(t,0,t,color=sand);a.fill_between(t,t,12,color=pale)
a.plot(t,t,color=ink,lw=1.2)
a.set(xlim=(-.1,12),ylim=(0,12),xticks=[0,3,6,9,12],yticks=[0,3,6,9,12],xlabel=r'Disparity  $|a-d|$',ylabel=r'Gain coefficient  $C_{12}$')
a.text(1,10,'Stable assignment exists',color=ink,fontsize=10)
a.text(8.7,1,'Invasion only',ha='center',color=red,fontsize=10)
for x,y,label,dx,dy,m in [(9,3,'Section 3',.4,.3,'D'),(6,6,'Hawk--dove',.45,-.17,'o'),(0,2,'Opening game',.45,1.35,'s')]:
 a.scatter(x,y,color=ink if x==0 else red,edgecolor='white',s=39,marker=m,zorder=5,clip_on=False)
 a.text(x+dx,y+dy,label)
save('boundary')
f,axes=plt.subplots(1,2,figsize=(7.2,2.9));f.subplots_adjust(wspace=.32)
k=np.arange(2,10)
for j,a in enumerate(axes):
 title(a,['A   Resident return','B   Stability margin'][j])
 y=[1-1/k,1-9*(k-1)/(7*k)][j]
 a.set(xlim=(1.65,9.35),xticks=k,xlabel='Number of signals  $k$',ylim=[(.43,1),(-.21,.43)][j])
 a.axvspan(1.65,4.5,color='#ECF5F9');a.axvspan(4.5,9.35,color='#FFF5EB')
 a.axvline(4.5,color=ink,lw=.75,ls=(0,(3,3)))
 a.grid(axis='y',color=grey,lw=.36)
 if j:a.axhline(0,color=ink,lw=.85)
 a.plot(k,y,color=ink,lw=.9,zorder=3)
 for m,c,h in [(k<5,sea,'o'),(k>=5,red,'D')]:
  a.scatter(k[m],y[m],s=36,c=c,marker=h,zorder=4,edgecolor='white',lw=.7)
 for i,txt in enumerate([['$3/4$','$4/5$'],['$+1/28$','$-1/35$']][j]):
  a.text(([3.74,5.25] if not j else [3.7,4.83])[i],y[i+2]+([.068,-.084] if not j else [-.098,-.144])[i],txt,ha=['right','left'][i],color=[sea,red][i],fontsize=9)
 a.text(7,[.51,.32][j],['Higher return','Invadable'][j],ha='center',color=red,fontsize=10)
axes[0].text(3,.91,'Stable',ha='center',color=sea,fontsize=10)
save('invasion')
