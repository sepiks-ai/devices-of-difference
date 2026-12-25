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
def title(a,s): a.set_title(s,loc="left",fontsize=10,pad=10)
f,(a,b)=plt.subplots(1,2,figsize=(7.6,3.15),gridspec_kw={'width_ratios':[1.25,1]})
f.subplots_adjust(wspace=.34)
title(a,'A   Signals needed to beat the limit')
title(b,'B   A reversal at three rounds')
a.set(xlim=(1.08,1.68),ylim=(1,13.9),xticks=[1.1,1.2,1.3,1.4,1.5,1.6],yticks=range(3,14,2),xlabel=r'Role payoff ratio  $H/L$',ylabel='Smallest odd repertoire')
a.grid(axis='y',lw=.4,color=grey)
for k in range(3,14,2):
 left=np.sqrt(1+2/(k-1))
 right=np.sqrt(1+2/(k-3)) if k>3 else 1.69
 a.fill_between([left,right],1,k,color='#E1EEF5')
 a.plot([left,right],[k,k],color=ink,lw=1.6)
 a.scatter([left,right],[k,k],s=24,facecolors=['white',ink],edgecolors=ink,zorder=4)
a.axvline(np.sqrt(2),color=red,ls=':',lw=1)
a.text(1.43,10.7,r'$\sqrt{2}$',color=red,fontsize=11)
a.text(1.53,4,'Three suffice',ha='center',color=sea)
a.scatter([1.25],[5],marker='D',s=26,color=red,zorder=5)
a.text(1.25,5.73,'$1.25$',ha='center',color=red)
H=1.25; V=H/(1+H); rho=(1+H)/2
b.set(xlim=(.8,5.15),ylim=(.798,1.055),xticks=range(1,6),yticks=[.8,.85,.9,1,1.05],xlabel='Announcement rounds',ylabel='Expected payoff')
b.grid(axis='y',lw=.4,color=grey)
b.axhline(1,color=ink,ls=':',lw=.85)
for k,c,ls in [(3,sea,'--'),(5,ink,'-')]:
 y=rho-(rho-V)/k
 b.axhline(y,color=c,lw=1.2,ls=ls)
 b.text(4.94,y+.011,str(k)+' signals',ha='right',color=c)
w=[V]
for _ in range(5):
 x=w[-1];w.append(x+(H-x)*(1-x)/(H+1-2*x))
b.plot(range(1,6),w[1:],color=red,marker='o',ms=5,lw=1.1,mec='white',mew=.7)
b.text(2.32,.846,'Repeated\nannouncements',color=red)
b.text(1,0.987,'$L$',color=ink)
save('comparison')
