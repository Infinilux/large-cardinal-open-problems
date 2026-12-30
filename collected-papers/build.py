"""Build the December 2026 volume with PyMuPDF, curl and TeX Gyre Pagella."""
import hashlib, subprocess, tempfile
from pathlib import Path
import pymupdf as pdf

meta=[
 ('2612.08428v1', '26 Dec 2026', 'B63DC70A95AEF44668C785CC9CCC83CE24EA36D51C8FD73C7F1D6853055B9E7E', ['Atomicity of the omega-club filter on countable subsets', 'from a rank Berkeley cardinal']),
 ('2612.10929v1', '29 Dec 2026', 'E934C77A52B8916035149FC20893505BC634C9BAF468CC57060A581FDBC834C3', ['A strict bound on Θ in the new derived model', 'under covering']),
 ('2612.12248v1', '30 Dec 2026', '1EF42E11A4B3B5730F2234B5F8355569BEF9E374FA7D0CF1985A082156DD8912', ['Maximally many ultrafilter lifts through a discrete', 'Magidor product']),
 ('2612.12249v1', '30 Dec 2026', '5C81B159B36A5583EC95D8323AEFBF10F76E15BF12E623FF7FA12F41C656F158', ['Generic Vopěnka and a non-Mahlo class of ordinals']),
 ('2612.12253v1', '30 Dec 2026', '2A82CB8DA30C708EC5B3A09F3BF90300E58B1C415F4FCEF93D6D97F2BA2E0BC2', ['Chain compactness of full second-order logic implies', 'compactness somewhere in ZF'])
]
out=Path(__file__).resolve().parent
doc=pdf.open()
ink=(.075,.15,.22)
teal=(.02,.38,.38)
grey=(.27,.34,.40)
paper=(.983,.977,.95)
def font(style):
 path=subprocess.check_output(['kpsewhich','texgyrepagella-'+style+'.otf'],text=True).strip()
 return pdf.Font(fontfile=path)
reg=font('regular')
it=font('italic')
sans=pdf.Font('hebo')
W,H=595,842
def put(p,x,y,s,size=12,f=reg,c=ink):
 assert all(f.has_glyph(ord(k)) for k in s),s
 assert x+f.text_length(s,fontsize=size)<p.rect.width-16,(x,s)
 p.insert_font(fontname='F'+str([reg,it,sans].index(f)),fontbuffer=f.buffer)
 p.insert_text((x,y),s,fontname='F'+str([reg,it,sans].index(f)),fontsize=size,color=c)
def line(p,x,y,a,b,c=teal,w=.65):p.draw_line((x,y),(a,b),color=c,width=w)
def url(p,rect,u):p.insert_link({'kind':pdf.LINK_URI,'uri':u,'from':pdf.Rect(rect)})
def jump(p,rect,k):p.insert_link({'kind':pdf.LINK_GOTO,'page':k,'from':pdf.Rect(rect),'to':pdf.Point(0,0)})
p=doc.new_page(width=W,height=H)
p.draw_rect(p.rect,fill=paper,color=None)
put(p,62,70,'SUHAN LI',12,sans,teal)
put(p,441,70,'MATH.LO    /    01',10,sans,teal)
line(p,62,90,533,90)
put(p,59,202,'Collected Preprints',48)
put(p,60,261,'in Set Theory',48,it,teal)
put(p,64,320,'Large cardinals, derived models and second-order logic',17)
for i in range(32):
 t=i/31
 line(p,64+296*t,621-196*t,236+296*t,425+196*t,(.03+.34*t,.36+.22*t,.37+.2*t),.78)
line(p,62,723,533,723)
put(p,62,751,'VOLUME I     /     DECEMBER 2026',10,sans,teal)
put(p,62,781,'Five papers     /     26–30 December',13,it)
put(p,420,781,'Suhan Li',20)
p=doc.new_page(width=W,height=H)
put(p,58,60,'COLLECTED PREPRINTS IN SET THEORY',9,sans,teal)
put(p,487,60,'VOL. I',9,sans,teal)
line(p,58,75,536,75)
put(p,56,126,'Contents',32)
put(p,58,152,'Select a title to open a paper. The volume number on each page returns here.',11,it,grey)
toc=[[1,'Contents',2]]
with tempfile.TemporaryDirectory() as temp:
 for i,(key,date,digest,title) in enumerate(meta):
  path=Path(temp)/(key+'.pdf')
  if i>=2:path=out/'author-copies'/(key+'.pdf')
  else:subprocess.run(['curl','-fsSL','--retry','3','-o',str(path),'https://hexagonmath.org/pdf/'+key],check=True)
  if hashlib.sha256(path.read_bytes()).hexdigest().upper()!=digest:raise ValueError('Check source version: '+key)
  orig=pdf.open(stream=path.read_bytes(),filetype="pdf")
  start=len(doc)
  toc.append([1,' '.join(title),start+1])
  toc.extend([k+1,name,start+n] for k,name,n in orig.get_toc())
  doc.insert_pdf(orig,links=False)
  for j,q in enumerate(orig):
   page=doc[start+j]
   for l in q.get_links():
    if l['kind']==pdf.LINK_URI:url(page,l['from'],l['uri'])
    else:
     assert l['page']>=0
     page.insert_link({'kind':pdf.LINK_GOTO,'from':l['from'],'page':start+l['page'],'to':l.get('to',pdf.Point(0,0))})
   w,h=page.rect.width,page.rect.height
   put(page,w-55,h-23,'I   /   %02d'%(start+j+1),8,sans,teal)
   jump(page,(w-62,h-42,w-10,h-8),1)
  p=doc[1]
  y=191+97*i
  state='PUBLISHED' if i<2 else 'SUBMITTED'
  put(p,58,y,'%02d    /    %s    /    %s'%(i+1,date.upper(),state),8.5,sans,teal)
  put(p,306,y,'hexagon:'+key,9,sans,teal if i<2 else grey)
  if i<2:url(p,(303,y-11,430,y+3),'https://hexagonmath.org/'+key)
  put(p,488,y,'%02d – %02d'%(start+1,len(doc)),10,sans,teal)
  for j,s in enumerate(title):put(p,58,y+28+20*j,s,16.6)
  jump(p,(56,y+10,535,y+56),start)
  line(p,58,y+69,536,y+69,c=(.68,.75,.74))
put(p,58,686,'Edition note',15)
for j,s in enumerate(['Papers 1–2 reproduce the published Hexagon versions. Papers 3–5 are author','copies submitted on 30 December 2026. Status is recorded as of that date.','All five use substantial AI assistance. The original pagination and references','are retained. Each paper describes the scope of its formal verification.']):
 put(p,58,706+j*15,s,11,reg,grey)
put(p,58,777,'© 2026 Suhan Li     /     CC BY 4.0',10,sans,teal)
url(p,(56,760,270,783),'https://creativecommons.org/licenses/by/4.0/')
put(p,489,777,'I   /   02',9,sans,teal)
doc.set_toc(toc,collapse=1)
doc.set_metadata({'title':'Collected Preprints in Set Theory — Volume I','author':'Suhan Li','subject':'Large cardinals, derived models and second-order logic'})
doc.subset_fonts()
target=out/'Collected-Preprints.pdf'
doc.save(target,garbage=4,deflate=True)
d=pdf.open(target)
assert len(d)==34 and len(d.get_toc())==35
assert sum(len(p.get_links()) for p in d)==144+3+12+sum(len(q.get_links()) for path in sorted((out/"author-copies").glob("*.pdf")) for q in pdf.open(path))
print(len(d),'pages,',len(d.get_toc()),'bookmarks')
