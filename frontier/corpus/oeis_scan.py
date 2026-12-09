"""One pass over the whole OEIS text dump: for every entry, the name, author, and every line that states an
unproved linear recurrence / rational g.f. (words: Empirical, Conjecture, apparently, appears).
Writes oeis_unproved_rec.jsonl (one row per entry with such a line)."""
import os,re,json,sys,collections
SEQ='~/code/conjectures-scratch/oeisdata/seq'
L='~/code/conjectures-scratch/lts/'
listed=set(r[0] for r in json.load(open(L+'tree/extra2.json'))['rows'] if r[0].startswith('oeis-'))
MARK=re.compile(r'empirical|conjectur|apparently|appears|seems',re.I)
REC=re.compile(r'a\(n\)\s*=\s*[^.;]*a\(n\s*-\s*\d+\)')
GF=re.compile(r'G\.f\.:?[^.;]{0,600}/\s*\(')
out=open('oeis_unproved_rec.jsonl','w')
n=0; tot=0; c=collections.Counter()
for d in sorted(os.listdir(SEQ)):
    for fn in sorted(os.listdir(os.path.join(SEQ,d))):
        tot+=1
        A=fn[:7]; name=''; auth=''; hits=[]; block=False; data=[]; off=''
        for line in open(os.path.join(SEQ,d,fn),encoding='utf-8',errors='replace'):
            t=line[1:2]; body=line[11:].rstrip('\n')
            if t in 'STU': data.append(body)
            elif t=='N': name=body
            elif t=='A': auth=body
            elif t=='O': off=body
            elif t in 'FC':
                if re.search(r'\(Start\)',body) and MARK.search(body): block=True
                if (MARK.search(body) or block) and (REC.search(body) or GF.search(body)):
                    hits.append(body[:700])
                if '(End)' in body: block=False
        if hits:
            n+=1
            a=re.sub(r'_','',auth.split(',')[0]).strip()
            c[a]+=1
            out.write(json.dumps(dict(A=A,name=name,author=a,off=off,listed=('oeis-'+A.lower()) in listed,lines=hits,data=''.join(data)))+'\n')
print('entries',tot,'with an unproved recurrence / rational g.f. line',n)
print(c.most_common(25))
