import re
from pathlib import Path
import cert302
if not __debug__:
    raise RuntimeError("Run without -O so the assertions are checked.")
src=(Path(__file__).resolve().parents[1]/'03_完整工程'/'BookBip302Data.lean').read_text(encoding='utf-8').split('/-! ## Bip302Mask')[0]
K,D,U,V,R,F=[int(q,16)for q in re.findall(r'0x[0-9a-f]+',src)]
M=cert302.construct()
Mt=cert302.transpose(M)
def get(w,length,k):return w>>(length*k)&((1<<length)-1)
def signed(z,m,b):return z^(((1<<m)-1)*b)
def check(rows,table):
 for i in range(14):
  for x in range(32):
   a=32*i+x
   for j in range(14):
    t=get(table,5,14*a+j);assert (t&15)<10
    assert get(rows[a],32,j)==get(K,32,(t&15)+10*(t>>4))
   for j in range(21):
    assert get(rows[a]>>448,36,j)==signed(get(U,36,i),36,get(D,1,32*j+x))
 for j in range(21):
  for y in range(36):
   b=448+36*j+y
   for i in range(14):
    assert get(rows[b],32,i)==signed(get(D,32,j),32,get(U,1,i*36+y))
   for k in range(21):
    assert get(rows[b]>>448,36,k)==signed(get(V,36,j),36,get(V,1,k*36+y))
check(M,F);check(Mt,R)
print('Exact certificate correspondence for all A-A, A-B, B-A and B-B blocks, both directions.')
