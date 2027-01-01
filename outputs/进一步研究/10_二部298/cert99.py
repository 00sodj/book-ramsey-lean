"""Independently check the array for 298 and compare with the merged Lean input."""
import pathlib,itertools as it
import numpy as np
from collections import defaultdict,Counter
path=pathlib.Path(__file__).resolve().parent
P=np.arange(99)
packet_data="""
02+--+..-.. 01+.+...... 04..+..+...
05..+.....+ 04+..-..+-- 07......+.+
08+.+...... 07..+..+... 10+--+..-..

03-.++..--. 00.+...+... 06.+.....+.
08.....+..+ 05.+..--+-. 00+.......+
06....+...+ 03.+..+.... 09--.-.++..

06+.++.-+.. 05+..-..... 09....+..-.
09..-.....+ 08.+.++.-+. 01....+..-.
04.+..-.... 03.....+..- 07++.-+..+.

00..+--.--. 02....+-.-+
10....-+.+- 01.+.-.--.-
"""
def minus(u,v):
 return ((u//9-v//9)%11)*9+((u//3-v//3)%3)*3+(u-v)%3
def add(u,v):
 return ((u//9+v//9)%11)*9+((u//3+v//3)%3)*3+(u+v)%3
def unpack():
 out=np.zeros((99,3),int)
 iy=np.arange(9)
 off=0
 for packet in packet_data.strip().split('\n\n'):
  blocks=[row.split() for row in packet.splitlines()]
  r=len(blocks)
  U=np.zeros((r,r),int); A=np.zeros((r,r,9),int)
  for i,row in enumerate(blocks):
   assert len(row)==r
   for j,w in enumerate(row):
    a=int(w[:2]); U[i,j]=a
    assert a in range(11) and len(w)==11
    for y,c in enumerate(w[2:]):
     if c=='.':continue
     s={'+':1,'-':-1}[c]; A[i,j,y]=s
     assert out[9*a+y,2]==0
     out[9*a+y]=[off+i,off+j,s]
  assert np.all((U+U[0,0]-U[0]-U[:,0:1])%11==0)
  M=A[:,:,add(iy,iy[:,None])].transpose(0,2,1,3).reshape(r*9,r*9)
  assert np.array_equal(M@M.T,9*np.eye(r*9))
  assert np.array_equal(M.T@M,9*np.eye(r*9))
  off+=r
 assert off==11 and np.all(abs(out[:,2])==1)
 datafile=path/'arcs99.dat'
 if datafile.is_file():assert np.array_equal(out,np.loadtxt(datafile,int))
 return out
arcs=unpack()
def encode(nums,b):
 return hex(sum(int(x)<<(b*i)for i,x in enumerate(nums)))
def mate(A):
 I,J,S=A.T
 assert set(Counter(I).values())==set(Counter(J).values())=={9}
 C=np.zeros((99,9),int)
 O=np.zeros(99,int)
 tab=defaultdict(lambda:[[],[]])
 for d in range(99):
  O[d]=int((J[:d]==J[d]).sum())
  for e in np.flatnonzero(J==J[d]):
   if d==e:continue
   tab[I[d],I[e],minus(e,d)][int(S[d]*S[e]==-1)].append((d,e))
 for X,Y in tab.values():
  assert len(X)==len(Y)>0
  for (a,b),(c,d) in zip(X,Y):
   C[a,O[b]]=c; C[c,O[d]]=a
 for d,e in it.permutations(range(99),2):
  if J[d]!=J[e]:continue
  t=C[d,O[e]];u=add(minus(t,d),e)
  assert I[t]==I[d] and I[u]==I[e] and J[t]==J[u] and S[t]*S[u]==-S[d]*S[e] and C[t,O[u]]==d
 print('cancellations',len(tab),sum(map(lambda t:len(t[0]),tab.values())))
 return encode(O,4),encode(C.flat,8)
def expanded(A):
 idx=add(P[:,None],P[None,:])
 i,j,s=A[idx].transpose(2,0,1)
 assert set(s.flatten())=={-1,1}
 t=np.arange(11)
 W=np.where(np.isin((t[:,None]-t)%11,[1,3,4,5,9]),1,-1)
 F=np.column_stack([np.ones(11,int),W])
 assert np.all(F@F.T==12*np.eye(11))and not np.any(F.sum(1))
 K=(s[:,:,None,None]*F[i][:,:, :,None]*F[j][:,:,None,:]).transpose(0,2,1,3).reshape(1188,1188)
 for name,V in [('rows',K),('columns',K.T)]:
  assert not V.sum(1).any()
  G=V@V.T
  assert np.array_equal(G,1296*np.eye(1188)-np.kron(np.eye(99),108*np.ones((12,12))))
  np.fill_diagonal(G,0)
  print(name,'strictly off diagonal',dict(Counter(map(int,G[np.triu_indices(1188,1)]))))
  for color in [1,-1]:
   R=(V==color).astype(int);M=R@R.T;np.fill_diagonal(M,0)
   print('max shared neighbours',color,M.max())
   assert M.max()==297
if __name__=='__main__':
 print('input',arcs.shape)
 a,b=mate(arcs)
 c,d=mate(arcs[:,[1,0,2]])
 ss=encode(arcs[:,0],4);tt=encode(arcs[:,1],4);z=encode(arcs[:,2]<0,1)
 expanded(arcs)
 source=r"""import Book.BipPackets

/-!
# An array with eleven labels and weight nine

The 99 positions form C11 × C3 × C3. The two four-bit tables contain the
source and target labels, with one additional bit per position for the sign.
The partner of a pair is encoded by its first position. The second position
is then forced by the displacement. For each first position the table has
nine slots, accessed by the local index of the second edge at the shared end.

Only these small finite identities are checked computationally. The passage
to the two Gram bounds works for arbitrary copies of the array.
-/

namespace Book.BipPackets.Eleven
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

abbrev Pos := Fin 11 × Fin 3 × Fin 3

def idx (x : Pos) : ℕ := 9*x.1.val + 3*x.2.1.val + x.2.2.val
def pos (z : ℕ) : Pos := (Fin.ofNat 11 (z/9), Fin.ofNat 3 (z/3), Fin.ofNat 3 z)
private def nibble (n : ℕ) (x : Pos) : ℕ := (n >>> (4*idx x)) % 16

def src (x : Pos) : Fin 11 := Fin.ofNat 11 (nibble SIG1 x)
def dst (x : Pos) : Fin 11 := Fin.ofNat 11 (nibble SIG2 x)
def sg (x : Pos) : ℤ := if Nat.testBit SGN (idx x) then -1 else 1

private def readMate (r t : ℕ) (x y : Pos) : Pos :=
  pos ((t >>> (8*(9*idx x + nibble r y))) % 256)

def fwd := readMate NUM1 MATE1
def rev := readMate NUM2 MATE2

theorem signs (x : Pos) : Sign (sg x) := by unfold sg Sign; split <;> simp

theorem count_src : Regular src 9 := by unfold Regular; decide +kernel
theorem count_dst : Regular dst 9 := by unfold Regular; decide +kernel
theorem forward : Paired src dst sg fwd := by unfold Paired; decide +kernel
theorem reverse : Paired dst src sg rev := by unfold Paired; decide +kernel

theorem hadamard {X : Type} [Fintype X] {H : X → X → ℤ} (h : Design.Hadamard H)
    (d : ℕ) [NeZero d] (hc : Fintype.card X = 11*d+1)
    {n : ℕ} (hn : 2 ≤ n) (size : 99*d*(11*d+1)+4 = 4*n) :
    Bip.IsRamsey n (4*n-3) := by
  refine lift signs count_src count_dst forward reverse h d ?_ hn ?_
  · rw [Fintype.card_fin,hc,mul_comm d]
  · have e : Fintype.card Pos = 99 := by simp [Pos]
    rw [e,hc,mul_comm d,size]

end Book.BipPackets.Eleven
"""
 for key,value in zip(['SIG1','SIG2','SGN','NUM1','MATE1','NUM2','MATE2'],[ss,tt,z,a,b,c,d]):source=source.replace(key,value)
 module=path.parent/'03_完整工程'/'BookBip298.lean'
 fields=source.split('import Book.BipPackets',1)[1].strip()
 if module.is_file():
  assert fields in module.read_text(encoding='utf-8-sig')
  print('Input and proofs match the merged BookBip298.lean')
