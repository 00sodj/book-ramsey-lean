import BookRamsey
import BookWaveRoots
import BookWave71

/-! ## PageCut -/

/-!
# Removing exactly one constant eigenvector from the quotient
-/
namespace Book.PageParity.Wave
open Module Module.End Finset
open Book.PageParity.Char (Closure)
noncomputable section

def centred : Submodule Closure (Space I) where
  carrier := {f | ∑ i, f i=0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change (∑ i,f i)=0 at hf
    change (∑ i,g i)=0 at hg
    change (∑ i, (f+g) i)=0
    simp [sum_add_distrib,hf,hg]
  smul_mem' := by
    intro a f hf
    change (∑ i,f i)=0 at hf
    change (∑ i, (a • f) i)=0
    simp [← mul_sum,hf]

def mean (f : Space I) := (∑ i, f i)/4
def centre (f : Space I) : centred :=
  ⟨fun i => f i-mean f, by
    change (∑ i,(f i-mean f))=0
    simp [mean,I,sum_sub_distrib]
    ring⟩

def separate : Space I ≃ₗ[Closure] Closure × centred where
  toFun f := (mean f,centre f)
  invFun p i := p.1+p.2.val i
  left_inv f := by
    funext i
    change mean f+(f i-mean f)=f i
    ring
  right_inv p := by
    have n : (∑ i,p.2.val i)=0 := p.2.property
    have e : mean (fun i => p.1+p.2.val i)=p.1 := by
      simp [mean,sum_add_distrib,n,I]
    apply Prod.ext e
    apply Subtype.ext
    funext i
    change p.1+p.2.val i-mean (fun j => p.1+p.2.val j)=p.2.val i
    rw [e,add_sub_cancel_left]
  map_add' f g := by
    have e : mean (f+g)=mean f+mean g := by simp [mean,sum_add_distrib,add_div]
    apply Prod.ext e
    apply Subtype.ext
    funext i
    change f i+g i-mean (f+g)=f i-mean f+(g i-mean g)
    rw [e]
    ring
  map_smul' a f := by
    have e : mean (a • f)=a*mean f := by simp [mean,← mul_sum,mul_div_assoc]
    apply Prod.ext e
    apply Subtype.ext
    funext i
    change a*f i-mean (a • f)=a*(f i-mean f)
    rw [e,mul_sub]

theorem cut (B : Four Closure) (s : Closure) (reg : ∀ i, (∑ j, B i j)=s)
    (sym : ∀ i j, B i j=B j i) :
    ∃ L : Multiset Closure, B.charpoly.roots=s ::ₘ L ∧ ∀ a ∈ L,
      ∃ f : Space I, f ∈ eigenspace B.toLin' a ∧ ¬ ∀ i j, f i=f j := by
  let T : Module.End Closure (Space I) := B.toLin'
  have st : ∀ f ∈ centred, T f ∈ centred := by
    intro f hf
    change (∑ i, f i)=0 at hf
    change (∑ i, (∑ j, B i j*f j))=0
    rw [sum_comm]
    have eq (j : I) : (∑ i,B i j)=s := (sum_congr rfl (fun i _ => sym i j)).trans (reg j)
    simp_rw [← sum_mul,eq]
    rw [← mul_sum,hf,mul_zero]
  let R := T.restrict st
  let U : Module.End Closure Closure := s • (1 : Module.End Closure Closure)
  have eq : separate.conj T=U.prodMap R := by
    apply LinearMap.ext
    intro z
    apply separate.symm.injective
    change separate.symm (separate (T (separate.symm z)))=_
    rw [LinearEquiv.symm_apply_apply]
    funext i
    change (∑ j,B i j*(z.1+z.2.val j))=s*z.1+(∑ j,B i j*z.2.val j)
    simp_rw [mul_add]
    rw [sum_add_distrib,← sum_mul,reg]
  have p : B.charpoly=U.charpoly*R.charpoly := by
    rw [← Matrix.charpoly_toLin',← separate.charpoly_conj T,eq,LinearMap.charpoly_prodMap]
  have pu : U.charpoly=Polynomial.X-Polynomial.C s := by
    rw [show U=(0 : Module.End Closure Closure)-(-s) • 1 by
      apply LinearMap.ext
      intro x
      change s*x=0-(-s*x)
      ring,
      LinearMap.charpoly_sub_smul,LinearMap.charpoly_zero]
    simp [sub_eq_add_neg]
  refine ⟨R.charpoly.roots,?_,?_⟩
  · rw [p,Polynomial.roots_mul (mul_ne_zero U.charpoly_monic.ne_zero R.charpoly_monic.ne_zero),
      pu,Polynomial.roots_X_sub_C]
    rfl
  intro a ha
  have e : HasEigenvalue R a :=
    (hasEigenvalue_iff_isRoot_charpoly _ _).mpr ((Polynomial.mem_roots R.charpoly_monic.ne_zero).mp ha)
  obtain ⟨f,h,n⟩ := e.exists_hasEigenvector
  refine ⟨f.val,mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp h)),?_⟩
  intro k
  have b : (∑ i, f.val i)=0 := f.property
  apply n
  apply Subtype.ext
  funext j
  have z : (4:Closure)*f.val j=0 := by
    simpa [I] using (sum_congr (s₁:=univ) rfl (fun i _ => k i j)).symm.trans b
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

end
end Book.PageParity.Wave

/-! ## PageMoments -/

/-!
# The first two moments of the four roots
-/
namespace Book.PageParity.Wave
open Book.PageParity.Char (Closure)
noncomputable section
variable {A : Four Closure} {a b c d : Closure}

theorem root_card (A : Four Closure) : A.charpoly.roots.card=4 := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]

theorem root_eval (h : A.charpoly.roots={a,b,c,d}) (x : Closure) :
    A.charpoly.eval x=(x-a)*((x-b)*((x-c)*(x-d))) := by
  have e := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    A.charpoly_monic (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm
  rw [h] at e
  rw [← e]
  simp

theorem first_moment (h : A.charpoly.roots={a,b,c,d}) :
    A.trace=a+(b+(c+d)) := by
  rw [Matrix.trace_eq_sum_roots_charpoly,h]
  simp

theorem second_moment (h : A.charpoly.roots={a,b,c,d}) :
    (A^2).trace=a^2+(b^2+(c^2+d^2)) := by
  have e (x : Closure) : (A^2).charpoly.eval (x^2)=
      A.charpoly.eval (-x)*A.charpoly.eval x := by
    have co := Matrix.scalar_commute x (Commute.all x) A
    rw [Matrix.eval_charpoly,Matrix.eval_charpoly,Matrix.eval_charpoly,map_pow,co.sq_sub_sq,
      Matrix.det_mul,map_neg,
      show -(Matrix.scalar I x)-A= -(Matrix.scalar I x+A) by simp [sub_eq_add_neg,add_comm],
      Matrix.det_neg]
    norm_num [I]
  let S : Multiset Closure := {a^2,b^2,c^2,d^2}
  have eq : (A^2).charpoly=(S.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
    apply Polynomial.funext
    intro t
    obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
    rw [e,root_eval h,root_eval h]
    simp [S]
    ring
  apply first_moment
  rw [eq,Polynomial.roots_multiset_prod_X_sub_C]

theorem first_pair (B : Multiset Closure) (k : B.card=4)
    (x : Closure) (m : x ∈ B) : ∃ y z w, B={x,y,z,w} := by
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem m
  rw [Multiset.card_cons] at k
  obtain ⟨y,z,w,rfl⟩ := Multiset.card_eq_three.mp (show L.card=3 by omega)
  exact ⟨y,z,w,rfl⟩

theorem second_pair (B : Multiset Closure) (k : B.card=4)
    (x y : Closure) (m : x ∈ B) (n : y ∈ B) (ne : x ≠ y) :
    ∃ z w, B={x,y,z,w} := by
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp n).resolve_left ne.symm)
  simp only [Multiset.card_cons] at k
  obtain ⟨z,w,rfl⟩ := Multiset.card_eq_two.mp (show T.card=2 by omega)
  exact ⟨z,w,rfl⟩

theorem third_pair (B : Multiset Closure) (k : B.card=4)
    (x y z : Closure) (m : x ∈ B) (n : y ∈ B) (q : z ∈ B)
    (ne : x ≠ y) (nz : z ≠ x) (ny : z ≠ y) :
    ∃ w, B={x,y,z,w} := by
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp n).resolve_left ne.symm)
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp
    ((Multiset.mem_cons.mp q).resolve_left nz)).resolve_left ny)
  simp only [Multiset.card_cons] at k
  obtain ⟨w,rfl⟩ := Multiset.card_eq_one.mp (show U.card=1 by omega)
  exact ⟨w,rfl⟩

end
end Book.PageParity.Wave

/-! ## PageRepeated -/

/-!
# Arithmetic for a repeated root of a four-dimensional quotient

If x is repeated and z is the remaining nonprincipal root, the
integer D is (x-z)². Evaluating the characteristic polynomial
one unit above the row sum gives the signed cube as well.
-/
namespace Book.PageParity.Wave
open Book.PageParity.Char (Closure)

def delta (d k : ℤ) := 1690-8*d-2*d^2-420*k

def residue (d k : ℤ) := -(4*d+11)^3+3*(4*d+11)*delta d k

private def check (d k u : ℤ) : Prop :=
  70*k ≤ 279-3*d^2-8*d → u^2=4*(delta d k)^3 → u%27=residue d k%27 →
    (k=0 ∧ delta d k ≠ 0) ∨ (d= -1 ∧ k=4 ∧ u=128)

private instance checkDec (d k u : ℤ) : Decidable (check d k u) := by unfold check; infer_instance

private def trial (i j : ℕ) : ℤ :=
  match i,j with
  | 0,0 => 120397
  | 0,1 => 74563
  | 0,2 => 36723
  | 0,3 => 9170
  | 0,4 => 0
  | 1,0 => 128000
  | 1,1 => 81068
  | 1,2 => 41903
  | 1,3 => 12538
  | 1,4 => 0
  | 2,0 => 133802
  | 2,1 => 86065
  | 2,2 => 45935
  | 2,3 => 15285
  | 2,4 => 0
  | 3,0 => 137719
  | 3,1 => 89451
  | 3,2 => 48691
  | 3,3 => 17214
  | 3,4 => 0
  | 4,0 => 139691
  | 4,1 => 91160
  | 4,2 => 50088
  | 4,3 => 18207
  | 4,4 => 128
  | 5,0 => 139691
  | 5,1 => 91160
  | 5,2 => 50088
  | 5,3 => 18207
  | 5,4 => 128
  | 6,0 => 137719
  | 6,1 => 89451
  | 6,2 => 48691
  | 6,3 => 17214
  | 6,4 => 0
  | 7,0 => 133802
  | 7,1 => 86065
  | 7,2 => 45935
  | 7,3 => 15285
  | 7,4 => 0
  | 8,0 => 128000
  | 8,1 => 81068
  | 8,2 => 41903
  | 8,3 => 12538
  | 8,4 => 0
  | 9,0 => 120397
  | 9,1 => 74563
  | 9,2 => 36723
  | 9,3 => 9170
  | 9,4 => 0
  | _,_ => 0

set_option maxHeartbeats 700000 in
private theorem possibilities : ∀ (i : Fin 10) (j : Fin 5),
    let d := 2*(i.val:ℤ)-11
    let k := (j.val:ℤ)
    let u := trial i.val j.val
    0 ≤ u ∧ (0 ≤ delta d k → u^2 ≤ 4*(delta d k)^3 ∧ 4*(delta d k)^3 < (u+1)^2) ∧
    check d k u ∧ check d k (-u) := by
  decide +kernel

theorem arithmetic (d k u : ℤ) (lo : -11 ≤ d) (hi : d ≤ 7) (odd : d%2=1)
    (a : 0 ≤ k) (b : k ≤ 4) (bound : 70*k ≤ 279-3*d^2-8*d)
    (eq : u^2=4*(delta d k)^3) (mod : u%27=residue d k%27) :
    (k=0 ∧ delta d k ≠ 0) ∨ (d= -1 ∧ k=4 ∧ u=128) := by
  let i : Fin 10 := ⟨((d+11)/2).toNat,by omega⟩
  let j : Fin 5 := ⟨k.toNat,by omega⟩
  have q := possibilities i j
  have x : 2*(i.val:ℤ)-11=d := by unfold i; simp only; omega
  have y : (j.val:ℤ)=k := by unfold j; simp only; omega
  dsimp only at q
  rw [x,y] at q
  let v := trial i.val j.val
  have pos : 0 ≤ v := q.1
  have h : 0 ≤ delta d k := by
    by_contra! bad
    have z := mul_neg_of_neg_of_pos bad (sq_pos_of_neg bad)
    nlinarith [sq_nonneg u]
  obtain ⟨l,r⟩ := q.2.1 h
  rw [← eq] at l r
  change v^2 ≤ u^2 at l
  change u^2 < (v+1)^2 at r
  have w : u=v ∨ u= -v := by
    have lo : -v ≤ u := by
      by_contra! e
      have f : u ≤ -(v+1) := by omega
      nlinarith
    have hi : u ≤ v := by
      by_contra! e
      have f : v+1 ≤ u := by omega
      nlinarith
    by_contra! bad
    nlinarith [mul_pos (show 0 < v-u by omega) (show 0 < v+u by omega)]
  rcases w with z|z
  · exact (show check d k u by rw [z]; exact q.2.2.1) bound eq mod
  exact (show check d k u by rw [z]; exact q.2.2.2) bound eq mod

theorem repeated (d k m : ℤ) (lo : -11 ≤ d) (hi : d ≤ 7) (odd : d%2=1)
    (a : 0 ≤ k) (b : k ≤ 4) (bound : 70*k ≤ 279-3*d^2-8*d)
    (x z : Closure)
    (sum : 2*x+z=2*d-2) (sq : 2*x^2+z^2=1128-8*d-280*k)
    (det : (m:Closure)=(2*d+3-x)^2*(2*d+3-z)) :
    (k=0 ∧ x ≠ z) ∨ x=2*d+2 := by
  let u := 27*m+residue d k
  have e : (delta d k:Closure)=(x-z)^2 := by
    unfold delta
    push_cast
    linear_combination (2*x+z+(2*d-2))/2 * sum - (3/2)*sq
  have v : (u:Closure)=2*(x-z)^3 := by
    unfold u residue
    push_cast
    rw [e,det]
    have dx : (d:Closure)=x+z/2+1 := by linear_combination -(1/2)*sum
    rw [dx]
    ring
  have m1 : u^2=4*(delta d k)^3 := by
    apply Int.cast_injective (α := Closure)
    push_cast
    rw [e,v]
    ring
  have m2 : u%27=residue d k%27 := by unfold u; omega
  rcases arithmetic d k u lo hi odd a b bound m1 m2 with ⟨l,n⟩|⟨rfl,rfl,q⟩
  · left
    refine ⟨l,fun hz => n ?_⟩
    apply Int.cast_injective (α := Closure)
    rw [e,hz,sub_self,zero_pow (by decide : 2 ≠ 0),Int.cast_zero]
  right
  rw [q] at v
  norm_num [delta] at e v sum ⊢
  linear_combination (1/3)*sum+(x-z)/48*e-(1/96)*v

end Book.PageParity.Wave

/-! ## PageEndpoint -/

/-!
# The integer matrices of a transitive witness
-/
namespace Book.PageParity.Wave
open Finset MulAction

def H (d : ℤ) := 283+d^2
def S (d : ℤ) := 2*d+2
def V (d : ℤ) := (H d-(S d)^2)/4

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

open scoped Classical

structure Data (G X : Type) [Group G] [MulAction G X] [Fintype X] where
  M : X → X → ℤ
  W : X → X → ℤ
  d : ℤ
  odd : d%2=1
  low : -11 ≤ d
  high : d ≤ 7
  diag : ∀ i, M i i=d
  off : ∀ i j, i ≠ j → M i j=1 ∨ M i j= -1
  rowM : ∀ i, row M i=S d
  rowW : ∀ i, row W i=V d
  nonneg : ∀ i j, 0 ≤ W i j
  zeroW : ∀ i, W i i=0
  symM : ∀ i j, M i j=M j i
  symW : ∀ i j, W i j=W j i
  invM : Symmetry G M
  invW : Symmetry G W
  gram : ∀ i j, dot M i j+4*W i j=if i=j then H d else 0
  size : Fintype.card X=284

theorem sum_dot_row {M : X → X → ℤ} (h : ∀ x y, M x y=M y x)
    {s : ℤ} (r : ∀ x, row M x=s) (x : X) : (∑ y, dot M x y)=s^2 := by
  unfold dot
  rw [sum_comm]
  have each (z : X) : (∑ y, M x z*M y z)=M x z*s := by
    rw [← mul_sum]
    exact congrArg (M x z * ·) ((sum_congr rfl (fun y _ => h y z)).trans (r z))
  simp_rw [each]
  rw [← sum_mul,show (∑ y, M x y)=s from r x,pow_two]

theorem dot_div (sz : Fintype.card X=284) {M : X → X → ℤ}
    (odd : ∀ x y, M x y%2=1) (d : ℤ) (r : ∀ x, row M x=S d) (x y : X) :
    4 ∣ dot M x y := by
  have each (z : X) : 4 ∣ M x z*M y z - (M x z+M y z-1) := by
    have q := odd x z
    have u := odd y z
    obtain ⟨a,ha⟩ : 2 ∣ M x z-1 := by omega
    obtain ⟨b,hb⟩ : 2 ∣ M y z-1 := by omega
    refine ⟨a*b,?_⟩
    rw [show M x z=2*a+1 by omega,show M y z=2*b+1 by omega]
    ring
  have t := dvd_sum (s := univ) (fun z _ => each z)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,sz,
    nsmul_eq_mul,show (∑ z,M x z)=S d from r x,show (∑ z,M y z)=S d from r y] at t
  unfold S at t
  unfold dot
  omega

theorem bounds (d : ℤ) (odd : d%2=1) (le : (S d)^2 ≤ H d) :
    -11 ≤ d ∧ d ≤ 7 := by
  unfold S H at le
  have a : -11 ≤ d := by
    by_contra! h
    have b : d ≤ -12 := by omega
    nlinarith
  have b : d ≤ 8 := by
    by_contra! h
    have c : 9 ≤ d := by omega
    nlinarith
  omega

theorem limits (d : ℤ) (odd : d%2=1) (lo : -11 ≤ d) (hi : d ≤ 7) :
    (S d)^2+4*V d=H d ∧ 0 < V d ∧ V d ≤ 71 ∧ V d%2=1 ∧ H d ≤ 404 := by
  have a : ∀ i : Fin 10, let n := 2*(i.val:ℤ)-11
                         (S n)^2+4*V n=H n ∧ 0 < V n ∧ V n ≤ 71 ∧ V n%2=1 ∧ H n ≤ 404 := by
    decide +kernel
  let i : Fin 10 := ⟨((d+11)/2).toNat,by omega⟩
  have x : 2*(i.val:ℤ)-11=d := by unfold i; simp only; omega
  exact x ▸ a i

end Book.PageParity.Wave

/-! ## PageData -/

/-!
# Producing the endpoint matrices from a colouring
-/
namespace Book.PageParity.Wave
open Finset MulAction
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] [IsPretransitive G X]
    {c : X → X → Bool}

theorem data (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) :
    ∃ D : Data G X, ∀ i j, D.M i j=shifted c i j := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let M := shifted c
  let d := cost c a
  let W (i j : X) := if i=j then (0 : ℤ) else -(dot M i j)/4
  have dg (x : X) : M x x=d := by
    simpa [M,shifted,diag,d] using Small.cost_uniform inv x a
  have sign (x y : X) (ne : x ≠ y) : M x y=1 ∨ M x y= -1 := by
    simp only [M,shifted,ite_eq_right ne,add_zero]
    rcases (valid hs).2 x y ne with h|h <;> omega
  have odd : d%2=1 := by
    have e := degree_eq (valid hs) (diag c) a
    rw [sz] at e
    unfold d cost
    omega
  have all (x y : X) : M x y%2=1 := by
    by_cases h : x=y
    · rw [h,dg,odd]
    rcases sign x y h with e|e <;> omega
  have r (x : X) : row M x=S d := by
    rw [show M=shifted c from rfl,shifted_row,Small.cost_uniform inv x a]
    rfl
  have pos (x y : X) : 0 ≤ W x y := by
    unfold W
    split
    · exact le_rfl
    next ne =>
      have h : dot M x y ≤ 0 := shifted_nonpos (n:=72) (by omega) hs red blue _ _ ne
      omega
  have gram (x y : X) : dot M x y+4*W x y=if x=y then H d else 0 := by
    unfold W
    by_cases h : x=y
    · subst y
      simp only [M,shifted_diag hs,sz,ite_true,mul_zero,add_zero,H,d,Small.cost_uniform inv x a]
      norm_num
    have e := dot_div sz all d r x y
    rw [ite_eq_right h,ite_eq_right h]
    omega
  have roweq (x : X) : (S d)^2+4*row W x=H d := by
    have eq := sum_congr (s₁:=univ) rfl (fun y _ => gram x y)
    rw [sum_add_distrib,← mul_sum,sum_dot_row (shifted_sym hs) r,sum_ite_eq,ite_eq_left (mem_univ x)] at eq
    exact eq
  have le : (S d)^2 ≤ H d := by
    have k : 0 ≤ row W a := sum_nonneg (fun x _ => pos a x)
    have := roweq a
    omega
  have w (x : X) : row W x=V d := by
    have := roweq x
    unfold V
    omega
  have invM : Symmetry G M := by
    intro g x y
    by_cases h : x=y
    · rw [h,dg,dg]
    have ne := (MulAction.injective g).ne h
    simp only [M,shifted,ite_eq_right ne,ite_eq_right h,off _ _ ne,off _ _ h,inv _ _ _ h]
  have invW : Symmetry G W := by
    intro g x y
    have q : dot M (g • x) (g • y)=dot M x y := by
      symm
      exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun z => by
        change _=M (g • x) (g • z)*M (g • y) (g • z)
        rw [invM,invM])
    simp only [W,q,(MulAction.injective g).eq_iff]
  have symW (i j : X) : W i j=W j i := by simp [W,dot,mul_comm,eq_comm]
  have range := bounds d odd le
  exact ⟨⟨M,W,d,odd,range.1,range.2,dg,sign,r,w,pos,fun i => by simp [W],
    shifted_sym hs,symW,invM,invW,gram,sz⟩,fun _ _ => rfl⟩

end
end Book.PageParity.Wave
