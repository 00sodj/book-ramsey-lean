import BookRamsey
import BookWaveHeavy
import BookWaveProjection
import BookTransitive

/-! ## PageCutTen -/

/-!
# A cut of small weight must contain every 71-cycle on one side

In every translated cut the two sides of a split cycle would each
contain at least 36 vertices, which is impossible.
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71

namespace Ten

theorem monochrome {m : Z} (nz : m ≠ 0) (c : Z → Bool)
    (small : ∀ x, (∑ y, if c y=c x then 0 else link m x y) ≤ 2) (p q : Z) :
    c p=c q := by
  let A (x : Z) := univ.filter (fun t => c t=c x)
  have size (x : Z) : 36 ≤ (A x).card := by
    apply half nz (A x) ⟨x,by simp [A]⟩
    intro t ht
    have e : c t=c x := (mem_filter.mp ht).2
    have s (u : Z) :
        (if c u=c x then link m t u else 0)+(if c u=c t then 0 else link m t u)=
          link m t u := by rw [e]; split <;> simp
    have u := sum_congr (s₁:=univ) rfl (fun y _ => s y)
    rw [sum_add_distrib,← sum_filter,show (∑ y,link m t y)=10 from degree nz t] at u
    have b := small t
    unfold A
    omega
  by_contra n
  have dis : Disjoint (A p) (A q) := by
    rw [disjoint_left]
    exact fun _ a b => n (((mem_filter.mp a).2).symm.trans (mem_filter.mp b).2)
  have h := card_le_univ (A p ∪ A q)
  rw [card_union_of_disjoint dis,ZMod.card] at h
  have := size p
  have := size q
  omega

end Ten

variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

include T in
theorem dominates (i : I) (pos : 0 < U F D i i) :
    ∃ m : Z, m ≠ 0 ∧ ∀ x y : Z, Ten.link m x y ≤ D.W (F.e (i,x)) (F.e (i,y)) := by
  obtain ⟨m,p⟩ : ∃ t, 0 < weight F D i i t := by
    by_contra! n
    exact (not_le_of_gt pos) (sum_nonpos (fun t _ => n t))
  have nz : m ≠ 0 := by
    intro e
    rw [e,show weight F D i i 0=0 from D.zeroW _] at p
    omega
  refine ⟨m,nz,fun x y => ?_⟩
  rw [Ten.link,move F D.invW]
  split
  next h =>
    have e := stable_ten F D T i h m
    rw [div_mul_cancel₀ _ nz] at e
    change 1 ≤ weight F D i i (y-x)
    omega
  exact D.nonneg _ _

def thin (c : X → Bool) := ∀ x : X, (∑ y, if c y=c x then 0 else D.W x y) ≤ 2

theorem thin_translate {c : X → Bool} (h : thin D c) (g : G) : thin D (fun x => c (g • x)) := by
  intro x
  have a := h (g • x)
  rw [← Equiv.sum_comp (MulAction.toPerm g)
    (fun y => if c y=c (g • x) then 0 else D.W (g • x) y)] at a
  simpa only [MulAction.toPerm_apply,fun y => D.invW g x y] using a

include T in
theorem same_side (i : I) (pos : 0 < U F D i i) {c : X → Bool} (h : thin D c)
    (p q : Z) : c (F.e (i,p))=c (F.e (i,q)) := by
  obtain ⟨m,nz,dom⟩ := dominates F D T i pos
  refine Ten.monochrome nz (fun x => c (F.e (i,x))) ?_ p q
  intro x
  let b (j : I) (y : Z) := if c (F.e (j,y))=c (F.e (i,x)) then 0 else D.W (F.e (i,x)) (F.e (j,y))
  have posb (j : I) (y : Z) : 0 ≤ b j y := by
    unfold b
    split
    · exact le_rfl
    exact D.nonneg _ _
  have a := h (F.e (i,x))
  rw [← Equiv.sum_comp F.e
    (fun y => if c y=c (F.e (i,x)) then 0 else D.W (F.e (i,x)) y),Fintype.sum_prod_type] at a
  have e : (∑ y, b i y) ≤ ∑ j, ∑ y, b j y :=
    single_le_sum (fun j _ => sum_nonneg (fun y _ => posb j y)) (mem_univ i)
  apply le_trans _ (e.trans a)
  apply sum_le_sum
  intro y _
  unfold b
  split
  · exact le_rfl
  exact dom x y

include T in
theorem no_thin (ctrl : Control r X) (pos : ∀ i, 0 < U F D i i)
    {c : X → Bool} (h : thin D c) {x y : X} (ne : c x ≠ c y) : False := by
  let f (z : X) : Closure := if c z then 1 else 0
  have a := ctrl.constant f (fun g t => ⟨1,fun z => by
    obtain ⟨⟨i,v⟩,rfl⟩ := F.e.surjective z
    have d := same_side F D T i (pos i) (thin_translate D h g) (t+v) v
    rw [F.shift,one_mul]
    unfold f
    rw [d]⟩) x y
  unfold f at a
  cases e : c x <;> cases l : c y <;> simp [e,l] at ne a

end Book.PageParity.Wave

/-! ## PageMinusOne -/

/-!
# The exceptional row type with diagonal -1

The compressed weights pair the four cycles, and the cut
separating the pairs has crossing weight two at each vertex.
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

def layer_colour (b : I → Bool) (x : X) := b (F.e.symm x).1

theorem lift_small {b : I → Bool}
    (small : ∀ i, (∑ j, if b j=b i then 0 else U F D i j) ≤ 2) :
    thin D (layer_colour F b) := by
  intro x
  obtain ⟨⟨i,t⟩,rfl⟩ := F.e.surjective x
  let E := F.e.trans (MulAction.toPerm (r t))
  rw [← Equiv.sum_comp E
    (fun y => if layer_colour F b y=layer_colour F b (F.e (i,t)) then 0 else
      D.W (F.e (i,t)) y),Fintype.sum_prod_type]
  apply le_trans _ (small i)
  apply sum_le_sum
  intro j _
  have a (u : Z) : D.W (F.e (i,t)) (E (j,u))=weight F D i j u := by
    have h := D.invW (r t) (F.e (i,0)) (F.e (j,u))
    rw [F.shift,add_zero] at h
    exact h
  have e (u : Z) : layer_colour F b (E (j,u))=b j := by
    simp [layer_colour,E,F.shift]
  have f : layer_colour F b (F.e (i,t))=b i := by simp [layer_colour]
  by_cases n : b j=b i
  · simp only [a,e,f,n,ite_true,sum_const_zero,le_refl]
  simp only [a,e,f,ite_eq_right n]
  exact le_rfl

include T in
theorem pair_layer (d : D.d= -1) :
    ∃ i j k l, All i j k l ∧ U F D i k=1 ∧ U F D i l=1 ∧
      U F D j k=1 ∧ U F D j l=1 := by
  have off {i j : I} (n : i ≠ j) : U F D i i=20 ∧ (U F D i j=1 ∨ U F D i j=49) := by
    have := shapes F D T n
    omega
  have s {i j k l : I} (h : All i j k l) :
      U F D i j+U F D i k+U F D i l=51 := by
    have a : (∑ t,U F D i t)=71 := (block_row F D.rowW i).trans (by rw [d]; decide)
    rw [h.sum,(off h.ij).1] at a
    omega
  have e : ∃ j : I, 0 ≠ j ∧ U F D 0 j=49 := by
    have h : All 0 1 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
    have a := s h
    rcases (off h.ij).2 with e|e
    · rcases (off h.ik).2 with u|u
      · exact ⟨3,h.il,by omega⟩
      exact ⟨2,h.ik,u⟩
    exact ⟨1,h.ij,e⟩
  obtain ⟨j,n,t⟩ := e
  obtain ⟨k,l,h⟩ := All.extend 0 j n
  have a := s h
  have b := s h.jfirst
  rw [U_rev F D j 0] at b
  have c := off h.ik
  have u := off h.il
  have v := off h.jk
  have w := off h.jl
  exact ⟨0,j,k,l,h,by omega,by omega,by omega,by omega⟩

include T in
theorem no_minus_one (ctrl : Control r X) (d : D.d= -1) : False := by
  obtain ⟨i,j,k,l,h,a,b,c,e⟩ := pair_layer F D T d
  let f (x : I) := decide (x=i ∨ x=j)
  have fi : f i=true := by simp [f]
  have fj : f j=true := by simp [f]
  have fk : f k=false := by simp [f,h.ik.symm,h.jk.symm]
  have fl : f l=false := by simp [f,h.il.symm,h.jl.symm]
  have small : thin D (layer_colour F f) := by
    apply lift_small
    intro x
    have all : ({i,j,k,l} : Finset I)=univ := by
      apply eq_univ_of_card
      simp [I,h.ij,h.ik,h.il,h.jk,h.jl,h.kl]
    have m : x ∈ ({i,j,k,l} : Finset I) := by rw [all]; exact mem_univ _
    simp only [mem_insert,mem_singleton] at m
    rw [h.sum]
    rcases m with z|z|z|z <;> subst x <;>
      simp [fi,fj,fk,fl,a,b,c,e,U_rev F D k i,U_rev F D k j,U_rev F D l i,U_rev F D l j]
  have pos (x : I) : 0 < U F D x x := by
    obtain ⟨y,n⟩ := exists_ne x
    have := shapes F D T n.symm
    omega
  exact no_thin F D T ctrl pos small (x:=base F i) (y:=base F k)
    (by simp [layer_colour,base,fi,fk])

end Book.PageParity.Wave

/-! ## PageAggregate -/

/-!
# A nonconstant matrix on the 71 invariant blocks
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

def aggregate (t : Z) : ℤ := ∑ i : I, ∑ j : I, D.M (base F i) (F.e (j,t))

theorem aggregate_eq (x y : Z) :
    aggregate F D (y-x) = ∑ i : I, ∑ j : I, D.M (F.e (i,x)) (F.e (j,y)) := by
  simp only [aggregate,move F D.invM]

theorem aggregate_even (t : Z) : aggregate F D (-t)=aggregate F D t := by
  unfold aggregate
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [across F D.invM,D.symM]
  simp

include T in
theorem aggregate_ten {a : Z} (ha : a ∈ ten) (u : Z) :
    aggregate F D (a*u)=aggregate F D u := by
  apply ten_orbit _ T.ne T.power _ (aggregate_even F D) ha
  intro t
  simp only [aggregate,dilated F T D.invM]

theorem aggregate_total : (∑ t, aggregate F D t)=4*S D.d := by
  unfold aggregate
  rw [sum_comm]
  have a (i : I) :
      (∑ t : Z, ∑ j : I, D.M (base F i) (F.e (j,t)))=S D.d := by
    rw [sum_comm]
    exact block_row F D.rowM i
  simp [a,I]

include T in
theorem same_sign (d : D.d ≠ -1) {i j : I} (n : i ≠ j) :
    D.M (base F i) (base F j)=if D.d= -9 then 1 else -1 := by
  have s := shapes F D T n
  have u := fixed_residue F T (by decide) D.invM i j
  change (5:ℤ) ∣ B F D i j-D.M (base F i) (base F j) at u
  have b := D.off (base F i) (base F j) (by simp [base,n])
  split <;> omega

include T in
theorem aggregate_zero (d : D.d ≠ -1) :
    aggregate F D 0=4*(D.d+3*(if D.d= -9 then 1 else -1)) := by
  let a : ℤ := if D.d= -9 then 1 else -1
  have v (i : I) : (∑ j : I, D.M (base F i) (F.e (j,0)))=D.d+3*a := by
    have step (j : I) :
        D.M (base F i) (F.e (j,0))=a+(if j=i then D.d-a else 0) := by
      by_cases e : j=i
      · subst j
        rw [ite_eq_left rfl,show D.M (base F i) (F.e (i,0))=D.d from D.diag _]
        ring
      rw [ite_eq_right e,add_zero]
      exact same_sign F D T d (Ne.symm e)
    simp_rw [step]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ]
    simp only [I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  simp [aggregate,v,I,a]

include T in
theorem aggregate_proper (d : D.d ≠ -1) :
    ¬ (∀ t : Z, t ≠ 0 → aggregate F D t=aggregate F D 1) := by
  intro same
  have s (t : Z) :
      aggregate F D t=aggregate F D 1+(if t=0 then aggregate F D 0-aggregate F D 1 else 0) := by
    by_cases e : t=0
    · rw [e,ite_eq_left rfl]; ring
    rw [ite_eq_right e,add_zero,same _ e]
  have e := sum_congr (s₁:=univ) rfl (fun t _ => s t)
  rw [aggregate_total,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left (mem_univ _),aggregate_zero F D T d] at e
  unfold S at e
  rcases (two_cases F D T).resolve_left d with h|h <;> norm_num [h] at e <;> omega

end Book.PageParity.Wave

/-! ## PageStabilizer -/

/-!
# Fourier eigenvalues separating the ten-element frequency orbit
-/
namespace Book.PageParity.Wave.Ten
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
noncomputable section
variable (K : Z → ℤ)

private theorem period : ∀ t : Z, t ≠ 0 → (t^10)^7=1 := by decide +kernel

private theorem seventh : ∀ a b : Z, a^7=1 → b^7=1 → a ≠ 1 →
    ∃ j : Fin 7, a^j.val=b := by decide +kernel

theorem stabilizer (h : ∀ a ∈ ten, ∀ u, K (a*u)=K u)
    (p : ¬ ∀ t, t ≠ 0 → K t=K 1) {s : Z} (n : s ≠ 0)
    (e : ∀ x, K (s*x)=K x) : s ∈ ten := by
  by_contra d
  have fix (i : ℕ) : K (s^i)=K 1 := by
    induction i with
    | zero => rw [pow_zero]
    | succ i ih => rw [pow_succ',e,ih]
  apply p
  intro t nt
  obtain ⟨j,a⟩ := seventh _ _ (period s n) (period t nt) (fun u => d ((mem_ten s).mpr u))
  have m : t/(s^j.val) ∈ ten := by
    rw [mem_ten,div_pow,← pow_mul,Nat.mul_comm,pow_mul,a]
    exact div_self (pow_ne_zero _ nt)
  have q := h _ m (s^j.val)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ n),fix] at q
  exact q

def cast (K : Z → ℤ) (x : Z) : Closure := K x

theorem level {s : Z} (b : coeff (cast K) s=coeff (cast K) 1) (a : Z) :
    coeff (cast K) (a*s)=coeff (cast K) a := by
  by_cases n : a=0
  · rw [n,zero_mul]
  obtain ⟨σ,hσ⟩ := twist a n
  have e : σ ∘ cast K=cast K := by funext t; simp [cast]
  have c := scale (cast K) s σ a hσ
  have d := scale (cast K) 1 σ a hσ
  rw [e,b] at c
  rw [e,mul_one] at d
  exact c.trans d.symm

theorem rescale {s : Z} (n : s ≠ 0) (b : coeff (cast K) s=coeff (cast K) 1) (x : Z) :
    K (s*x)=K x := by
  apply Int.cast_injective (α:=Closure)
  change cast K (s*x)=cast K x
  apply mul_left_cancel₀ (show (71:Closure) ≠ 0 by norm_num)
  rw [← invert,← invert]
  apply Fintype.sum_equiv (Equiv.mulRight₀ s n)
  intro i
  change _=χ (i*s*(-x))*coeff (cast K) (i*s)
  rw [level K b,← mul_neg,mul_assoc]

theorem separate (h : ∀ a ∈ ten, ∀ u, K (a*u)=K u)
    (p : ¬ ∀ t, t ≠ 0 → K t=K 1) {s : Z} (n : s ≠ 0)
    (b : coeff (cast K) s=coeff (cast K) 1) : s ∈ ten :=
  stabilizer K h p n (rescale K n b)

end
end Book.PageParity.Wave.Ten

/-! ## PageReduction -/

/-!
# Reducing a transitive colouring to the two multiplier cases

The ambient group is the full group of colour-preserving permutations.
In particular a symmetry commuting with its simple subgroup is trivial.
-/
namespace Book.PageParity
open Subgroup MulAction
open scoped Classical
variable {X : Type} {c : X → X → Bool}

def VertexTransitive (c : X → X → Bool) : Prop :=
  ∀ x y, ∃ p : Equiv.Perm X, p x=y ∧ ∀ i j, i ≠ j → c (p i) (p j)=c i j

private theorem group_preserves : Preserves (PrimeCycle.autos (matrix c)) c := by
  intro p i j ne
  have a := (show PrimeCycle.preserves (matrix c) p.val from p.property) i j
  rw [off _ _ (p.val.injective.ne ne),off _ _ ne] at a
  change c (p.val i) (p.val j)=_
  cases e : c (p.val i) (p.val j) <;> cases d : c i j <;> simp [e,d,val] at a ⊢

private theorem trans_group (tr : VertexTransitive c) :
    IsPretransitive (PrimeCycle.autos (matrix c)) X := by
  constructor
  intro x y
  obtain ⟨p,e,h⟩ := tr x y
  have m : PrimeCycle.preserves (matrix c) p := by
    intro i j
    by_cases n : i=j
    · subst j
      rw [diag,diag]
    rw [off _ _ (p.injective.ne n),off _ _ n,h _ _ n]
  exact ⟨⟨p,m⟩,e⟩

open Wave
variable [Fintype X]

private theorem subgroup_rigid (L : Subgroup (PrimeCycle.autos (matrix c)))
    (cen : centralizer (L : Set (PrimeCycle.autos (matrix c)))=⊥)
    (D : Data L X) (m : ∀ i j, D.M i j=shifted c i j) : Rigid L D.M := by
  intro p h comm x
  have e : PrimeCycle.preserves (matrix c) p := by
    intro i j
    by_cases n : i=j
    · subst j
      rw [diag,diag]
    have a := h i j
    simpa only [m,shifted,ite_eq_right n,ite_eq_right (p.injective.ne n),add_zero] using a
  let u : PrimeCycle.autos (matrix c) := ⟨p,e⟩
  have a : u ∈ centralizer (L : Set (PrimeCycle.autos (matrix c))) := by
    apply mem_centralizer_iff.mpr
    intro g hg
    apply Subtype.ext
    apply Equiv.ext
    exact fun y => (comm ⟨g,hg⟩ y).symm
  rw [cen,mem_bot] at a
  exact congrArg (fun q : PrimeCycle.autos (matrix c) => q.val x) a

theorem multiplier_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (tr : VertexTransitive c) :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G X) (r : Z → G) (F : Frame r X),
      Control r X ∧ Nonempty (Data G X) ∧
        (Nonempty (Dilates F.e 5 G) ∨ Nonempty (Dilates F.e 7 G)) := by
  let A := PrimeCycle.autos (matrix c)
  let _ : IsPretransitive A X := trans_group tr
  have inv : Preserves A c := group_preserves
  obtain ⟨L,_,t,s,cen,na,_,_⟩ := almost_simple_284 sz hs red blue inv
  let _ : IsPretransitive L X := t
  let _ : IsSimpleGroup L := s
  have keep : Preserves L c := fun g => inv g.val
  obtain ⟨D,m⟩ := data sz hs red blue keep
  obtain ⟨r,F,ctrl,a⟩ := dichotomy sz hs red blue keep na
  exact ⟨L,inferInstance,inferInstance,r,F,ctrl,⟨D⟩,
    a.resolve_left (no_large D F ctrl (subgroup_rigid L cen D m))⟩

end Book.PageParity
