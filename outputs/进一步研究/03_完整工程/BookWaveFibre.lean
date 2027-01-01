import BookRamsey
import BookWaveMoments
import Mathlib.LinearAlgebra.Dual.Lemmas
import BookWaveSpecial

/-! ## PageHarmonic -/

/-!
# Rational energy and the harmonic functions of the defect matrix
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] (D : Data G X)

def Harmonic (f : Space X) := ∀ i, (∑ j,(D.W i j:Closure)*f j)=V D.d*f i

theorem harmonic (f : Space X) (h : f ∈ (operator D.M).eigenspace (S D.d:Closure)) :
    Harmonic D f := by
  have u := mem_operator.mp h
  intro x
  have e : (∑ j, (dot D.M x j:Closure)*f j)=(S D.d:Closure)^2*f x := by
    simp only [dot,Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc]
    rw [sum_comm]
    have q (z : X) : (∑ j,(D.M j z:Closure)*f j)=(S D.d:Closure)*f z := by
      simp_rw [D.symM _ z]
      exact u z
    simp_rw [← mul_sum,q,mul_left_comm _ (S D.d:Closure),← mul_sum,u]
    ring
  have w (y : X) : (dot D.M x y:Closure)*f y+4*((D.W x y:Closure)*f y)=
      if x=y then (H D.d:Closure)*f x else 0 := by
    have k := congrArg (Int.cast (R:=Closure)) (D.gram x y)
    by_cases t : x=y
    · subst y
      rw [ite_eq_left rfl] at k ⊢
      push_cast at k
      rw [← mul_assoc,← add_mul,k]
    rw [ite_eq_right t] at k ⊢
    push_cast at k
    rw [← mul_assoc,← add_mul,k,zero_mul]
  have p := sum_congr (s₁:=univ) rfl (fun y _ => w y)
  rw [sum_add_distrib,← mul_sum,e,sum_ite_eq,ite_eq_left (mem_univ _)] at p
  have a := congrArg (Int.cast (R:=Closure)) (limits D.d D.odd D.low D.high).1
  push_cast at a
  rw [← a] at p
  linear_combination p/4

theorem rational (f : Space X) (h : Harmonic D f) (L : Closure →ₗ[ℚ] ℚ)
    (i : X) : (∑ j, (D.W i j:ℚ)*L (f j))=(V D.d:ℚ)*L (f i) := by
  have e (a : ℤ) (x : Closure) : L ((a:Closure)*x)=(a:ℚ)*L x := by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simpa only [map_sum,e] using congrArg L (h i)

theorem energy (g : X → ℚ) (h : ∀ i, (∑ j, (D.W i j:ℚ)*g j)=(V D.d:ℚ)*g i) :
    ∑ i, ∑ j, (D.W i j:ℚ)*(g i-g j)^2=0 := by
  let p (i j : X) := (D.W i j:ℚ)*(g i*(g i-g j))
  have a (i : X) : ∑ j,p i j=0 := by
    have b : (∑ j,(D.W i j:ℚ))=(V D.d:ℚ) := by
      rw [← Int.cast_sum,show (∑ j,D.W i j)=_ from D.rowW i]
    unfold p
    simp_rw [mul_left_comm _ (g i),← mul_sum,mul_sub,sum_sub_distrib,← sum_mul,b,h,sub_self,mul_zero]
  have e (i j : X) : (D.W i j:ℚ)*(g i-g j)^2=p i j+p j i := by
    unfold p
    rw [D.symW j i]
    ring
  simp_rw [e,sum_add_distrib,a,sum_const_zero,zero_add]
  rw [sum_comm]
  simp [a]

theorem edge_equal {f : Space X} (h : Harmonic D f) (i j : X) (ne : D.W i j ≠ 0) :
    f i=f j := by
  by_contra n
  obtain ⟨L,l⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr n)
  let g (x : X) := L (f x)
  let e (x y : X) := (D.W x y:ℚ)*(g x-g y)^2
  have a (x y : X) : 0 ≤ e x y := mul_nonneg (by exact_mod_cast D.nonneg x y) (sq_nonneg _)
  have upper : e i j ≤ 0 := by
    apply le_trans _ (energy D g (rational D f h L)).le
    exact (single_le_sum (fun k _ => a i k) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg (fun v _ => a k v)) (mem_univ i))
  have z := le_antisymm upper (a _ _)
  have eq := (mul_eq_zero.mp z).resolve_left (Int.cast_ne_zero.mpr ne)
  apply l
  rw [map_sub]
  exact sq_eq_zero_iff.mp eq

end
end Book.PageParity.Wave

/-! ## PageFibre -/

/-!
# The frequency vector yields equal blocks of size two or four
-/
namespace Book.PageParity.Wave
open Finset MulAction
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

def fibre (G : Type) [Group G] [MulAction G X] (f : Space X) (x : X) : Finset X :=
  univ.filter (fun y => ∀ g : G, f (g • x)=f (g • y))

theorem mem_fibre (f : Space X) (x y : X) :
    y ∈ fibre G f x ↔ ∀ g : G, f (g • x)=f (g • y) := by simp [fibre]

theorem self_mem (f : Space X) (x : X) : x ∈ fibre G f x :=
  (mem_fibre _ _ _).mpr (fun _ => rfl)

theorem fibre_same {f : Space X} {x y : X} (h : y ∈ fibre G f x) :
    fibre G f x=fibre G f y := by
  ext z
  rw [mem_fibre,mem_fibre]
  simp_rw [(mem_fibre _ _ _).mp h]

theorem fibre_move (f : Space X) (x y : X) (g : G) :
    g • y ∈ fibre G f (g • x) ↔ y ∈ fibre G f x := by
  rw [mem_fibre,mem_fibre]
  constructor
  · intro h a
    simpa [mul_smul] using h (a*g⁻¹)
  intro h a
  simpa [mul_smul] using h (a*g)

theorem fibre_shift (f : Space X) (x : X) (g : G) :
    fibre G f (g • x)=(fibre G f x).map (MulAction.toPerm g).toEmbedding := by
  ext y
  obtain ⟨z,rfl⟩ := (MulAction.toPerm g).surjective y
  change g • z ∈ _ ↔ _
  rw [fibre_move,mem_map]
  exact ⟨fun hz => ⟨z,hz,rfl⟩,fun ⟨w,hw,e⟩ => (MulAction.injective g e) ▸ hw⟩

variable (D : Data G X)

theorem support {f : Space X} (h : Harmonic D f) (x y : X)
    (ne : D.W x y ≠ 0) : y ∈ fibre G f x := by
  apply (mem_fibre _ _ _).mpr
  intro g
  exact edge_equal D h _ _ (by rw [D.invW]; exact ne)

theorem mass {f : Space X} (h : Harmonic D f) (x : X) :
    ∑ y ∈ fibre G f x, D.W x y=V D.d := by
  rw [← D.rowW x,row]
  apply sum_subset (subset_univ _)
  intro y _ out
  exact by_contradiction (fun ne => out (support D h x y ne))

theorem four_bound {r : Z → G} (F : Frame r X) (f : Space X) (x : X)
    (nz : f x ≠ 0) (e : ∀ (t : Z) y, f (r t • y)=χ t*f y) :
    (fibre G f x).card ≤ 4 := by
  let j (y : X) := (F.e.symm y).1
  have val (i : I) (t : Z) (m : F.e (i,t) ∈ fibre G f x) :
      χ t*f (F.e (i,0))=f x := by
    have a := (mem_fibre _ _ _).mp m 1
    rw [one_smul,one_smul] at a
    rw [← e,F.shift,add_zero,a]
  have inj : Set.InjOn j (↑(fibre G f x)) := by
    intro y hy z hz q
    obtain ⟨⟨i,t⟩,rfl⟩ := F.e.surjective y
    obtain ⟨⟨k,u⟩,rfl⟩ := F.e.surjective z
    have eq : i=k := by simpa only [j,Equiv.symm_apply_apply] using q
    subst k
    have v := val i t hy
    have w := val i u hz
    have a : f (F.e (i,0)) ≠ 0 := fun h => nz (by rw [← v,h,mul_zero])
    rw [show t=u from Wave.inj (mul_right_cancel₀ a (v.trans w.symm))]
  rw [← card_image_iff.mpr inj]
  simpa [I] using card_le_univ ((fibre G f x).image j)

theorem size_cases {f : Space X} (h : Harmonic D f) (x : X)
    (bound : (fibre G f x).card ≤ 4) : (fibre G f x).card=2 ∨ (fibre G f x).card=4 := by
  let A := fibre G f x
  have pos := (limits D.d D.odd D.low D.high).2.1
  have odd := (limits D.d D.odd D.low D.high).2.2.2.1
  have mem : x ∈ A := self_mem f x
  have many : 0 < A.card := card_pos.mpr ⟨x,mem⟩
  have r (z : X) (hz : z ∈ A) : ∑ y ∈ A, D.W z y=V D.d := by
    rw [show A=fibre G f z from fibre_same hz,mass D h]
  change A.card ≤ 4 at bound
  change A.card=2 ∨ A.card=4
  rcases show A.card=1 ∨ A.card=2 ∨ A.card=3 ∨ A.card=4 by omega with a|a|a|a
  · obtain ⟨y,e⟩ := card_eq_one.mp a
    have w := r y (e.symm ▸ mem_singleton_self _)
    rw [e,sum_singleton,D.zeroW] at w
    omega
  · exact Or.inl a
  · obtain ⟨i,j,k,ij,ik,jk,e⟩ := card_eq_three.mp a
    have u := r i (by simp [e])
    have v := r j (by simp [e])
    have w := r k (by simp [e])
    simp [e,ij,ik,jk,D.zeroW,D.symW j i,D.symW k i,D.symW k j] at u v w
    omega
  exact Or.inr a

end
end Book.PageParity.Wave

/-! ## PageMatching -/

/-!
# A commuting matching produces a fixed-point-free centralizing automorphism
-/
namespace Book.PageParity.Wave
open Finset MulAction
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X]

def Rigid (G : Type) [Group G] [MulAction G X] (M : X → X → ℤ) : Prop :=
  ∀ p : Equiv.Perm X, (∀ x y, M (p x) (p y)=M x y) →
    (∀ (g : G) x, p (g • x)=g • p x) → ∀ x, p x=x

variable [Fintype X] (D : Data G X)

abbrev mat (A : X → X → ℤ) : Matrix X X ℤ := Matrix.of A

theorem gram_matrix :
    mat D.M * mat D.M + (4:ℤ) • mat D.W = H D.d • (1 : Matrix X X ℤ) := by
  ext x y
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Matrix.mul_apply]
  change (∑ z, D.M x z*D.M z y)+4*D.W x y=_
  have e (z : X) : D.M x z*D.M z y=D.M x z*D.M y z := by rw [D.symM z y]
  simp_rw [e]
  exact D.gram x y

theorem commutes : Commute (mat D.M) (mat D.W) := by
  have a : Commute (mat D.M) ((4:ℤ) • mat D.W) := by
    rw [show (4:ℤ) • mat D.W=H D.d • (1 : Matrix X X ℤ) - mat D.M * mat D.M from
      eq_sub_of_add_eq' (gram_matrix D)]
    exact ((Commute.one_right _).smul_right _).sub_right
      ((Commute.refl _).mul_right (Commute.refl _))
  have h := a.eq
  rw [mul_smul_comm,smul_mul_assoc] at h
  apply Matrix.ext
  intro x y
  have eq := congrArg (fun T : Matrix X X ℤ => T x y) h
  simp only [Matrix.smul_apply,smul_eq_mul] at eq
  exact mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) eq

variable [IsPretransitive G X]

theorem no_match (rig : Rigid G D.M) (R : Matrix X X ℤ)
    (sym : ∀ x y, R x y=R y x) (act : Symmetry G R)
    (comm : Commute (mat D.M) R) (x y : X) (ne : x ≠ y)
    (nz : R x y ≠ 0) (single : ∀ z, z ≠ y → R x z=0) : False := by
  have row (u : X) : ∃ v, R u v=R x y ∧ ∀ z, z ≠ v → R u z=0 := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G x u
    refine ⟨g • y,act g _ _,?_⟩
    intro z en
    obtain ⟨t,rfl⟩ := (MulAction.toPerm g).surjective z
    exact (act g x t).trans (single t (fun et => en (congrArg (fun w => g • w) et)))
  choose p e h using row
  have choose (u v : X) (nv : R u v ≠ 0) : p u=v := by
    by_contra a
    exact nv (h u v (Ne.symm a))
  have invol (u : X) : p (p u)=u :=
    choose _ _ (by rw [sym,e]; exact nz)
  have turn (g : G) (u : X) : p (g • u)=g • p u :=
    choose _ _ (by rw [act,e]; exact nz)
  have eq (i j : X) : D.M (p i) j=D.M i (p j) := by
    have z := congrArg (fun T : Matrix X X ℤ => T i j) comm.eq
    change (∑ a, D.M i a*R a j)=(∑ a,R i a*D.M a j) at z
    rw [sum_eq_single_of_mem (p j) (mem_univ _) (fun k _ n => by rw [sym k j,h j k n,mul_zero]),
      sum_eq_single_of_mem (p i) (mem_univ _) (fun k _ n => by rw [h i k n,zero_mul]),
      sym (p j),e,e,mul_comm] at z
    exact mul_left_cancel₀ nz z.symm
  let q : Equiv.Perm X := ⟨p,p,invol,invol⟩
  have fix := rig q (fun i j => (eq i (p j)).trans (congrArg (D.M i) (invol j))) turn x
  exact ne (fix.symm.trans (choose _ _ nz))

end
end Book.PageParity.Wave

/-! ## PageFibreMap -/

/-!
# The matrix on four-element blocks is scalar
-/
namespace Book.PageParity.Wave
open Finset MulAction
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section

theorem single_frequency (m : Z → ℤ) (s : ℤ) (k : Z) (sum : ∑ t, m t=s)
    (e : (∑ t, χ t*(m t:Closure))=χ k*s) (u : Z) :
    m u=if k=u then s else 0 := by
  let v : Seq := fun t => (m t:Closure)
  have h (i : Z) : coeff v i=χ (i*k)*s := by
    by_cases n : i=0
    · simp only [coeff,v,n,zero_mul,zero,one_mul,← Int.cast_sum,sum]
    obtain ⟨σ,a⟩ := twist i n
    simpa only [coeff,v,map_sum,map_mul,a,map_intCast] using congrArg σ e
  have w := invert v u
  simp_rw [h,← mul_assoc,← add,← mul_add] at w
  rw [← sum_mul,total] at w
  apply Int.cast_injective (α := Closure)
  apply mul_left_cancel₀ (by norm_num : (71:Closure) ≠ 0)
  rw [show (m u:Closure)=v u from rfl,← w]
  by_cases x : k=u
  · simp [x]
  simp [x,neg_add_eq_zero,Ne.symm x]

variable {G X : Type} [Group G] [MulAction G X] [Fintype X] (D : Data G X)

def Q (G : Type) [Group G] [MulAction G X] (f : Space X) : Matrix X X ℤ :=
  Matrix.of fun i j => if j ∈ fibre G f i then 1 else 0

theorem Q_sym (f : Space X) (x y : X) : Q G f x y=Q G f y x := by
  simp [Q,mem_fibre,eq_comm]

theorem Q_inv (f : Space X) : Symmetry G (Q G f) := by
  intro g i j
  simp [Q,fibre_move]

theorem Q_mul (f : Space X) (A : Matrix X X ℤ) (i j : X) :
    (A*Q G f) i j=∑ x ∈ fibre G f j, A i x := by
  rw [Matrix.mul_apply]
  simp_rw [Q_sym f _ j]
  simp [Q,mul_ite]

theorem fibre_sum {r : Z → G} (f : Space X) (h : f ∈ (operator D.M).eigenspace (S D.d:Closure))
    (x : X) (nz : f x ≠ 0) (e : ∀ (t : Z) y, f (r t • y)=χ t*f y)
    (card : (fibre G f x).card=4) : mat D.M*Q G f=S D.d • Q G f := by
  let A := fibre G f x
  let E (u : Z × A) := r u.1 • u.2.val
  have val (t : Z) (y : A) : f (E (t,y))=χ t*f x := by
    have j := (mem_fibre f x _).mp y.property 1
    rw [one_smul,one_smul] at j
    change f (r t • y.val)=_
    rw [e,j]
  have inj : Function.Injective E := by
    rintro ⟨s,y⟩ ⟨t,z⟩ q
    have v := congrArg f q
    rw [val,val] at v
    have w := Wave.inj (mul_right_cancel₀ nz v)
    subst t
    exact Prod.ext rfl (Subtype.ext (MulAction.injective (r s) q))
  have n : Fintype.card (Z × A)=Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_coe,show A.card=4 from card,D.size,ZMod.card]
  let u := Equiv.ofBijective E ((Fintype.bijective_iff_injective_and_card E).mpr ⟨inj,n⟩)
  have m (i : X) (t : Z) : (mat D.M*Q G f) i (r t • x)=∑ y : A, D.M i (E (t,y)) := by
    rw [Q_mul,fibre_shift,sum_map]
    change (∑ y ∈ A, D.M i (r t • y))=_
    exact (sum_attach A (fun y => D.M i (r t • y))).symm
  have tot (i : X) : (∑ t, ∑ y : A, D.M i (E (t,y)))=S D.d := by
    have p := D.rowM i
    rw [row,← Equiv.sum_comp u (D.M i),Fintype.sum_prod_type] at p
    exact p
  ext i j
  obtain ⟨⟨k,y⟩,rfl⟩ := u.surjective i
  obtain ⟨⟨t,z⟩,rfl⟩ := u.surjective j
  have same (a : Z) (b : A) : fibre G f (u (a,b))=fibre G f (r a • x) :=
    (fibre_same ((fibre_move f x b.val (r a)).mpr b.property)).symm
  have cond : u (t,z) ∈ fibre G f (u (k,y)) ↔ k=t := by
    constructor
    · intro m
      have c := (mem_fibre _ _ _).mp m 1
      rw [one_smul,one_smul] at c
      change f (E (k,y))=f (E (t,z)) at c
      rw [val,val] at c
      exact Wave.inj (mul_right_cancel₀ nz c)
    rintro rfl
    rw [same k y,← same k z]
    exact self_mem f _
  let i := E (k,y)
  have eig : (∑ a, χ a*((∑ b : A, D.M i (E (a,b)) : ℤ):Closure))=χ k*S D.d := by
    apply mul_right_cancel₀ nz
    have v := mem_operator.mp h i
    rw [← Equiv.sum_comp u (fun j => (D.M i j:Closure)*f j),Fintype.sum_prod_type] at v
    change (∑ a,∑ b : A,(D.M i (E (a,b)):Closure)*f (E (a,b)))=(S D.d:Closure)*f (E (k,y)) at v
    simp_rw [val] at v
    rw [mul_comm (χ k),mul_assoc,← v]
    simp only [Int.cast_sum,mul_sum,sum_mul]
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by ring))
  rw [Q_mul,same t z,← Q_mul,m,Matrix.smul_apply,smul_eq_mul]
  have v := single_frequency _ _ k (tot i) eig t
  change (∑ b : A, D.M i (E (t,b)))=S D.d * Q G f (u (k,y)) (u (t,z))
  rw [v]
  simp [Q,cond]

end
end Book.PageParity.Wave
