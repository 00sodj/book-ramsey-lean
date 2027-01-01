import BookRamsey
import BookWaveCut

/-! ## PagePermute -/

/-!
# A permutation preserving a circulant matrix

The permutation pulls a nonconstant character back to the
eigenspace of the same Fourier eigenvalue.
-/
namespace Book.PageParity.Wave.Ten
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
noncomputable section
variable (K : Z → ℤ) (π : Equiv.Perm Z)

theorem perm_eigen (inv : ∀ x y, K (π y-π x)=K (y-x)) (x : Z) :
    (∑ y, χ (π y)*cast K (y-x))=χ (π x)*coeff (cast K) 1 := by
  rw [coeff,mul_sum]
  apply Fintype.sum_equiv (π.trans (Equiv.subRight (π x)))
  intro y
  change _=χ (π x)*(χ (1*(π y-π x))*cast K (π y-π x))
  rw [one_mul,← mul_assoc,← add,add_sub_cancel,cast,cast,inv]

theorem shifted_level (even : ∀ x, K (-x)=K x) (i y : Z) :
    (∑ x, χ (i*x)*cast K (y-x))=χ (i*y)*coeff (cast K) i := by
  rw [coeff,mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro x
  change _=χ (i*y)*(χ (i*(x-y))*cast K (x-y))
  rw [← mul_assoc,← add,← mul_add,add_sub_cancel,cast,cast,← even (y-x),neg_sub]

theorem perm_level (even : ∀ x, K (-x)=K x) (inv : ∀ x y, K (π y-π x)=K (y-x))
    {i : Z} (ne : coeff (χ ∘ π) i ≠ 0) : coeff (cast K) i=coeff (cast K) 1 := by
  apply mul_left_cancel₀ ne
  have rearrange (x y : Z) :
      χ (i*x)*(χ (π y)*cast K (y-x))=χ (π y)*(χ (i*x)*cast K (y-x)) :=
    mul_left_comm _ _ _
  have row (x : Z) :
      (∑ y, χ (π y)*(χ (i*x)*cast K (y-x)))=χ (i*x)*χ (π x)*coeff (cast K) 1 := by
    simp_rw [← rearrange]
    rw [← mul_sum,perm_eigen K π inv,mul_assoc]
  have col (y : Z) :
      (∑ x, χ (π y)*(χ (i*x)*cast K (y-x)))=χ (i*y)*χ (π y)*coeff (cast K) i := by
    rw [← mul_sum,shifted_level K even,mul_left_comm,mul_assoc]
  rw [coeff,sum_mul,sum_mul]
  simp only [Function.comp_apply]
  simp_rw [← col]
  rw [sum_comm]
  simp_rw [row]

theorem perm_zero : coeff (χ ∘ π) 0=0 := by
  have v := total 1
  simp only [mul_one,ite_eq_right one_ne_zero] at v
  simpa only [coeff,zero_mul,zero,one_mul,Function.comp_apply]
    using (Equiv.sum_comp π χ).trans v

theorem perm_support (h : ∀ a ∈ ten, ∀ u, K (a*u)=K u)
    (p : ¬ ∀ t, t ≠ 0 → K t=K 1) (even : ∀ x, K (-x)=K x)
    (inv : ∀ x y, K (π y-π x)=K (y-x)) (i : Z)
    (ne : coeff (χ ∘ π) i ≠ 0) : i ∈ ten :=
  separate K h p (fun e => ne (e.symm ▸ perm_zero π)) (perm_level K π even inv ne)

end
end Book.PageParity.Wave.Ten

/-! ## PageColumns -/

/-!
# Permutations on the 71 sets of four points
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

def column (x : X) := (F.e.symm x).2

omit [Fintype X] in
theorem column_eq (i : I) (x : Z) : column F (F.e (i,x))=x := by simp [column]

include D T in
theorem column_inv (d : D.d ≠ -1) (g : G) (i : I) (x : Z) :
    column F (g • F.e (i,x))=column F (g • F.e (0,x)) := by
  have a := together_inv D g ((together_iff F D T d i 0 x x).mpr rfl)
  obtain ⟨⟨j,y⟩,e⟩ := F.e.surjective (g • F.e (i,x))
  obtain ⟨⟨k,z⟩,n⟩ := F.e.surjective (g • F.e (0,x))
  rw [← e,← n] at a ⊢
  rw [column_eq,column_eq]
  exact (together_iff F D T d j k y z).mp a

include T in
theorem column_perm (d : D.d ≠ -1) (g : G) :
    ∃ π : Equiv.Perm Z, (∀ x, column F (g • x)=π (column F x)) ∧
      ∀ x y, aggregate F D (π y-π x)=aggregate F D (y-x) := by
  let f (x : Z) := column F (g • F.e (0,x))
  have a (x : X) : column F (g • x)=f (column F x) := by
    obtain ⟨⟨i,t⟩,rfl⟩ := F.e.surjective x
    rw [column_eq]
    exact column_inv F D T d g i t
  have onto : Function.Surjective f := by
    intro x
    refine ⟨column F (g⁻¹ • F.e (0,x)),?_⟩
    rw [← a,smul_inv_smul,column_eq]
  let π := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,rfl⟩)
  let b (x : Z) (i : I) := (F.e.symm (g • F.e (i,x))).1
  have map (x : Z) (i : I) : g • F.e (i,x)=F.e (b x i,π x) := by
    apply F.e.symm.injective
    rw [F.e.symm_apply_apply]
    exact Prod.ext rfl (column_inv F D T d g i x)
  have bi (x : Z) : Function.Bijective (b x) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro i j e
    have q : g • F.e (i,x)=g • F.e (j,x) := by rw [map,map,e]
    exact congrArg Prod.fst (F.e.injective (MulAction.injective g q))
  let E (x : Z) := Equiv.ofBijective (b x) (bi x)
  refine ⟨π,a,fun x y => ?_⟩
  rw [aggregate_eq,aggregate_eq]
  symm
  apply Fintype.sum_equiv (E x)
  intro i
  apply Fintype.sum_equiv (E y)
  intro j
  have e := D.invM g (F.e (i,x)) (F.e (j,y))
  rw [map,map] at e
  exact e.symm

end Book.PageParity.Wave

/-! ## PageAffine -/

/-!
# Every block permutation acts by a scalar on translates of the character
-/
namespace Book.PageParity.Wave.Ten
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable (K : Z → ℤ) (π : Equiv.Perm Z)

theorem paired_perm (x : Z) : paired (χ ∘ π) x=1 := by
  have h : conj (χ (π x))=χ ((-1)*π x) :=
    (twist (-1) (neg_ne_zero.mpr one_ne_zero)).choose_spec _
  change χ (π x)*conj (χ (π x))=1
  rw [h,neg_one_mul,← add,add_neg_cancel,zero]

theorem single (f : Seq) (lim : ∀ i, coeff f i ≠ 0 → i ∈ ten)
    (fixed : ∀ x, paired f x=1) {p q : Z}
    (hp : coeff f p ≠ 0) (hq : coeff f q ≠ 0) : p=q := by
  let A := univ.filter (fun i => coeff f i ≠ 0)
  have mem (i : Z) : i ∈ A ↔ coeff f i ≠ 0 := by simp [A]
  have sub : A ⊆ ten := fun i hi => lim i ((mem _).mp hi)
  by_contra ne
  obtain ⟨i,hi,j,hj,n,key⟩ := ten_unique A sub ((mem _).mpr hp) ((mem _).mpr hq) ne
  have van : coeff (paired f) (i-j)=0 := by
    rw [show paired f=(fun _ => 1) from funext fixed]
    exact constant_coeff _ _ (sub_ne_zero.mpr n)
  have all := product f (conj ∘ f) (i-j)
  rw [show f*(conj ∘ f)=paired f from rfl,van,mul_zero] at all
  rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ h => ?_)] at all
  · rw [sub_right_comm,sub_self,zero_sub] at all
    have nj : coeff (conj ∘ f) (-j) ≠ 0 := (conj_ne _ _).mpr (by rw [neg_neg]; exact (mem _).mp hj)
    exact mul_ne_zero ((mem _).mp hi) nj all
  by_contra b
  exact h (key k ((mem _).mpr (left_ne_zero_of_mul b)) _
    ((mem _).mpr ((conj_ne _ _).mp (right_ne_zero_of_mul b))) (by ring))

theorem affine (h : ∀ a ∈ ten, ∀ u, K (a*u)=K u)
    (p : ¬ ∀ t, t ≠ 0 → K t=K 1) (even : ∀ x, K (-x)=K x)
    (inv : ∀ x y, K (π y-π x)=K (y-x)) (t : Z) :
    ∃ a : Closure, ∀ u, χ (π (t+u))=a*χ (π u) := by
  let f : Seq := χ ∘ π
  have z : f 0 ≠ 0 := by
    intro e
    have a := paired_perm π 0
    change f 0*_=1 at a
    rw [e,zero_mul] at a
    exact zero_ne_one a
  have pos : (∑ i, χ (i*(-0))*coeff f i) ≠ 0 := by
    rw [invert]
    exact mul_ne_zero (by norm_num) z
  obtain ⟨i,_,b⟩ := exists_ne_zero_of_sum_ne_zero pos
  have ni := right_ne_zero_of_mul b
  have lim := perm_support K π h p even inv
  refine ⟨χ (i*(-t)),fun u => ?_⟩
  change f (t+u)=χ (i*(-t))*f u
  apply mul_left_cancel₀ (show (71:Closure) ≠ 0 by norm_num)
  rw [mul_left_comm,← invert,← invert,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases n : coeff f j=0
  · simp only [n,mul_zero]
  have e := single f lim (paired_perm π) n ni
  rw [e,← mul_assoc,← add,← mul_add,neg_add]

end
end Book.PageParity.Wave.Ten

/-! ## PageNoFive -/

/-!
# The order-five multiplier is impossible
-/
namespace Book.PageParity.Wave
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

include F D T in
theorem no_five (ctrl : Control r X) : False := by
  by_cases d : D.d= -1
  · exact no_minus_one F D T ctrl d
  let f (x : X) : Closure := χ (column F x)
  have a (g : G) (t : Z) : ∃ b : Closure, ∀ x, f (g • r t • x)=b*f (g • x) := by
    obtain ⟨π,step,pres⟩ := column_perm F D T d g
    obtain ⟨b,h⟩ := Ten.affine (aggregate F D) π (fun _ => aggregate_ten F D T)
      (aggregate_proper F D T d) (aggregate_even F D) pres t
    refine ⟨b,fun x => ?_⟩
    obtain ⟨⟨i,u⟩,rfl⟩ := F.e.surjective x
    unfold f
    rw [F.shift,step,step,column_eq,column_eq,h]
  have v := inj (ctrl.constant f a (F.e (0,0)) (F.e (0,1)))
  rw [column_eq,column_eq] at v
  exact zero_ne_one v

end Book.PageParity.Wave

/-! ## PageTransitive -/

/-!
# A 284-vertex avoiding colouring cannot be vertex-transitive

The condition on permutations ignores loops. The second formulation
works for actions that need not be faithful, regular or finite.
-/
namespace Book.PageParity
open MulAction Wave
variable {X : Type} [Fintype X] {c : X → X → Bool}

theorem vertex_transitive_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (tr : VertexTransitive c) : Contains c false 70 ∨ Contains c true 72 := by
  by_contra! bad
  obtain ⟨G,grp,act,r,F,ctrl,⟨D⟩,h⟩ := multiplier_284 sz hs bad.1 bad.2 tr
  rcases h with T|T
  · exact no_five F D T.some ctrl
  exact no_seven F T.some D rfl

theorem transitive_284 {G : Type} [Group G] [MulAction G X] [IsPretransitive G X]
    (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (inv : Preserves G c) : Contains c false 70 ∨ Contains c true 72 := by
  apply vertex_transitive_284 sz hs
  intro x y
  obtain ⟨g,e⟩ := exists_smul_eq G x y
  exact ⟨MulAction.toPerm g,e,inv g⟩

end Book.PageParity
