import BookRamsey
import BookWave71
import Mathlib.Algebra.Field.ZMod
import BookCharDegree
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! ## PageOrbitWave -/

/-!
# Frequency spaces in a permutation module
-/
namespace Book.PageParity.Wave
open Finset Module
open Book.PageParity.Char (Closure)
noncomputable section
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X]

abbrev Space (X : Type) := X → Closure
abbrev translate (g : G) (f : Space X) : Space X := fun x => f (g • x)

def Stable (U : Submodule Closure (Space X)) :=
  ∀ g : G, ∀ f ∈ U, translate g f ∈ U

variable (r : Z → G)

def part (i : Z) (f : Space X) (x : X) := coeff (fun t => f (r t • x)) i

def Eigen (i : Z) (f : Space X) :=
  ∀ (t : Z) (x : X), f (r t • x)=χ (i*(-t))*f x

theorem identity (addR : ∀ u v, r (u+v)=r u*r v) : r 0=1 := by
  have h := addR 0 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one (r 0)).symm)

theorem part_mem (U : Submodule Closure (Space X)) (stable : Stable (G := G) U)
    (i : Z) {f : Space X} (hf : f ∈ U) : part r i f ∈ U := by
  have eq : part r i f=∑ t : Z, χ (i*t) • translate (r t) f := by
    funext x
    simp [part,coeff,Finset.sum_apply,translate]
  rw [eq]
  exact U.sum_mem (fun t _ => U.smul_mem _ (stable _ _ hf))

theorem part_eigen (addR : ∀ u v, r (u+v)=r u*r v) (i : Z) (f : Space X) :
    Eigen r i (part r i f) := by
  intro t x
  unfold part coeff
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro u
  change χ (i*u)*f (r u • r t • x)=χ (i*(-t))*(χ (i*(u+t))*f (r (u+t) • x))
  rw [addR,mul_smul,← mul_assoc,← add,← mul_add,← add_assoc,neg_add_cancel_comm]

theorem mode (addR : ∀ u v, r (u+v)=r u*r v) {f : Space X} {x : X} (h : f x ≠ 0) :
    ∃ i, part r i f x ≠ 0 := by
  by_contra! bad
  have eq := invert (fun t => f (r t • x)) 0
  change (∑ i, χ (i*(-0))*part r i f x)=71*f (r 0 • x) at eq
  simp only [bad,mul_zero,sum_const_zero,identity r addR,one_smul] at eq
  exact mul_ne_zero (by norm_num) h eq.symm

theorem recover (f : Space X) (i : Z) (one : ∀ j, j ≠ i → part r j f=0)
    (x : X) (t : Z) : 71*f (r t • x)=χ (i*(-t))*part r i f x := by
  have eq := invert (fun u => f (r u • x)) t
  change (∑ j, χ (j*(-t))*part r j f x)=71*f (r t • x) at eq
  rw [← eq]
  exact sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by simp [one j ne])

theorem eigen_of_unique (addR : ∀ u v, r (u+v)=r u*r v)
    (f : Space X) (i : Z) (one : ∀ j, j ≠ i → part r j f=0) : Eigen r i f := by
  intro t x
  apply mul_left_cancel₀ (by norm_num : (71:Closure) ≠ 0)
  have b := recover r f i one x 0
  rw [identity r addR,one_smul,neg_zero,mul_zero,zero,one_mul] at b
  rw [recover r f i one,mul_left_comm (71:Closure),b]

theorem eig_part (f : Space X) {i : Z} (e : Eigen r i f) (j : Z) :
    part r j f=if j=i then (71:Closure) • f else 0 := by
  funext x
  have eq (t : Z) : χ (j*t)*f (r t • x)=χ (t*(j-i))*f x := by
    rw [e,← mul_assoc,← add,show j*t+i*(-t)=t*(j-i) by ring]
  unfold part coeff
  simp_rw [eq]
  rw [← sum_mul,total]
  by_cases h : j=i <;> simp [h,sub_eq_zero]

end
end Book.PageParity.Wave

/-! ## PageNoSparse -/

/-!
# Nonconstant small invariant subspaces cannot have sparse frequencies

Products with reversed conjugates of eigenvectors are fixed by the
71-cycle subgroup. On four orbits these products have at most four
values. The Fourier estimates make them constant globally, forcing
each eigenvector to vanish nowhere. Short frequency support then
makes every translate of it an eigenvector as well.
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

structure Control (r : Z → G) (X : Type) [MulAction G X] [Fintype X] : Prop where
  add : ∀ i j, r (i+j)=r i*r j
  four : ∀ f : Space X, (∀ i x, f (r i • x)=f x) → (univ.image f).card ≤ 4
  constant : ∀ f : Space X, (∀ (g : G) (i : Z), ∃ a : Closure, ∀ x,
    f (g • r i • x)=a*f (g • x)) → ∀ x y, f x=f y

variable {r : Z → G} {U : Submodule Closure (Space X)} {T : Finset Z}

def Limited (r : Z → G) (U : Submodule Closure (Space X)) (T : Finset Z) :=
  ∀ f ∈ U, ∀ i, Eigen r i f → f ≠ 0 → i ∈ T

private theorem part_limited (ctrl : Control r X) (st : Stable (G := G) U)
    (lim : Limited r U T) {f : Space X} (hf : f ∈ U) (x : X) (i : Z)
    (h : part r i f x ≠ 0) : i ∈ T :=
  lim _ (part_mem r U st i hf) _ (part_eigen r ctrl.add _ _)
    (fun e => h (congrFun e x))

theorem nowhere (ctrl : Control r X) (st : Stable (G := G) U)
    (lim : Limited r U T) (few : (diff T).card ≤ 23)
    {f : Space X} (hf : f ∈ U) {i : Z} (hi : Eigen r i f) :
    ∀ x y, f x*conj (f x)=f y*conj (f y) := by
  let w (x : X) := f x*conj (f x)
  have hχ (t : Z) : conj (χ t)=χ (-t) := by
    simpa only [neg_one_mul,conj] using
      ((twist (-1) (neg_ne_zero.mpr one_ne_zero)).choose_spec t)
  have fix (t : Z) (x : X) : w (r t • x)=w x := by
    unfold w
    rw [hi,map_mul,hχ,mul_mul_mul_comm,← add,add_neg_cancel,zero,one_mul]
  apply ctrl.constant w
  intro g t
  refine ⟨1,fun x => ?_⟩
  rw [one_mul]
  let h : Seq := fun u => f (g • r u • x)
  have sub : univ.image (paired h) ⊆ univ.image w := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨g • r u • x,mem_univ _,rfl⟩
  have a := paired_sparse T h (part_limited ctrl st lim (st g f hf) x) few
    ((card_le_card sub).trans (ctrl.four w fix)) t
  change w (g • r t • x)=w (g • r 0 • x) at a
  rwa [identity r ctrl.add,one_smul] at a

theorem no_sparse (ctrl : Control r X) (st : Stable (G := G) U)
    (lim : Limited r U T) (few : (diff T).card ≤ 23) (short : Short T)
    (no : ∀ f ∈ U, (∀ x y, f x=f y) → f=0) : U=⊥ := by
  have nz (f : Space X) (hf : f ∈ U) (i : Z) (hi : Eigen r i f)
      (ne : f ≠ 0) (x : X) : f x ≠ 0 := by
    intro e
    apply ne
    funext y
    have eq := nowhere ctrl st lim few hf hi y x
    rw [e,zero_mul] at eq
    exact (mul_eq_zero.mp eq).elim id ((map_eq_zero_iff _ conj.injective).mp)
  apply bot_unique
  intro h hh
  change h=0
  by_contra ne
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨i,hi⟩ := mode r ctrl.add (f := h) (x := x) hx
  let f := part r i h
  have hf : f ∈ U := part_mem r U st i hh
  have e : Eigen r i f := part_eigen r ctrl.add i h
  have nf : f ≠ 0 := fun eq => hi (congrFun eq x)
  apply nf
  apply no f hf
  apply ctrl.constant
  intro g t
  let u := translate g f
  have hu : u ∈ U := st g _ hf
  have ux : u x ≠ 0 := nz f hf i e nf _
  obtain ⟨j,hj⟩ := mode r ctrl.add ux
  have only (k : Z) (ne : k ≠ j) : part r k u=0 := by
    by_contra y
    have q := nz _ (part_mem r U st k hu) _ (part_eigen r ctrl.add k u) y x
    let v : Seq := fun a => u (r a • x)
    have eq (a : Z) : paired v a=paired v 0 :=
      nowhere ctrl st lim few hf e (g • r a • x) (g • r 0 • x)
    exact ne (unique T v (part_limited ctrl st lim hu x) short eq q hj)
  exact ⟨χ (j*(-t)),eigen_of_unique r ctrl.add u j only t⟩

end
end Book.PageParity.Wave

/-! ## PageMinimal -/

/-!
# Small invariant subspaces and the character-degree inequality
-/

namespace Book.PageParity.Wave
open Module
open Book.PageParity.Char (Closure)
noncomputable section
variable {G X : Type} [Group G] [MulAction G X]
variable {U : Submodule Closure (Space X)}

def action (st : Stable (G := G) U) : G →* Module.End Closure U where
  toFun g :=
    { toFun := fun f => ⟨translate g⁻¹ f.val,st _ _ f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f.val ((1:G)⁻¹ • x)=f.val x
    rw [inv_one,one_smul]
  map_mul' g h := by
    ext f x
    change f.val ((g*h)⁻¹ • x)=f.val (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev,mul_smul]

variable [Fintype X]

theorem minimal (st : Stable (G := G) U) (ne : U ≠ ⊥) :
    ∃ V : Submodule Closure (Space X), V ≤ U ∧ V ≠ ⊥ ∧
      ∃ h : Stable (G := G) V, Char.Scalar (action h) := by
  classical
  let A : Set (Submodule Closure (Space X)) :=
    {V | V ≤ U ∧ V ≠ ⊥ ∧ Stable (G := G) V}
  obtain ⟨V,⟨le,nv,h⟩,mn⟩ := wellFounded_lt.has_min A ⟨U,le_rfl,ne,st⟩
  let _ := Submodule.nontrivial_iff_ne_bot.mpr nv
  refine ⟨V,le,nv,h,?_⟩
  intro T comm
  obtain ⟨a,ha⟩ := T.exists_eigenvalue
  let B := T.eigenspace a
  let W := B.map V.subtype
  have sub : W ≤ V := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have stable : Stable (G := G) W := by
    intro g f
    rintro ⟨x,hx,rfl⟩
    refine ⟨action h g⁻¹ x,?_,?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      change (T*action h g⁻¹) x=_
      rw [← comm,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp hx,map_smul]
    change translate (g⁻¹)⁻¹ x.val=translate g x.val
    rw [inv_inv]
  have nw : W ≠ ⊥ := by
    intro z
    obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
    have u : x.val ∈ W := ⟨x,hx.1,rfl⟩
    rw [z] at u
    exact hx.2 (Subtype.ext u)
  have eq : W=V := by
    by_contra different
    exact (mn W ⟨sub.trans le,nw,stable⟩) (lt_of_le_of_ne sub different)
  refine ⟨a,?_⟩
  apply LinearMap.ext
  intro f
  have wf : f.val ∈ W := eq.symm ▸ f.property
  obtain ⟨x,hx,e⟩ := wf
  have v : x=f := Subtype.ext e
  rw [← v]
  exact Module.End.mem_eigenspace_iff.mp hx

end
end Book.PageParity.Wave

/-! ## PageTiny -/

/-!
# The number of frequencies and the action of a multiplier
-/
namespace Book.PageParity.Wave
open Finset Module
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X]

def mult (r : Z → G) (q : Z) :=
  ∃ g : G, ∀ t, g*r t*g⁻¹=r (q*t)

def spectrum (r : Z → G) (U : Submodule Closure (Space X)) :=
  univ.filter (fun i => ∃ f ∈ U, Eigen r i f ∧ f ≠ 0)

variable {r : Z → G} {U : Submodule Closure (Space X)}

theorem limited : Limited r U (spectrum r U) :=
  fun f hf _ e h => mem_filter.mpr ⟨mem_univ _,f,hf,e,h⟩

theorem multiplier (st : Stable (G := G) U) {q : Z} (mq : mult r q) :
    ∀ i ∈ spectrum r U, q*i ∈ spectrum r U := by
  obtain ⟨g,h⟩ := mq
  intro i hi
  obtain ⟨_,f,hf,e,ne⟩ := mem_filter.mp hi
  refine limited _ (st g _ hf) _ ?_ ?_
  · intro t x
    have eq : g*r t=r (q*t)*g := mul_inv_eq_iff_eq_mul.mp (h t)
    unfold translate
    rw [← mul_smul,eq,mul_smul,e,show i* -(q*t)=q*i*(-t) by ring]
  intro z
  apply ne
  funext x
  have k := congrFun z (g⁻¹ • x)
  change f (g • g⁻¹ • x)=0 at k
  rwa [smul_inv_smul] at k

theorem spectrum_size [Fintype X] (r : Z → G) (st : Stable (G := G) U) :
    (spectrum r U).card ≤ finrank Closure U := by
  let T := spectrum r U
  choose f hf e ne using fun i : T => (mem_filter.mp i.property).2
  let v (i : T) : U := ⟨f i,hf i⟩
  let w (i : T) := χ (-i.val)
  have iw : Function.Injective w := inj.comp (neg_injective.comp Subtype.val_injective)
  have eig (i : T) : (action st (r 1)⁻¹).HasEigenvector (w i) (v i) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h => ne i (congrArg Subtype.val h)⟩
    apply Subtype.ext
    funext x
    change f i ((r 1)⁻¹⁻¹ • x)=w i*f i x
    rw [inv_inv,e i,mul_neg,mul_one]
  have h := (action st (r 1)⁻¹).eigenvectors_linearIndependent' w iw v eig
  simpa only [T,Fintype.card_coe] using h.fintype_card_le_finrank

theorem fifth {T : Finset Z} (size : T.card ≤ 5)
    {q : Z} (nq : q ≠ 1) (q5 : q^5=1) (mult : ∀ t ∈ T, q*t ∈ T) : Short T := by
  by_cases small : T.card ≤ 4
  · exact short_four T small
  obtain ⟨b,hb,nb⟩ : ∃ b ∈ T, b ≠ 0 := by
    by_contra! none
    have s : T ⊆ {0} := fun t ht => mem_singleton.mpr (none t ht)
    have k := card_le_card s
    rw [card_singleton] at k
    omega
  have prime : Nat.Prime 5 := by decide
  have o := (prime.eq_one_or_self_of_dvd (orderOf q) (orderOf_dvd_iff_pow_eq_one.mpr q5)).resolve_left
    (fun e => nq (orderOf_eq_one_iff.mp e))
  let f (k : ℕ) := q^k*b
  have fi : Set.InjOn f (↑(range 5)) := by
    intro i hi j hj eq
    have hq : IsOfFinOrder q := isOfFinOrder_iff_pow_eq_one.mpr ⟨5,by decide,q5⟩
    have w : q^i=q^j := mul_right_cancel₀ nb eq
    have u := hq.pow_eq_pow_iff_modEq.mp w
    rw [o] at u
    change i%5=j%5 at u
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at u
  have mem (k : ℕ) : f k ∈ T := by
    induction k with
    | zero => simpa [f] using hb
    | succ k ih =>
      unfold f at *
      rw [pow_succ',mul_assoc]
      exact mult _ ih
  have eq : (range 5).image f=T := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨k,_,rfl⟩ := mem_image.mp ht
      exact mem k
    rw [card_image_iff.mpr fi,card_range]
    exact size
  apply short_fifth T b⁻¹ (inv_ne_zero nb)
  intro t ht
  rw [← eq] at ht
  obtain ⟨k,_,rfl⟩ := mem_image.mp ht
  unfold f
  rw [mul_comm (q^k),inv_mul_cancel_left₀ nb,← pow_mul,mul_comm k,pow_mul,q5,one_pow]

end
end Book.PageParity.Wave

/-! ## PageLower -/

/-!
# Minimum nontrivial dimension at degree 284
-/
namespace Book.PageParity.Wave
open Subgroup Module
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Finite G] [Fintype X]

structure SmallNormalizer (P : Sylow 71 G) (r : Z → G) : Prop where
  upper : Nat.card (normalizer (P : Set G)) ≤ 426
  extra : 330 ≤ Nat.card (normalizer (P : Set G)) →
    mult r (-1) ∨
    Nat.card (normalizer (P : Set G)) ≤ 355 ∧ ∃ q, q ≠ 1 ∧ q^5=1 ∧ mult r q

theorem dimension (P : Sylow 71 G) (r : Z → G)
    (size : ∀ T : Sylow 71 G, Nat.card T=71) (small : SmallNormalizer P r)
    (ctrl : Control r X) (U : Submodule Closure (Space X)) (st : Stable (G := G) U)
    (ne : U ≠ ⊥) (no : ∀ f ∈ U, (∀ x y, f x=f y) → f=0) :
    65 ≤ finrank Closure U := by
  obtain ⟨V,le,nv,h,e⟩ := minimal st ne
  let _ := Submodule.nontrivial_iff_ne_bot.mpr nv
  apply le_trans _ (Submodule.finrank_mono le)
  rcases Char.gap (action h) e size P small.upper with d|d
  · let T := spectrum r V
    have card : T.card ≤ finrank Closure V := spectrum_size r h
    have q : T.card ≤ 6 := card.trans d
    have bound := Char.degree (action h) e size P
    let n := Nat.card (normalizer (P : Set G))
    have b : 71*finrank Closure V ≤ (finrank Closure V)^2+n := bound
    have short : (diff T).card ≤ 23 ∧ Short T := by
      by_cases c : T.card ≤ 4
      · exact ⟨diff_five T (by omega),short_four T c⟩
      have g : 330 ≤ n := by
        rcases show finrank Closure V=5 ∨ finrank Closure V=6 by omega with x|x <;>
          rw [x] at b <;> omega
      rcases small.extra g with inv|⟨few,t,nt,p,mt⟩
      · have rev (i : Z) (hi : i ∈ T) : -i ∈ T := by
          simpa only [neg_one_mul] using multiplier h inv i hi
        exact ⟨diff_six T q rev,short_six T q rev⟩
      have l : T.card ≤ 5 := by
        by_contra! bad
        rw [show finrank Closure V=6 by omega] at b
        change n ≤ 355 at few
        omega
      exact ⟨diff_five T l,fifth l nt p (multiplier h mt)⟩
    exact (nv (no_sparse ctrl h limited short.1 short.2 (fun f hf => no f (le hf)))).elim
  exact d

end
end Book.PageParity.Wave
