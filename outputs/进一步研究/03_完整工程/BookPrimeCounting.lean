import BookRamsey
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Group
import BookAutomorphisms
import BookNormal
import BookSeven

/-! ## RootPos -/

/-!
# Positivity of paired sums of roots of unity

We do not choose a complex embedding. Each rational linear functional
defines a positive semidefinite form after averaging over the cyclic
group. Taking different functionals detects every nonzero element.
-/

namespace Book.RootPos
open Finset
variable {K I : Type} [Field K] [CharZero K] [Fintype I] {n : ℕ} {z : K}

private def form (n : ℕ) (z : K) (L : K →ₗ[ℚ] ℚ) (x y : K) : ℚ :=
  ∑ t : Fin n, L (z^t.val*x) * L (z^t.val*y)

private theorem rot (hn : 0 < n) (hz : z^n = 1) (L : K →ₗ[ℚ] ℚ) (x y : K) (i : Fin n) :
    form n z L ((z^i.val)*x) y = form n z L x ((z^i.val)⁻¹*y) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have nz : z ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  unfold form
  refine Fintype.sum_equiv (Equiv.addRight i) _ _ ?_
  intro t
  have h : z^((Equiv.addRight i t).val) = z^t.val*z^i.val := by
    change z^((t.val+i.val)%n) = _
    rw [← pow_eq_pow_mod _ hz,pow_add]
  rw [h,mul_assoc,mul_assoc _ _ ((z^i.val)⁻¹*y),mul_inv_cancel_left₀ (pow_ne_zero _ nz)]

private theorem sum_form (n : ℕ) (z : K) (L : K →ₗ[ℚ] ℚ) (f : I → K) (y : K) :
    form n z L (∑ i, f i) y = ∑ i, form n z L (f i) y := by
  unfold form
  simp only [mul_sum,map_sum,sum_mul]
  exact sum_comm

private theorem zform (n : ℕ) (z : K) (L : K →ₗ[ℚ] ℚ) (w : ℤ) (x y : K) :
    form n z L ((w:K)*x) y = w * form n z L x y := by
  unfold form
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_assoc]

private theorem swap (n : ℕ) (z : K) (L : K →ₗ[ℚ] ℚ) (x y : K) :
    form n z L x y = form n z L y x := sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem single (hn : 0 < n) (hz : z^n = 1) (L : K →ₗ[ℚ] ℚ)
    {a b : K} (p : ∃ w : Fin n → ℤ, a=∑ j, (w j : K)*z^j.val ∧
      b=∑ j, (w j : K)*(z^j.val)⁻¹) :
    form n z L (a*b) 1 = form n z L a a := by
  obtain ⟨w,h,e⟩ := p
  conv_lhs => rw [e,mul_sum,sum_form]
  conv_rhs => arg 5; rw [h]
  rw [swap _ _ _ a,sum_form]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_left_comm,zform,zform,swap _ _ _ _ 1]
  have k := rot hn hz L 1 a i
  rw [mul_one,mul_comm _ a] at k
  rw [k]

private theorem sq (n : ℕ) (z : K) (L : K →ₗ[ℚ] ℚ) (x : K) :
    0 ≤ form n z L x x := sum_nonneg fun _ _ => mul_self_nonneg _

private theorem pos (hn : 0 < n) (z : K) (L : K →ₗ[ℚ] ℚ) (x : K) (e : L x = 1) :
    0 < form n z L x x := by
  let i : Fin n := ⟨0,hn⟩
  have u : 0 < L (z^i.val*x)*L (z^i.val*x) := by simp [i,e]
  exact lt_of_lt_of_le u (single_le_sum (f := fun t : Fin n =>
    L (z^t.val*x)*L (z^t.val*x)) (fun _ _ => mul_self_nonneg _) (mem_univ _))

theorem nonneg (hn : 0 < n) (hz : z^n=1) {a b : I→K}
    (p : ∀ i, ∃ w : Fin n → ℤ, a i=∑ j, (w j : K)*z^j.val ∧ b i=∑ j, (w j : K)*(z^j.val)⁻¹)
    {r : ℤ} (e : (∑ i, a i * b i)=(r:K)) : 0 ≤ r ∧ (r=0 → ∀ i, a i=0) := by
  have eq (L : K →ₗ[ℚ] ℚ) : (r:ℚ) * form n z L 1 1 = ∑ i, form n z L (a i) (a i) := by
    rw [← zform,mul_one,← e,sum_form]
    exact sum_congr rfl fun i _ => single hn hz L (p i)
  constructor
  · obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:K) ≠ 0)
    have v : 0 ≤ (r:ℚ) * form n z L 1 1 :=
      (eq L).symm ▸ sum_nonneg fun i _ => sq n z L (a i)
    exact_mod_cast nonneg_of_mul_nonneg_left v (pos hn z L 1 hL)
  · intro zero i
    by_contra hi
    obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ hi
    have u := lt_of_lt_of_le (pos hn z L (a i) hL)
      (single_le_sum (f := fun j => form n z L (a j) (a j))
        (fun j _ => sq n z L (a j)) (mem_univ i))
    rw [← eq,zero,Int.cast_zero,zero_mul] at u
    exact (lt_irrefl _ u)

end Book.RootPos

/-! ## FrequencyCount -/

/-!
# Exceptional multiplicities among 29 frequencies

At most 116 ordered disagreements leave at most two exceptions to a
single common value. Symmetry, or a bound of 58, determines what can
happen if the value at zero vanishes.
-/

namespace Book.FrequencyCount
open Finset
private abbrev F := ZMod 29

def B (m : ZMod 29 → ℕ) : ℕ :=
  (univ.filter fun i => m i ≠ m (2*i)).card

def P (m : ZMod 29 → ℕ) : ℕ :=
  ((univ : Finset (ZMod 29 × ZMod 29)).filter fun t => m t.1 ≠ m t.2).card

theorem B_add (m n : ZMod 29 → ℕ) : B (m+n) ≤ B m + B n := by
  unfold B
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_union,mem_univ,true_and,Pi.add_apply] at hi ⊢
  exact or_iff_not_imp_left.mpr fun h e => hi (congrArg₂ (·+·) (not_ne_iff.mp h) e)

private theorem frequent (m : F → ℕ) (h : P m ≤ 116) :
    ∃ x, (univ.filter fun i => m i ≠ m x).card ≤ 4 := by
  have e : P m = ∑ x, (univ.filter fun i => m i ≠ m x).card := by
    simp only [P,card_filter,Fintype.sum_prod_type]
    rw [sum_comm]
  by_contra! bad
  have f : ∑ _ : F, 5 ≤ ∑ x, (univ.filter fun i => m i ≠ m x).card :=
    sum_le_sum fun x _ => bad x
  rw [← e] at f
  simp [F,ZMod.card] at f
  omega

private theorem lower (m : F → ℕ) (x : F) :
    let t := (univ.filter fun i => m i ≠ m x).card
    2*(29-t)*t ≤ P m := by
  let S := univ.filter fun i => m i = m x
  let T := univ.filter fun i => m i ≠ m x
  have a : S.card + T.card = 29 := by
    simpa only [F,card_univ,ZMod.card] using
      card_filter_add_card_filter_not (s := (univ : Finset F)) (fun i => m i = m x)
  have b : Disjoint (S ×ˢ T) (T ×ˢ S) := by
    rw [disjoint_left]
    intro p e f
    exact (mem_filter.mp (mem_product.mp f).1).2 (mem_filter.mp (mem_product.mp e).1).2
  have u : ((S ×ˢ T) ∪ (T ×ˢ S)).card ≤ P m := by
    apply card_le_card
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
    rcases mem_union.mp hp with i|i
    · exact (mem_filter.mp (mem_product.mp i).2).2 (e.symm.trans (mem_filter.mp (mem_product.mp i).1).2)
    · exact (mem_filter.mp (mem_product.mp i).1).2 (e.trans (mem_filter.mp (mem_product.mp i).2).2)
  rw [card_union_of_disjoint b,card_product,card_product,mul_comm T.card,← two_mul,
    ← mul_assoc,show S.card=29-T.card by omega] at u
  exact u

private theorem upper (m : F → ℕ) (x : F) :
    B m ≤ 2*(univ.filter fun i => m i ≠ m x).card := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let T := univ.filter fun i => m i ≠ m x
  let U := univ.filter fun i => m (2*i) ≠ m x
  have s : (univ.filter fun i => m i ≠ m (2*i)) ⊆ T ∪ U := by
    intro i h
    simp only [T,U,mem_union,mem_filter,mem_univ,true_and] at *
    exact or_iff_not_imp_left.mpr fun e f => h ((not_ne_iff.mp e).trans f.symm)
  have u : U.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => 2*i)
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact fun _ _ _ _ e => mul_left_cancel₀ (by decide : (2:F) ≠ 0) e
  rw [two_mul]
  exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_left u _))

theorem bound (m : ZMod 29→ℕ) (h : P m ≤ 116)
    (one : P m ≤ 58 ∨ ∀ i, m (-i) = m i) :
    B m ≤ 4 * m 0 ∨ ∃ i, i ≠ 0 ∧ (∀ j, j ≠ i → j ≠ -i → m j=0) := by
  obtain ⟨x,hx⟩ := frequent m h
  let T := univ.filter fun i => m i ≠ m x
  have lo : 2*(29-T.card)*T.card ≤ P m := lower m x
  have hi : T.card ≤ 4 := hx
  have c : T.card ≤ 2 ∧ (P m ≤ 58 → T.card ≤ 1) := by
    have e : 50*T.card ≤ P m := le_trans (Nat.mul_le_mul_right _ (show 50 ≤ 2*(29-T.card) by omega)) lo
    omega
  by_cases a : m 0 ≠ 0
  · left
    exact (upper m x).trans (show 2*T.card ≤ 4*m 0 by omega)
  have sing (i : F) (nz : i ≠ 0) (mem : i ∈ T) : ∀ j ∈ T, j = i ∨ j = -i := by
    intro j hj
    by_contra! neq
    have pair : 2 ≤ T.card := by
      have s : ({i,j} : Finset F) ⊆ T := by
        intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl <;> assumption
      simpa [Ne.symm neq.1] using card_le_card s
    have sym := one.resolve_left (fun e => by have := c.2 e; omega)
    have neg : -i ∈ T := mem_filter.mpr ⟨mem_univ _,fun u => (mem_filter.mp mem).2 ((sym i).symm.trans u)⟩
    have flip : i ≠ -i := (by decide +kernel : ∀ t : F, t ≠ 0 → t ≠ -t) i nz
    have s : ({j,i,-i} : Finset F) ⊆ T := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> assumption
    have u : 3 ≤ T.card := by simpa [neq.1,neq.2,flip] using card_le_card s
    omega
  by_cases z : m x = 0
  · right
    by_cases e : ∃ i, m i ≠ 0
    · obtain ⟨i,mi⟩ := e
      have nz : i ≠ 0 := by intro h; subst i; contradiction
      have v : i ∈ T := mem_filter.mpr ⟨mem_univ _, by rwa [z]⟩
      refine ⟨i,nz, fun j n1 n2 => ?_⟩
      by_contra b
      exact (sing i nz v j (mem_filter.mpr ⟨mem_univ _, by rwa [z]⟩)).elim n1 n2
    exact ⟨1,by decide,fun j _ _ => Classical.byContradiction fun b => e ⟨j,b⟩⟩
  left
  have zero : (0:F) ∈ T := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have f (j : F) (e : j ≠ 0) : m j = m x := by
    by_contra v
    rcases sing j e (mem_filter.mpr ⟨mem_univ _,v⟩) 0 zero with w|w
    · exact e w.symm
    · exact e (neg_eq_zero.mp w.symm)
  have same (i : F) : m i = m (2*i) := by
    by_cases e : i=0
    · simp [e]
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    exact (f i e).trans (f _ (mul_ne_zero (by decide : (2:F) ≠ 0) e)).symm
  have s : (univ.filter fun i => m i ≠ m (2*i)) = ∅ :=
    eq_empty_of_forall_notMem fun i v => (mem_filter.mp v).2 (same i)
  simp [B,s]

end Book.FrequencyCount

/-! ## PrimePack -/

/-!
# Packing conjugates of the nonzero part of a centralizer character

Suppose a Sylow 29-subgroup has order 29, and its normalizer acts on it
by the identity or inversion. A character of the centralizer that sends
a generator to 1 singles out the elements whose cyclic subgroups contain
the Sylow subgroup. Each element in the union of the conjugates of this
set occurs exactly as often as the size of the normalizer.
-/

namespace Book.PrimePack

open Finset MulAut

variable {G K : Type} [Group G]

abbrev C (h : G) := Subgroup.centralizer ({h} : Set G)

private theorem separate [Fintype G] (h : G) (o : orderOf h = 29)
    (only : ¬(29 * 29 ∣ Nat.card G))
    (τ : C h → ZMod 29) (add : ∀ c d, τ (c*d) = τ c + τ d)
    (hh : ∀ u : C h, u.val = h → τ u = 1) :
    ∃ m : ℕ, ∀ c : C h, (τ c ≠ 0 ↔ c.val ^ m ≠ 1) ∧
      c.val ^ m ∈ Subgroup.zpowers h ∧
      (τ c ≠ 0 → h ∈ Subgroup.zpowers (c.val ^ m)) := by
  classical
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have one : τ 1 = 0 := by
    have a := add 1 1
    simpa using a
  let H : C h := ⟨h, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl h)⟩
  have power (n : ℕ) : τ (H^n) = n := by
    induction n with
    | zero => simp [one]
    | succ n ih => rw [pow_succ, add, ih, hh H rfl, Nat.cast_succ]
  let L : Subgroup (C h) :=
    { carrier := {c | τ c = 0}
      one_mem' := one
      mul_mem' := by
        intro a b ha hb
        change τ a = 0 at ha
        change τ b = 0 at hb
        change τ (a*b) = 0
        rw [add,ha,hb,zero_add]
      inv_mem' := by
        intro a ha
        change τ a = 0 at ha
        change τ a⁻¹ = 0
        have k := add a a⁻¹
        rwa [mul_inv_cancel,one,ha,zero_add,eq_comm] at k }
  have base (c : C h) : c * (H ^ (τ c).val)⁻¹ ∈ L := by
    change τ _ = 0
    have k := add (c * (H ^ (τ c).val)⁻¹) (H ^ (τ c).val)
    rw [inv_mul_cancel_right, power, ZMod.natCast_zmod_val] at k
    exact add_right_cancel (k.symm.trans (zero_add _).symm)
  let E : C h ≃ L × ZMod 29 :=
    { toFun := fun c => (⟨_, base c⟩, τ c)
      invFun := fun p => p.1.val * H ^ p.2.val
      left_inv := fun c => inv_mul_cancel_right _ _
      right_inv := by
        rintro ⟨a,t⟩
        have ha : τ a.val = 0 := a.property
        have ht : τ (a.val * H ^ t.val) = t := by
          rw [add,ha,zero_add,power,ZMod.natCast_zmod_val]
        exact Prod.ext (Subtype.ext (show a.val * H ^ t.val * (H ^
          (τ (a.val * H ^ t.val)).val)⁻¹ = a.val by rw [ht,mul_inv_cancel_right])) ht }
  let m := Nat.card L
  have nc : Nat.card (C h) = m * 29 := by
    rw [Nat.card_congr E,Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod 29),
      ZMod.card]
  have nd : ¬(29 ∣ m) := by
    intro bad
    apply only
    apply dvd_trans _ (C h).card_subgroup_dvd_card
    rw [nc]
    exact Nat.mul_dvd_mul bad (dvd_refl _)
  refine ⟨m,fun c => ?_⟩
  have q : Commute c.val (h ^ (τ c).val) :=
    (Subgroup.mem_centralizer_singleton_iff.mp c.property).pow_right _
  have k : (c.val * (h^(τ c).val)⁻¹)^m = 1 := by
    let x : L := ⟨_,base c⟩
    have a : x ^ m = 1 := pow_card_eq_one'
    exact congrArg (fun b : L => b.val.val) a
  rw [q.inv_right.mul_pow,inv_pow,mul_inv_eq_one,← pow_mul] at k
  have ne : τ c ≠ 0 ↔ c.val ^ m ≠ 1 := by
    constructor
    · intro ht z
      rw [k,← orderOf_dvd_iff_pow_eq_one,o] at z
      have d := ((show Nat.Prime 29 by decide).dvd_mul.mp z).resolve_right nd
      exact ht ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt _)))
    · intro ht z
      apply ht
      rw [k,z,ZMod.val_zero,zero_mul,pow_zero]
  have mem : c.val ^ m ∈ Subgroup.zpowers h := k.symm ▸
    (Subgroup.zpowers h).pow_mem (Subgroup.mem_zpowers h) _
  refine ⟨ne,mem,fun ht => ?_⟩
  have op : orderOf (c.val ^ m) = 29 := by
    apply orderOf_eq_prime _ (ne.mp ht)
    have oh := pow_orderOf_eq_one h
    rw [o] at oh
    rw [k,← pow_mul,Nat.mul_comm _ 29,pow_mul,oh,one_pow]
  have eq : Subgroup.zpowers (c.val ^ m) = Subgroup.zpowers h := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr mem)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_zpowers,Fintype.card_zpowers,op,o]
  rw [eq]
  exact Subgroup.mem_zpowers h

private theorem count [Fintype G] [DecidableEq G] (h : G) (o : orderOf h = 29)
    [Fintype (C h)] :
    ∃ e : ℕ, (e = 1 ∨ (e = 2 ∧ ∃ g : G, g*h*g⁻¹ = h⁻¹)) ∧
      #{g : G | conj g h = h ∨ conj g h = h⁻¹} = e * Nat.card (C h) := by
  classical
  let A : Finset G := {g : G | conj g h = h}
  let B : Finset G := {g : G | conj g h = h⁻¹}
  have ca : #A = Nat.card (C h) := by
    rw [Nat.card_eq_fintype_card]
    symm
    apply Fintype.card_of_subtype (p := fun g => g ∈ C h)
    intro g
    simp [A,conj_apply,mul_inv_eq_iff_eq_mul,C,
      Subgroup.mem_centralizer_singleton_iff,commute_iff_eq]
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have eq := ((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2
    have sq : h^2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr eq
    rw [← orderOf_dvd_iff_pow_eq_one,o] at sq
    exact (by decide : ¬(29 ∣ 2)) sq
  rw [filter_or,card_union_of_disjoint dis]
  by_cases ex : ∃ r, conj r h = h⁻¹
  · obtain ⟨r,hr⟩ := ex
    have cb : #A = #B := by
      apply card_bijective (fun x => r*x) (Group.mulLeft_bijective r)
      intro x
      simp only [A,B,mem_filter,mem_univ,true_and,map_mul,MulAut.mul_apply]
      rw [← hr]
      exact (conj r).injective.eq_iff.symm
    refine ⟨2,Or.inr ⟨rfl,r,hr⟩,?_⟩
    rw [← cb,ca,two_mul]
  · have z : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun g hg => ex ⟨g,(mem_filter.mp hg).2⟩
    refine ⟨1,Or.inl rfl,?_⟩
    rw [z,card_empty,add_zero,ca,one_mul]

theorem packing [Fintype G] [Field K] (h : G) (o : orderOf h = 29)
    (only : ¬(29 * 29 ∣ Nat.card G))
    (norm : ∀ g : G, g*h*g⁻¹ ∈ Subgroup.zpowers h → g*h*g⁻¹ = h ∨ g*h*g⁻¹ = h⁻¹)
    [Fintype (C h)]
    (τ : C h → ZMod 29) (add : ∀ c d, τ (c*d) = τ c + τ d)
    (hh : ∀ u : C h, u.val = h → τ u = 1)
    (w : G → K) (inv : ∀ g y, w (g*y*g⁻¹) = w y) :
    ∃ (e : ℕ) (T : Finset G),
      (e = 1 ∨ (e = 2 ∧ ∃ g : G, g*h*g⁻¹ = h⁻¹)) ∧
      (Fintype.card G : K) * (∑ c : C h, if τ c = 0 then 0 else w c.val) =
        (e : K) * (Nat.card (C h) : K) * ∑ y ∈ T, w y := by
  classical
  obtain ⟨m,sep⟩ := separate h o only τ add hh
  let S := {c : C h // τ c ≠ 0}
  let f (x : G × S) := conj x.1 x.2.val.val
  let T := univ.image f
  let N : Finset G := {g : G | conj g h = h ∨ conj g h = h⁻¹}
  obtain ⟨e,he,hn⟩ := count h o
  have reflects (g : G) (c d : S) (eq : conj g c.val.val = d.val.val) :
      g ∈ N := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,norm g ?_⟩
    obtain ⟨z,hz⟩ := (sep c.val).2.2 c.property
    change conj g h ∈ Subgroup.zpowers h
    rw [congrArg (conj g) hz.symm]
    rw [map_zpow,map_pow,eq]
    exact (Subgroup.zpowers h).zpow_mem (sep d.val).2.1 z
  have stable (g : G) (hg : g ∈ N) (c : S) :
      ∃ d : S, conj g c.val.val = d.val.val := by
    have cm := (Subgroup.mem_centralizer_singleton_iff.mp c.val.property).map (conj g)
    have tgt : Commute (conj g c.val.val) h := by
      rcases (mem_filter.mp hg).2 with q|q
      · rwa [q] at cm
      · rw [q] at cm
        exact Commute.inv_right_iff.mp cm
    let d : C h := ⟨_,Subgroup.mem_centralizer_singleton_iff.mpr tgt⟩
    have neq : τ d ≠ 0 := by
      apply (sep d).1.mpr
      change (conj g c.val.val)^m ≠ 1
      rw [← map_pow]
      intro eq
      exact (sep c.val).1.mp c.property ((conj g).injective (eq.trans (map_one _).symm))
    exact ⟨⟨d,neq⟩,rfl⟩
  have fiber (y : G) (hy : y ∈ T) : #{x | f x = y} = e * Nat.card (C h) := by
    obtain ⟨⟨a,c⟩,_,rfl⟩ := mem_image.mp hy
    rw [← hn]
    change _ = #N
    apply card_bij (fun x _ => x.1⁻¹ * a)
    · rintro ⟨b,d⟩ hx
      have eq : conj b d.val.val = conj a c.val.val := (mem_filter.mp hx).2
      apply reflects _ c d
      rw [map_mul,MulAut.mul_apply,← eq,← MulAut.mul_apply,← map_mul,inv_mul_cancel]
      simp
    · rintro ⟨b,d⟩ hx ⟨b',d'⟩ hx' heq
      have qb : b = b' := inv_injective (mul_right_cancel heq)
      subst b'
      refine Prod.ext rfl ?_
      apply Subtype.ext
      apply Subtype.ext
      apply (conj b).injective
      exact ((mem_filter.mp hx).2).trans ((mem_filter.mp hx').2).symm
    · intro g hg
      obtain ⟨d,hd⟩ := stable g hg c
      refine ⟨(a * g⁻¹,d),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change conj (a*g⁻¹) d.val.val = conj a c.val.val
        rw [← hd,← MulAut.mul_apply,← map_mul,inv_mul_cancel_right]
      · change (a*g⁻¹)⁻¹ * a = g
        group
  have weight : (∑ c : C h, if τ c = 0 then 0 else w c.val) =
      ∑ c : S, w c.val.val := by
    rw [← sum_subtype (p := fun c : C h => τ c ≠ 0)
      (univ.filter (fun c => τ c ≠ 0)) (fun _ => by simp) (fun c => w c.val)]
    simp [sum_filter]
  refine ⟨e,T,he,?_⟩
  calc
    _ = ∑ x : G × S, w (f x) := by
      rw [weight,Fintype.sum_prod_type]
      simp only [f,conj_apply,inv,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comp,mul_sum]
      refine sum_congr rfl (fun y hy => ?_)
      rw [nsmul_eq_mul,fiber y hy,Nat.cast_mul]

end Book.PrimePack

/-! ## CentralShift -/

/-!
# Total shift on nine free orbits of order 29

Commuting permutations act on the orbits by a permutation and a translation
on each orbit. The sum of these translations, divided by nine, gives the
character needed by `Book.PrimePack.packing`.
-/

namespace Book.CentralShift

open PrimePack ConfPrime Finset

private theorem scale : (13 : ZMod 29) * ((9 : ℕ) • (1 : ZMod 29)) = 1 := by decide

theorem tau {X : Type} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    (size : Fintype.card X = 261) (h : G) (o : orderOf h = 29)
    (free : ∀ x, h.val x ≠ x) :
    ∃ τ : C h → ZMod 29, (∀ c d, τ (c*d) = τ c + τ d) ∧
      ∀ u : C h, u.val = h → τ u = 1 := by
  classical
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨e,shift⟩ := coordinates (r := 9) (g := h.val) (p := 29)
    (by simpa using o) free size
  let v (c : C h) (i : Fin 9) := (e.symm (c.val.val (e (i,0)))).1
  let t (c : C h) (i : Fin 9) := (e.symm (c.val.val (e (i,0)))).2
  have base (c : C h) (i : Fin 9) :
      c.val.val (e (i,0)) = e (v c i,t c i) := (e.apply_symm_apply _).symm
  have act (c : C h) (i : Fin 9) (x : ZMod 29) :
      c.val.val (e (i,x)) = e (v c i,x + t c i) := by
    have cc := (Subgroup.mem_centralizer_singleton_iff.mp c.property).map G.subtype
    have k := congrArg (fun σ : Equiv.Perm X => σ (e (i,0))) (cc.pow_right x.val).eq
    change c.val.val (move h.val x (e (i,0))) =
      move h.val x (c.val.val (e (i,0))) at k
    rwa [← shift,add_zero,base,← shift] at k
  have inj (c : C h) : Function.Injective (v c) := by
    intro i j eq
    have k : e (i,-t c i) = e (j,-t c j) := by
      apply c.val.val.injective
      rw [act,act,neg_add_cancel,neg_add_cancel,eq]
    exact congrArg Prod.fst (e.injective k)
  have mul (c d : C h) (i : Fin 9) :
      t (c*d) i = t d i + t c (v d i) := by
    have eq : e (v (c*d) i,t (c*d) i) = e (v c (v d i),t d i + t c (v d i)) := by
      rw [← base]
      change c.val.val (d.val.val (e (i,0))) = _
      rw [base,act]
    exact congrArg Prod.snd (e.injective eq)
  refine ⟨fun c => 13 * ∑ i, t c i,?_,?_⟩
  · intro c d
    let p := Equiv.ofBijective (v d) (Finite.injective_iff_bijective.mp (inj d))
    have k : (∑ i, t c (v d i)) = ∑ i, t c i := p.sum_comp (t c)
    simp only [mul,sum_add_distrib,k,mul_add]
    exact add_comm _ _
  · intro u hu
    have tu (i : Fin 9) : t u i = 1 := by
      have k : e (v u i,t u i) = e (i,1) := by
        rw [← base,hu]
        simpa [move,ZMod.val_one_eq_one_mod] using (shift i 0 1).symm
      exact congrArg Prod.snd (e.injective k)
    simp only [tu,sum_const,card_univ,Fintype.card_fin]
    exact scale

end Book.CentralShift

/-! ## Normalize261 -/

/-!
# Four possible multipliers on a 29-cycle subgroup in degree 261

The normalizer theorem rules out order divisible by seven. The multiplier
therefore has order dividing four. The four roots are checked modulo 29.
-/

namespace Book.ConfPrime

open Equiv Finset PrimeCycle MulAut

private theorem normalizes_generator {Y : Type} [Group Y] [Finite Y] (a b : Y)
    (h : b*a*b⁻¹ ∈ Subgroup.zpowers a) :
    b ∈ Subgroup.normalizer (Subgroup.zpowers a : Set Y) := by
  let A := Subgroup.zpowers a
  have step (x : Y) (hx : x ∈ A) : conj b x ∈ A := by
    obtain ⟨z,rfl⟩ := hx
    rw [map_zpow]
    exact A.zpow_mem h z
  let f (x : A) : A := ⟨_,step x.val x.property⟩
  have inj : Function.Injective f := by
    intro x y k
    exact Subtype.ext ((conj b).injective (congrArg Subtype.val k))
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨step x,fun hx => ?_⟩
  obtain ⟨y,hy⟩ := (Finite.injective_iff_bijective.mp inj).surjective ⟨_,hx⟩
  have eq : y.val = x := (conj b).injective (congrArg Subtype.val hy)
  exact eq ▸ y.property

private theorem fourth {Y : Type} [Group Y] [Finite Y] (h g : Y) (o : orderOf h = 29)
    (no : ¬ 7 ∣ orderOf g) (mem : g*h*g⁻¹ ∈ Subgroup.zpowers h) :
    g*h*g⁻¹ = h ∨ g*h*g⁻¹ = h⁻¹ ∨ g*h*g⁻¹ = h^12 ∨ g*h*g⁻¹ = h^17 := by
  classical
  obtain ⟨r,hr,eq⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
  have lt : r < 29 := by simpa [o] using hr
  have cg : conj g h = h^r := eq.symm
  have iterate (n : ℕ) : conj (g^n) h = h^(r^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,map_mul,MulAut.mul_apply,cg,map_pow,ih,← pow_mul,pow_succ]
  have fixed : h^(r^orderOf g) = h^1 := by
    rw [← iterate,pow_orderOf_eq_one]
    simp
  rw [RightCancelMonoid.pow_eq_pow_iff_modEq,o,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow,Nat.cast_one] at fixed
  let u : ZMod 29 := r
  have du : orderOf u ∣ orderOf g := orderOf_dvd_of_pow_eq_one fixed
  have non : r ≠ 0 := by
    intro z
    rw [z,pow_zero] at eq
    have hh : h = 1 := (conj g).injective (eq.symm.trans (map_one _).symm)
    rw [hh,orderOf_one] at o
    contradiction
  have fermat : ∀ x : Fin 29, x.val ≠ 0 → (x.val : ZMod 29) ^ 28 = 1 := by
    decide +kernel
  have d : orderOf u ∣ 28 := orderOf_dvd_of_pow_eq_one (fermat ⟨r,lt⟩ non)
  have cop := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
    (show ¬7 ∣ orderOf u from fun e => no (e.trans du))).symm
  have e : u^4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_right d)
  have roots : ∀ x : Fin 29, (x.val : ZMod 29)^4 = 1 →
      x.val = 1 ∨ x.val = 28 ∨ x.val = 12 ∨ x.val = 17 := by
    decide +kernel
  have cases : r = 1 ∨ r = 28 ∨ r = 12 ∨ r = 17 := roots ⟨r,lt⟩ e
  rw [← eq]
  rcases cases with a|a|a|a
  · exact Or.inl (by rw [a,pow_one])
  · right
    left
    rw [a,← mul_eq_one_iff_eq_inv,← pow_succ]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [o])
  · exact Or.inr (Or.inr (Or.inl (by rw [a])))
  · exact Or.inr (Or.inr (Or.inr (by rw [a])))

theorem normalize261 {X : Type} [Fintype X] {S : X → X → ℤ} {G : Subgroup (Perm X)}
    (size : Fintype.card X = 261) (s : Conference S) (a : Acts S G)
    (h : G) (o : orderOf h = 29) (g : G) (mem : g*h*g⁻¹ ∈ Subgroup.zpowers h) :
    g*h*g⁻¹ = h ∨ g*h*g⁻¹ = h⁻¹ ∨ g*h*g⁻¹ = h^12 ∨ g*h*g⁻¹ = h^17 := by
  classical
  let f := Subgroup.inclusion (show G ≤ autos S from fun x hx => a.keep ⟨x,hx⟩)
  let A := Subgroup.zpowers (f h)
  have same (x : G) : orderOf (f x) = orderOf x := by
    have k : orderOf (f x).val = orderOf x.val := rfl
    simpa using k
  have card : Nat.card A = 29 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_zpowers,same,o]
  have n : f g ∈ Subgroup.normalizer (A : Set (autos S)) := by
    apply normalizes_generator
    obtain ⟨z,hz⟩ := mem
    refine ⟨z,?_⟩
    change h^z = g*h*g⁻¹ at hz
    change f h ^ z = _
    rw [← map_zpow,hz,map_mul,map_mul,map_inv]
  let b : Subgroup.normalizer (A : Set (autos S)) := ⟨_,n⟩
  have ob : orderOf b = orderOf g := by
    rw [← Subgroup.orderOf_coe]
    exact same g
  refine fourth h g o (fun d => ?_) mem
  rw [← ob] at d
  have bad := normalizer_primes261 size s A card (p := 7) (by decide)
    (d.trans (orderOf_dvd_natCard b))
  omega

end Book.ConfPrime
