import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Fin.Basic

/-!
# R(B₂₆₅, B₂₆₇) = 1065

Standalone version over Mathlib, with the same certificate and construction
as in BookRamsey.lean. They give alternative entry points, so compile them
separately. Run from the directory containing lakefile.toml.

    lake env lean -j1 -DwarningAsError=true -o Book267.olean Book267.lean

The upper bound follows Dai and Lin, arXiv:2606.07214, Theorem 1.2.
For the lower bound we give a 1064-vertex colouring via a symmetric
weighing matrix and a triple of periodic sequences of length 133.
All three sequences are specified at the end of this file.
-/

/-!
# Books and their Ramsey numbers

Red is `false` and blue is `true`. A book is a (not necessarily induced)
subgraph. The spine and the page vertices are required to be distinct.
No condition is imposed on edges between pages or on diagonal colours.
-/

namespace Book

open Finset
variable {V : Type} {a b N : ℕ}

/-- A monochromatic spine and an injection of the page vertices. -/
def Contains (c : V → V → Bool) (t : Bool) (k : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ c x y = t ∧ ∃ f : Fin k ↪ V,
    ∀ i, f i ≠ x ∧ f i ≠ y ∧ c x (f i) = t ∧ c y (f i) = t

/-- Every symmetric two-colouring of the complete graph has one of the books. -/
def Forces (N a b : ℕ) : Prop :=
  ∀ c : Fin N → Fin N → Bool, (∀ x y, c x y = c y x) →
    Contains c false a ∨ Contains c true b

/-- The exact Ramsey number, including failure at every smaller order. -/
def IsBookRamsey (a b N : ℕ) : Prop :=
  Forces N a b ∧ ∀ m, m < N → ¬ Forces m a b

theorem Contains.map {W : Type} {c : W → W → Bool} {t : Bool}
    (e : V ↪ W) (h : Contains (fun x y => c (e x) (e y)) t a) : Contains c t a := by
  obtain ⟨x, y, hxy, hc, f, hf⟩ := h
  refine ⟨e x, e y, e.injective.ne hxy, hc, f.trans e, fun i => ?_⟩
  obtain ⟨hx, hy, h₁, h₂⟩ := hf i
  exact ⟨e.injective.ne hx, e.injective.ne hy, h₁, h₂⟩

/-- Signs are used only for the internal counting argument. -/
def Sign (x : ℤ) : Prop := x = -1 ∨ x = 1

def Valid (K : V → V → ℤ) : Prop :=
  (∀ x y, K x y = K y x) ∧ (∀ x y, x ≠ y → Sign (K x y))

variable [Fintype V] [DecidableEq V]

def pages (K : V → V → ℤ) (t : ℤ) (x y : V) : Finset V :=
  univ.filter fun z => z ≠ x ∧ z ≠ y ∧ K x z = t ∧ K y z = t

def row (K : V → V → ℤ) (x : V) : ℤ := ∑ z, K x z

def dot (K : V → V → ℤ) (x y : V) : ℤ := ∑ z, K x z * K y z

def val (t : Bool) : ℤ := if t then 1 else -1

/-- Change representation freely on the diagonal. -/
theorem contains_iff {K : V → V → ℤ} {c : V → V → Bool}
    (hc : ∀ x y, x ≠ y → K x y = val (c x y)) (t : Bool) (k : ℕ) :
    Contains c t k ↔ ∃ x y, x ≠ y ∧ K x y = val t ∧ k ≤ (pages K (val t) x y).card := by
  have eqv : ∀ x y, x ≠ y → (K x y = val t ↔ c x y = t) := by
    intro x y h
    rw [hc _ _ h]
    cases t <;> cases c x y <;> decide
  constructor
  · rintro ⟨x, y, h, he, f, hf⟩
    refine ⟨x, y, h, (eqv x y h).mpr he, ?_⟩
    have sub : Set.range f ⊆ (pages K (val t) x y : Set V) := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨ha, hb, hu, hv⟩ := hf i
      exact mem_filter.mpr ⟨mem_univ _, ha, hb, (eqv _ _ ha.symm).mpr hu,
        (eqv _ _ hb.symm).mpr hv⟩
    have hle := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin k)))
      (t := pages K (val t) x y) f (fun i _ => sub ⟨i, rfl⟩) f.injective.injOn
    simpa using hle
  · rintro ⟨x, y, h, he, hk⟩
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin k) (s := pages K (val t) x y) (by simpa)
    refine ⟨x, y, h, (eqv x y h).mp he, f, fun i => ?_⟩
    obtain ⟨_, ha, hb, hu, hv⟩ := mem_filter.mp (hf ⟨i, rfl⟩)
    exact ⟨ha, hb, (eqv _ _ ha.symm).mp hu, (eqv _ _ hb.symm).mp hv⟩

/-- Count pages using a correlation. The two endpoints contribute the correction terms. -/
theorem four_pages {K : V → V → ℤ} (hK : Valid K) {x y : V} (hxy : x ≠ y)
    {t : ℤ} (ht : K x y = t) :
    4 * ((pages K t x y).card : ℤ) = (Fintype.card V : ℤ) - 4 +
      t * (row K x + row K y - 2 * K x x - 2 * K y y) + dot K x y := by
  have hs : Sign t := ht ▸ hK.2 _ _ hxy
  have hz (z : V) :
      (if z ≠ x ∧ z ≠ y ∧ K x z = t ∧ K y z = t then (4 : ℤ) else 0) =
      1 + t * K x z + t * K y z + K x z * K y z -
      (if z = x then 2 + 2 * t * K x x else 0) -
      (if z = y then 2 + 2 * t * K y y else 0) := by
    by_cases hx : z = x
    · subst z
      rw [hK.1 y x, ht]
      rcases hs with rfl | rfl <;> simp [hxy] <;> ring
    by_cases hy : z = y
    · subst z
      rw [ht]
      rcases hs with rfl | rfl <;> simp [hxy.symm] <;> ring
    rcases hs with rfl | rfl <;> rcases hK.2 x z (Ne.symm hx) with h | h <;>
      rcases hK.2 y z (Ne.symm hy) with g | g <;> norm_num [hx, hy, h, g]
  have h := Finset.sum_congr (s₁ := univ) rfl (fun z _ => hz z)
  rw [← Finset.sum_filter] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true] at h
  unfold row dot pages
  linear_combination h

/-- A single witness rules out all smaller orders by restriction. -/
theorem witness {K : V → V → ℤ} (hK : Valid K)
    (hr : ∀ x y, x ≠ y → K x y = -1 → (pages K (-1) x y).card < a)
    (hb : ∀ x y, x ≠ y → K x y = 1 → (pages K 1 x y).card < b)
    (hn : N ≤ Fintype.card V) : ¬ Forces N a b := by
  let c : V → V → Bool := fun x y => decide (K x y = 1)
  have h : ∀ x y, x ≠ y → K x y = val (c x y) := by
    intro x y h
    rcases hK.2 _ _ h with he | he <;> norm_num [c, val, he]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin N) (β := V) (by simpa)
  intro hf
  rcases hf (fun x y => c (e x) (e y)) (by intro x y; simp [c, hK.1 (e x) (e y)]) with r | r
  · obtain ⟨x, y, hy, ht, hk⟩ := (contains_iff h false a).mp (Contains.map (c := c) e r)
    exact (hr x y hy ht).not_ge hk
  · obtain ⟨x, y, hy, ht, hk⟩ := (contains_iff h true b).mp (Contains.map (c := c) e r)
    exact (hb x y hy ht).not_ge hk

end Book

/-!
# Equality in the triangle count

Write rᵢ for the sum of row i of a zero-diagonal sign matrix S. If the
two book sizes are a and b, put d = b - a. At order N = 2(a+b)+1 the
entrywise inequalities sum to ∑ᵢ rᵢ(3rᵢ - 2d) ≤ 0. Every rᵢ is even.
For 0 ≤ d ≤ 2 this forces equality everywhere.
-/

namespace Book
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Twice the number of blue neighbours. -/
theorem degree_eq {K : V → V → ℤ} (hv : Valid K) (hd : ∀ x, K x x = 0) (x : V) :
    2 * (∑ y, if K x y = 1 then (1 : ℤ) else 0) =
      row K x + Fintype.card V - 1 := by
  have hp (y : V) : 2 * (if K x y = 1 then (1 : ℤ) else 0) =
      K x y + 1 - (if x = y then 1 else 0) := by
    by_cases h : x = y
    · subst y
      simp [hd]
    rcases hv.2 x y h with he | he <;> norm_num [he, h]
  rw [Finset.mul_sum]
  simp_rw [hp]
  simp [row, sum_sub_distrib, sum_add_distrib]

theorem square_diag {K : V → V → ℤ} (hv : Valid K)
    (hd : ∀ x, K x x = 0) (x : V) : dot K x x = (Fintype.card V : ℤ) - 1 := by
  have hp (y : V) : K x y * K x y = 1 - (if x = y then 1 else 0) := by
    by_cases h : x = y
    · subst y
      simp [hd]
    rcases hv.2 x y h with he | he <;> norm_num [he, h]
  unfold dot
  simp_rw [hp]
  simp [sum_sub_distrib]

variable (K : V → V → ℤ) (d : ℤ)

/-- A positive entry would violate one of the page bounds. -/
private def defect (x y : V) : ℤ :=
  dot K x y + row K x * K x y + row K y * K y x -
    (2 * d) * K x y + 1 - (if x = y then (Fintype.card V : ℤ) else 0)

omit [DecidableEq V] in
theorem sum_dot (hs : ∀ x y, K x y = K y x) :
    ∑ x, ∑ y, dot K x y = ∑ x, row K x * row K x := by
  have h (x : V) : ∑ y, dot K x y = ∑ z, K x z * row K z := by
    unfold dot
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← Finset.mul_sum]
    congr 1
    exact sum_congr rfl (fun y _ => hs y z)
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← Finset.sum_mul]
  congr 1
  exact sum_congr rfl (fun x _ => hs x z)

private theorem total (hs : ∀ x y, K x y = K y x) :
    ∑ x, ∑ y, defect K d x y = ∑ x, row K x * (3 * row K x - 2 * d) := by
  have h₁ : (∑ x, ∑ y, row K x * K x y) = ∑ x, row K x * row K x := by
    simp only [← Finset.mul_sum, row]
  have h₂ : (∑ x, ∑ y, row K y * K y x) = ∑ x, row K x * row K x := by
    rw [sum_comm]
    exact h₁
  have h₃ : (∑ x, ∑ y, 2 * d * K x y) = ∑ x, 2 * d * row K x := by
    simp only [← Finset.mul_sum, row]
  unfold defect
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [sum_dot K hs, h₁, h₂, h₃]
  have he : (∑ x : V, ∑ _y : V, (1 : ℤ)) =
      ∑ x : V, ∑ y : V, (if x = y then (Fintype.card V : ℤ) else 0) := by simp
  rw [he, add_sub_cancel_right, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun x _ => by ring)

private theorem row_pos {r d : ℤ} (hr : r % 2 = 0) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hn : r ≠ 0) : 0 < r * (3 * r - 2 * d) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact mul_pos_of_neg_of_neg h (by omega)
  · exact mul_pos h (by omega)

private theorem rigidity (hv : Valid K) (hz : ∀ x, K x x = 0)
    (hodd : Fintype.card V % 2 = 1) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hc : ∀ x y, defect K d x y ≤ 0) :
    (∀ x, row K x = 0) ∧
    (∀ x y, dot K x y = (if x = y then (Fintype.card V : ℤ) else 0) - 1 + 2 * d * K x y) := by
  have he (x : V) : row K x % 2 = 0 := by
    have := degree_eq hv hz x
    omega
  have hp (x : V) (_ : x ∈ univ) : 0 ≤ row K x * (3 * row K x - 2 * d) := by
    by_cases h : row K x = 0
    · simp [h]
    exact (row_pos (he x) hd hd' h).le
  have hn (x : V) (_ : x ∈ univ) : ∑ y, defect K d x y ≤ 0 :=
    sum_nonpos fun y _ => hc x y
  have ht := total K d hv.1
  have ht₀ : ∑ x, ∑ y, defect K d x y = 0 :=
    le_antisymm (sum_nonpos hn) (ht.symm ▸ sum_nonneg hp)
  have hr (x : V) : row K x = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg hp).mp (ht.symm.trans ht₀) x (mem_univ x)
    by_contra hnz
    exact (row_pos (he x) hd hd' hnz).ne' h
  refine ⟨hr, fun x y => ?_⟩
  have hx := (sum_eq_zero_iff_of_nonpos hn).mp ht₀ x (mem_univ x)
  have hy := (sum_eq_zero_iff_of_nonpos (fun j _ => hc x j)).mp hx y (mem_univ y)
  simp only [defect, hr, zero_mul] at hy
  linear_combination hy

/-- All data needed from a hypothetical colouring at the critical order. -/
structure Extremal (K : V → V → ℤ) (d : ℤ) : Prop where
  valid : Valid K
  diag : ∀ i, K i i = 0
  rows : ∀ i, row K i = 0
  corr : ∀ i j, dot K i j =
    (if i = j then (Fintype.card V : ℤ) else 0) - 1 + 2 * d * K i j

theorem extremal_of_failure {N a b : ℕ} (hs : N = 2 * (a + b) + 1)
    (hl : a ≤ b) (hu : b ≤ a + 2) (hf : ¬ Forces N a b) :
    ∃ S : Fin N → Fin N → ℤ, Extremal S ((b : ℤ) - a) := by
  simp only [Forces, not_forall, not_or] at hf
  obtain ⟨c, hc, hn, hn'⟩ := hf
  let S := fun i j => if i = j then (0 : ℤ) else val (c i j)
  have rep : ∀ i j, i ≠ j → S i j = val (c i j) := by
    intro i j hij
    simp [S, hij]
  have hz (i) : S i i = 0 := by simp [S]
  have hv : Valid S := by
    constructor
    · intro i j
      simp only [S, hc i j, eq_comm (a := i) (b := j)]
    · intro i j hij
      rw [rep i j hij]
      cases c i j <;> simp [Sign, val]
  have upper (i j) : defect S ((b : ℤ) - a) i j ≤ 0 := by
    by_cases hij : i = j
    · subst j
      simp [defect, hz, square_diag hv hz]
    unfold defect
    rw [hv.1 j i]
    simp only [hij, ↓reduceIte]
    rcases hv.2 i j hij with he | he
    · have h : (pages S (-1) i j).card < a := by
        by_contra! hem
        exact hn ((contains_iff rep false a).mpr ⟨i, j, hij, he, hem⟩)
      have p := four_pages hv hij he
      rw [hz, hz, Fintype.card_fin] at p
      rw [he]
      omega
    · have h : (pages S 1 i j).card < b := by
        by_contra! hem
        exact hn' ((contains_iff rep true b).mpr ⟨i, j, hij, he, hem⟩)
      have p := four_pages hv hij he
      rw [hz, hz, Fintype.card_fin] at p
      rw [he]
      omega
  obtain ⟨hr, he⟩ := rigidity S ((b : ℤ) - a) hv hz
    (by rw [Fintype.card_fin]; omega) (by omega) (by omega) upper
  exact ⟨S, hv, hz, hr, he⟩

end Book

/-!
# The trace obstruction for a gap of two

If N = 2(a+b)+1 and b = a+2, equality in the triangle count gives
S² = N I - J + 4 S and S 1 = 0. On the zero-sum subspace, S-2I has
square (N+4)I. The trace of the positive spectral projector is integral.
We build it as a matrix to avoid assuming an eigenvalue multiplicity formula.
-/

namespace Book
namespace Trace
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem trace_integral (A : Matrix V V ℝ) (h : A * A = A) :
    ∃ m : ℕ, A.trace = (m : ℝ) := by
  have e : IsIdempotentElem A.toLin' := by
    change A.toLin' ∘ₗ A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, h]
  have p := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr e
  exact ⟨_, A.trace_toLin'_eq.symm.trans p.trace⟩

private theorem project {n r : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = n + 4)
    (P S : Matrix V V ℝ)
    (hpp : P * P = P) (hps : P * S = S) (hsp : S * P = S)
    (hss : S * S = n • P + (4 : ℝ) • S)
    (tp : P.trace = n - 1) (ts : S.trace = 0) :
    ∃ k : ℕ, r * (n - 1 - 2 * k) = 2 * (n - 1) := by
  let T := S - (2 : ℝ) • P
  have hpt : P * T = T := by simp only [T, mul_sub, Matrix.mul_smul, hps, hpp]
  have htp : T * P = T := by simp only [T, sub_mul, Matrix.smul_mul, hsp, hpp]
  have htt : T * T = (r ^ 2) • P := by
    rw [hr2]
    simp only [T, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      hss, hsp, hps, hpp]
    module
  let E := (1 / 2 : ℝ) • (P + r⁻¹ • T)
  have he : E * E = E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      hpp, hpt, htp, htt]
    match_scalars <;> field_simp <;> ring
  obtain ⟨k, hk⟩ := trace_integral E he
  refine ⟨k, ?_⟩
  simp only [E, T, trace_smul, trace_add, trace_sub, ts, tp, smul_eq_mul] at hk
  field_simp at hk
  linarith

set_option maxHeartbeats 800000 in
theorem spectral {K : V → V → ℤ} (h : Extremal K 2) (hn : 1 < Fintype.card V) :
    ∃ k : ℕ, Real.sqrt (↑(Fintype.card V + 4 : ℕ)) *
      ((Fintype.card V : ℝ) - 1 - 2 * k) = 2 * ((Fintype.card V : ℝ) - 1) := by
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by
    unfold n
    exact Nat.cast_pos.mpr (by omega)
  let S : Matrix V V ℝ := Matrix.of fun x y => (K x y : ℝ)
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  let P := (1 : Matrix V V ℝ) - n⁻¹ • J
  have row0 (i : V) : ∑ j, (K i j : ℝ) = 0 := by
    rw [← Int.cast_sum]
    change (row K i : ℝ) = 0
    rw [h.rows, Int.cast_zero]
  have hjj : J * J = n • J := by
    ext i j
    simp [Matrix.mul_apply, J, n]
  have hsj : S * J = 0 := by
    ext i j
    simp [Matrix.mul_apply, S, J, row0]
  have hjs : J * S = 0 := by
    ext i j
    simp [Matrix.mul_apply, S, J, h.valid.1 _ j, row0]
  have hp : P * P = P := by
    simp only [P, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hjj, one_mul, mul_one]
    match_scalars <;> field_simp
    ring
  have hps : P * S = S := by
    simp only [P, sub_mul, Matrix.smul_mul, hjs, one_mul, smul_zero, sub_zero]
  have hsp : S * P = S := by
    simp only [P, mul_sub, Matrix.mul_smul, hsj, mul_one, smul_zero, sub_zero]
  have hss : S * S = n • P + (4 : ℝ) • S := by
    have np : n • P = n • (1 : Matrix V V ℝ) - J := by
      simp [P, smul_sub, smul_smul, hn'.ne']
    rw [np]
    ext i j
    have hdot : (S * S) i j = (dot K i j : ℝ) := by
      simp only [Matrix.mul_apply, S, Matrix.of_apply, dot, Int.cast_sum, Int.cast_mul]
      exact sum_congr rfl (fun k _ => by rw [h.valid.1 k j])
    rw [hdot, h.corr]
    by_cases e : i = j <;> simp [S, J, n, e]
  have tp : P.trace = n - 1 := by
    have tj : J.trace = n := by simp [Matrix.trace, Matrix.diag, J, n]
    unfold P
    rw [trace_sub, trace_smul, tj, smul_eq_mul, inv_mul_cancel₀ hn'.ne',
      trace_one]
  have ts : S.trace = 0 := by simp [Matrix.trace, Matrix.diag, S, h.diag]
  have hd : (↑(Fintype.card V + 4 : ℕ) : ℝ) = n + 4 := by simp [n]
  rw [hd]
  exact project (Real.sqrt_pos.mpr (by linarith : 0 < n + 4))
    (Real.sq_sqrt (by linarith)) P S hp hps hsp hss tp ts

end Trace
end Book

namespace Book

/-- For N = 4n-3 the trace equation forces √(N+4) to be an odd divisor
of 10. The only possible value when n ≥ 3 is 5. -/
private theorem exception {N n k : ℕ} (hn : 3 ≤ n) (hN : N = 4 * n - 3)
    (h : Real.sqrt (↑(N + 4 : ℕ)) * ((N : ℝ) - 1 - 2 * k) = 2 * ((N : ℝ) - 1)) :
    n = 6 := by
  have hv : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hs : IsSquare (N + 4) := by
    by_contra hns
    have hi := irrational_sqrt_natCast_iff.mpr hns
    have ha : (N : ℝ) - 1 - 2 * k ≠ 0 := by
      intro he
      rw [he, mul_zero] at h
      linarith
    apply hi.ne_rational (2 * ((N : ℤ) - 1)) ((N : ℤ) - 1 - 2 * k)
    push_cast at h ⊢
    exact (eq_div_iff ha).mpr h
  obtain ⟨t, ht⟩ := hs
  have rt : Real.sqrt (↑(N + 4 : ℕ)) = t := by
    rw [ht, Nat.cast_mul, ← pow_two, Real.sqrt_sq (by positivity)]
  rw [rt] at h
  have hx : (t : ℤ) * ((N : ℤ) - 1 - 2 * k) = 2 * ((N : ℤ) - 1) := by
    exact_mod_cast h
  have ht' : (N : ℤ) + 4 = (t : ℤ) * t := by exact_mod_cast ht
  have hd : (t : ℤ) ∣ 10 :=
    ⟨2 * (t : ℤ) - ((N : ℤ) - 1 - 2 * k), by linarith only [ht', hx]⟩
  have hd' : t ∣ 10 := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by decide : 0 < 10) hd'
  interval_cases t <;> norm_num at ht <;> omega

/-- The upper bound of Dai and Lin, with its exceptional parameter explicit. -/
theorem gap_two_upper (n : ℕ) (hn : 3 ≤ n) (he : n ≠ 6) :
    Forces (4 * n - 3) (n - 2) n := by
  by_contra hf
  obtain ⟨K, h⟩ := extremal_of_failure (by omega) (by omega) (by omega) hf
  rw [show (n : ℤ) - ↑(n - 2) = 2 by omega] at h
  obtain ⟨k, hk⟩ := Trace.spectral h (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hk
  exact he (exception hn rfl hk)

end Book

namespace Book.Barrier
variable {I : Type}

structure Signed (H : I → I → ℤ) : Prop where
  symm : ∀ i j, H i j = H j i
  sign : ∀ i j, Sign (H i j)

end Book.Barrier

namespace Book.Amicable
open Finset Barrier

variable {T : Type} [Fintype T]

def gram (A B : T → T → ℤ) (i j : T) : ℤ := ∑ k, A i k * B j k

theorem neg_sign {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> unfold Sign <;> decide

/-- Exactly one of the entries is nonzero, and that entry is a sign. -/
def Separate (x y : ℤ) : Prop := (Sign x ∧ y = 0) ∨ (x = 0 ∧ Sign y)

/-- Symmetric weighing matrices with complementary nonzero positions. -/
structure Layer [DecidableEq T] (A B : T → T → ℤ) (a b : ℤ) : Prop where
  left : ∀ u v, A u v = A v u
  right : ∀ u v, B u v = B v u
  sep : ∀ u v, Separate (A u v) (B u v)
  ga : ∀ u v, gram A A u v = if u = v then a else 0
  gb : ∀ u v, gram B B u v = if u = v then b else 0

/-- L(A,B) has diagonal blocks A+B and off-diagonal blocks A-B. -/
def combine (A B : T → T → ℤ) (u v : T × Bool) : ℤ :=
  A u.1 v.1 + if u.2 = v.2 then B u.1 v.1 else -B u.1 v.1

theorem combine_gram (A B C D : T → T → ℤ) (u v : T × Bool) :
    gram (combine A B) (combine C D) u v =
      2 * gram A C u.1 v.1 + (if u.2 = v.2 then 2 else -2) * gram B D u.1 v.1 := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  have sum_bit (z : T) :
      (∑ c, combine A B (x,a) (z,c) * combine C D (y,b) (z,c)) =
        2 * (A x z * C y z) + (if a = b then 2 else -2) * (B x z * D y z) := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, combine, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte] <;> ring
  unfold gram
  rw [Fintype.sum_prod_type]
  simp_rw [sum_bit]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

theorem combine_row (A B : T → T → ℤ) (u : T × Bool) :
    row (combine A B) u = 2 * row A u.1 := by
  rcases u with ⟨x,a⟩
  have sum_bit (z : T) : (∑ c, combine A B (x,a) (z,c)) = 2 * A x z := by
    cases a <;>
      simp only [Fintype.sum_bool, combine, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte] <;> ring
  unfold row
  rw [Fintype.sum_prod_type]
  simp_rw [sum_bit]
  rw [← mul_sum]

section Layers

variable [DecidableEq T] {A B U V P N : T → T → ℤ} {a b w : ℤ}

theorem Layer.signed (h : Layer A B a b) : Signed (combine A B) := by
  constructor
  · intro u v
    simp only [combine, h.left u.1 v.1, h.right u.1 v.1, eq_comm (a := u.2) (b := v.2)]
  · intro u v
    rcases h.sep u.1 v.1 with ⟨hs,hz⟩ | ⟨hz,hs⟩
    · simpa [combine, hz] using hs
    · simp only [combine, hz, zero_add]
      split
      · exact hs
      · exact neg_sign hs

theorem Layer.products (h : Layer A B a b) (u v : T × Bool) (e : u ≠ v) :
    dot (combine A B) u v = if u.1 = v.1 then 2*a - 2*b else 0 := by
  change gram (combine A B) (combine A B) u v = _
  rw [combine_gram, h.ga, h.gb]
  by_cases hx : u.1 = v.1
  · have hb : u.2 ≠ v.2 := fun he => e (Prod.ext hx he)
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right hb, ite_eq_left hx]
    ring
  · simp [hx]

end Layers
end Book.Amicable

/-!
# Pairs of missing entries in a symmetric weighing matrix

In each pair of rows the two diagonal signs are opposite. Both rows
have their two zeros on the same pair of columns. Fill the zero block
with a two by two Hadamard matrix, ordering its rows and columns using
the diagonal signs. Book.Amicable.combine then gives a witness at gap two.

The second part supplies these hypotheses from a propus array. Only
one of the two full sequences is required to be symmetric.
-/

namespace Book.Propus
open Finset Amicable

section Twin
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The nonzero part of a pair of complementary layers. -/
structure Twin (W : V × Bool → V × Bool → ℤ) (w : ℤ) where
  rev : V → V
  plus : V → Bool
  inv : Function.Involutive rev
  ne : ∀ x, rev x ≠ x
  symm : ∀ u v, W u v = W v u
  zero : ∀ x i j, W (x,i) (rev x,j) = 0
  full : ∀ x y, rev x ≠ y → ∀ i j, Sign (W (x,i) (y,j))
  diag : ∀ x i, W (x,i) (x,i) = if i = plus x then 1 else -1
  orth : ∀ u v, gram W W u v = if u = v then w else 0

namespace Twin

private def tile (a b i j : Bool) : ℤ := if i = a ∨ j = b then 1 else -1

private theorem tile_symm : ∀ a b i j, tile a b i j = tile b a j i := by decide +kernel

private theorem tile_rows : ∀ a b i, row (tile a b) i =
    1 + (if i = a then 1 else -1) := by decide +kernel

private theorem tile_dot : ∀ a b i j, dot (tile a b) i j =
    if i = j then 2 else 0 := by decide +kernel

variable {W : V × Bool → V × Bool → ℤ} {w : ℤ} (p : Twin W w)

def fill (u v : V × Bool) : ℤ :=
  if p.rev u.1 = v.1 then tile (p.plus u.1) (p.plus v.1) u.2 v.2 else 0

private theorem rev_iff (x y : V) : p.rev x = y ↔ p.rev y = x := by
  constructor
  · rintro rfl
    exact p.inv x
  · rintro rfl
    exact p.inv y

theorem layer : Layer p.fill W 2 w := by
  refine ⟨?_,p.symm,?_,?_,p.orth⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp only [fill,p.rev_iff x y,tile_symm (p.plus x) (p.plus y) i j]
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases h : p.rev x = y
    · subst y
      left
      refine ⟨?_,p.zero x i j⟩
      simp only [fill,↓reduceIte,tile]
      split <;> unfold Sign <;> decide
    · exact Or.inr ⟨ite_eq_right h,p.full x y h i j⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    rw [gram,Fintype.sum_prod_type]
    by_cases h : x = y
    · subst y
      simpa [fill,dot] using tile_dot (p.plus x) (p.plus (p.rev x)) i j
    · have ne := p.inv.injective.ne h
      have eq : (x,i) ≠ (y,j) := fun g => h (congrArg Prod.fst g)
      rw [ite_eq_right eq]
      apply sum_eq_zero
      intro z _
      by_cases hz : p.rev x = z
      · subst z
        simp [fill,Ne.symm ne]
      · simp [fill,hz]

theorem rows (u : V × Bool) : row p.fill u = 1 + p.fill u u + W u u := by
  rcases u with ⟨x,i⟩
  rw [row,Fintype.sum_prod_type]
  simpa [p.diag,fill,p.ne,row] using tile_rows (p.plus x) (p.plus (p.rev x)) i

theorem exact_value (f : Twin W w) (hw : 2 ≤ w) {n : ℕ}
    (size : Fintype.card V + 1 = n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  have h : Valid (combine f.fill W) :=
    ⟨f.layer.signed.symm,fun i j _ => f.layer.signed.sign i j⟩
  have r (u : (V × Bool) × Bool) : row (combine f.fill W) u =
      2 + 2 * combine f.fill W u u := by
    rw [combine_row,f.rows]
    simp only [combine,↓reduceIte]
    ring
  have c : Fintype.card ((V × Bool) × Bool) + 4 = 4*n := by
    simp only [Fintype.card_prod,Fintype.card_bool]
    omega
  have m (u v : (V × Bool) × Bool) (ne : u ≠ v) (t : ℤ)
      (ht : combine f.fill W u v = t) :
      4 * ((pages (combine f.fill W) t u v).card : ℤ) ≤
        (Fintype.card ((V × Bool) × Bool) : ℤ) - 4 + t*4 := by
    have g := four_pages h ne ht
    rw [r,r,f.layer.products u v ne] at g
    split at g <;> linarith
  refine ⟨gap_two_upper n hn he,fun k hk => witness h ?_ ?_ (by omega)⟩
  · intro x y ne ht
    have := m x y ne _ ht
    omega
  · intro x y ne ht
    have := m x y ne _ ht
    omega

end Twin
end Twin

section Triple

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Periodic cross correlation, with additive notation for the index group. -/
def corr (f g : G → ℤ) (t : G) : ℤ := ∑ z, f z * g (z + t)

def back (f : G → ℤ) (t : G) : ℤ := f (-t)

private theorem shift (f g : G → ℤ) (x y : G) :
    (∑ z, f (z+x) * g (z+y)) = corr f g (y-x) := by
  rw [corr, ← Equiv.sum_comp (Equiv.addRight x) (fun z => f z * g (z+(y-x)))]
  apply sum_congr rfl
  intro z _
  change f (z+x) * g (z+y) = f (z+x) * g (z+x+(y-x))
  rw [show z+x+(y-x) = z+y by abel]

private theorem swap (f g : G → ℤ) (x y : G) :
    corr f g (x-y) = corr g f (y-x) := by
  rw [← shift,← shift]
  apply sum_congr rfl
  intro z _
  rw [mul_comm]

private theorem revcorr (f g : G → ℤ) (t : G) :
    corr (back f) (back g) t = corr g f t := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.neg G) (fun z => back f z * back g (z+t))]
  rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun z => g z * f (z+t))]
  apply sum_congr rfl
  intro z _
  change f (- -z) * g (-(-z+t)) = g (z + -t) * f (z + -t + t)
  rw [neg_neg,show -(-z+t) = z + -t by abel,show z + -t + t = z by abel,mul_comm]

private theorem halfrev (f g : G → ℤ) (t : G) :
    corr f (back g) t = corr g (back f) t := by
  have h : back (back f) = f := by funext z; simp [back]
  simpa only [h] using revcorr (back f) g t

private theorem halfleft (f g : G → ℤ) (t : G) :
    corr (back f) g t = corr (back g) f t := by
  have h : back (back g) = g := by funext z; simp [back]
  simpa only [h] using revcorr f (back g) t

private theorem np (f g : G → ℤ) (x y : G) :
    corr f g (-y - x) = corr g f (y - -x) := by
  rw [swap,show x - -y = y - -x by abel]

variable [DecidableEq G]

/-- Sequence a has one hole. The two other sequences are full. -/
structure Triple (a c d : G → ℤ) : Prop where
  zero : a 0 = 0
  aSign : ∀ t, t ≠ 0 → Sign (a t)
  cSign : ∀ t, Sign (c t)
  dSign : ∀ t, Sign (d t)
  even : ∀ t, d (-t) = d t
  energy : ∀ t, 2*corr a a t + corr c c t + corr d d t =
    if t = 0 then 4*(Fintype.card G : ℤ)-2 else 0

/-- The four propus rows, in the order 1,4,2,3.
The two identical blocks in the first row use the punctured sequence. -/
def weigh (a c d : G → ℤ) : (Bool × G) × Bool → (Bool × G) × Bool → ℤ
  | ((false,x),false), ((false,z),false) => -d (z + -x)
  | ((false,x),false), ((false,z),true) => c (z + x)
  | ((false,x),true), ((false,z),false) => c (z + x)
  | ((false,x),true), ((false,z),true) => d (z + -x)
  | ((false,x),false), ((true,z),_) => a (z + x)
  | ((false,x),true), ((true,z),false) => -back a (z + x)
  | ((false,x),true), ((true,z),true) => back a (z + x)
  | ((true,x),_), ((false,z),false) => a (z + x)
  | ((true,x),false), ((false,z),true) => -back a (z + x)
  | ((true,x),true), ((false,z),true) => back a (z + x)
  | ((true,x),false), ((true,z),false) => back c (z + x)
  | ((true,x),false), ((true,z),true) => d (z + -x)
  | ((true,x),true), ((true,z),false) => d (z + -x)
  | ((true,x),true), ((true,z),true) => -back c (z + x)

namespace Triple
variable {a c d : G → ℤ} (h : Triple a c d)

include h in
theorem orth (u v : (Bool × G) × Bool) :
    gram (weigh a c d) (weigh a c d) u v =
      if u = v then 4*(Fintype.card G : ℤ)-2 else 0 := by
  rcases u with ⟨⟨b,x⟩,i⟩
  rcases v with ⟨⟨e,y⟩,j⟩
  have E := h.energy (y-x)
  simp only [sub_eq_zero,eq_comm (a := y) (b := x)] at E
  cases b <;> cases i <;> cases e <;> cases j <;>
    simp only [gram,Fintype.sum_prod_type,Fintype.sum_bool,weigh,mul_neg,neg_mul,neg_neg,
      sum_add_distrib,sum_neg_distrib,shift,np,revcorr,halfrev c a,halfleft c a,
      Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,and_true,
      false_and,and_false,↓reduceIte] <;> linarith

def twin (h : Triple a c d) :
    Twin (weigh a c d) (4*(Fintype.card G : ℤ)-2) where
  rev u := (!u.1,-u.2)
  plus u := if u.1 then decide (back c (u.2+u.2) = -1) else decide (d 0 = 1)
  inv := by rintro ⟨u,x⟩; simp
  ne := by rintro ⟨u,x⟩; cases u <;> simp
  symm := by
    rintro ⟨⟨b,x⟩,i⟩ ⟨⟨e,y⟩,j⟩
    have hd : d (y + -x) = d (x + -y) := by
      rw [← h.even (y + -x),show -(y + -x) = x + -y by abel]
    cases b <;> cases i <;> cases e <;> cases j <;>
      simp only [weigh,hd,add_comm y x]
  zero := by
    rintro ⟨b,x⟩ i j
    cases b <;> cases i <;> cases j <;> simp [weigh,back,h.zero]
  full := by
    rintro ⟨b,x⟩ ⟨e,y⟩ ne i j
    have k (u : (!b) = e) : y+x ≠ 0 := by
      intro eq
      exact ne (Prod.ext u (eq_neg_of_add_eq_zero_left eq).symm)
    cases b <;> cases i <;> cases e <;> cases j <;>
      simp only [weigh,back] <;>
      first
      | exact h.cSign _
      | exact neg_sign (h.cSign _)
      | exact h.dSign _
      | exact neg_sign (h.dSign _)
      | exact h.aSign _ (k rfl)
      | exact h.aSign _ (neg_ne_zero.mpr (k rfl))
      | exact neg_sign (h.aSign _ (neg_ne_zero.mpr (k rfl)))
  diag := by
    rintro ⟨b,x⟩ i
    cases b
    · rcases h.dSign 0 with s|s <;> cases i <;> simp [weigh,s]
    · rcases h.cSign (-x + -x) with s|s <;> cases i <;> simp [weigh,back,s]
  orth := h.orth

theorem exact_value (h : Triple a c d) (hp : 0 < Fintype.card G) :
    IsBookRamsey (2 * Fintype.card G - 1) (2 * Fintype.card G + 1)
      (8 * Fintype.card G + 1) := by
  have e := h.twin.exact_value (n := 2 * Fintype.card G + 1) (by omega)
    (by rw [Fintype.card_prod,Fintype.card_bool]) (by omega) (by omega)
  rwa [show 2*Fintype.card G+1-2 = 2*Fintype.card G-1 by omega,
    show 4*(2*Fintype.card G+1)-3 = 8*Fintype.card G+1 by omega] at e

end Triple
end Triple

end Book.Propus

/-!
# A gap of two at n = 267

The abelian group is Z/133Z. A set bit denotes a negative sign.
In the first word only, the entry at index zero is replaced by zero.
The periodic correlation equality and all entry conditions are
checked by kernel reduction on Fin 133.
-/
namespace Book.Propus.Case267

private def signWord (w : ℕ) (i : Fin 133) : ℤ :=
  if w.testBit i.val then -1 else 1

def a (i : Fin 133) : ℤ :=
  if i = 0 then 0 else signWord 0x175762530f4f72c7f8052c4303cd664544 i

def c : Fin 133 → ℤ := signWord 0x1797b378ca5622bc2a9c371ffff888bf8c

def d : Fin 133 → ℤ := signWord 0x1b68a71634a819b06d8366054b1a3945b6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem checked : Triple a c d := by
  constructor
  · rfl
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel

end Book.Propus.Case267

namespace Book

theorem value_265_267 : IsBookRamsey 265 267 1065 := by
  have h := Propus.Case267.checked.exact_value (by simp)
  simpa only [Fintype.card_fin] using h

end Book

#print Book.Contains
#print Book.Forces
#print Book.IsBookRamsey
#check Book.gap_two_upper
#print axioms Book.gap_two_upper
#check Book.Propus.Triple.exact_value
#print axioms Book.Propus.Triple.exact_value
#check Book.Propus.Case267.checked
#print axioms Book.Propus.Case267.checked
#check Book.value_265_267
#print axioms Book.value_265_267
