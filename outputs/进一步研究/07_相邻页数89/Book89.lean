import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Ramsey number of books with 88 and 89 pages is 355

This file depends only on Mathlib. It verifies two triples of ternary
functions and their autocorrelations, constructs a marked symmetric
Hadamard matrix of order 356, and derives the lower bound by deleting
the two marked rows and columns. The upper bound follows by counting
pages and using the parity of the degree sum.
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

/-! The classical upper bound for R(B_(n-1), B_n), by parity. -/

namespace Book
open Finset

private theorem handshake {N : ℕ} {K : Fin N → Fin N → ℤ}
    (hv : Valid K) (hz : ∀ i, K i i = 0) :
    ∃ m : ℤ, (∑ i, ∑ j, if K i j = 1 then (1 : ℤ) else 0) = 2 * m := by
  let e : Fin N → Fin N → ℤ := fun i j => if i < j ∧ K i j = 1 then 1 else 0
  have h (i j : Fin N) : (if K i j = 1 then (1 : ℤ) else 0) = e i j + e j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [e, hij, not_lt.mpr hij.le]
    · subst j
      simp [e, hz]
    · simp [e, hij, not_lt.mpr hij.le, hv.1 i j]
  refine ⟨∑ i, ∑ j, e i j, ?_⟩
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun i j => e j i), two_mul]

/-- The bound of Rousseau and Sheehan for consecutive book sizes. -/
theorem consecutive_upper (n : ℕ) (hn : 1 ≤ n) : Forces (4 * n - 1) (n - 1) n := by
  by_contra hf
  obtain ⟨K, h⟩ := extremal_of_failure (by omega) (by omega) (by omega) hf
  have each (i : Fin (4 * n - 1)) :
      (∑ j, if K i j = 1 then (1 : ℤ) else 0) = 2 * (n : ℤ) - 1 := by
    have hd := degree_eq h.valid h.diag i
    rw [h.rows, Fintype.card_fin] at hd
    omega
  obtain ⟨m, hm⟩ := handshake h.valid h.diag
  simp_rw [each] at hm
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega)] at hm
  push_cast at hm
  have hx : 2 * m = 2 * (4 * (n : ℤ)^2 - 3 * n) + 1 := by
    rw [← hm]
    ring
  omega

end Book

namespace Book.Barrier
variable {I : Type} [Fintype I]

structure Signed (H : I → I → ℤ) : Prop where
  symm : ∀ i j, H i j = H j i
  sign : ∀ i j, Sign (H i j)

structure Hadamard (H : I → I → ℤ) : Prop extends Signed H where
  orth : ∀ i j, i ≠ j → dot H i j = 0

end Book.Barrier

namespace Book.MarkedHadamard
open Finset Barrier

variable {T : Type} [Fintype T]

abbrev Index (T : Type) := Option (Option T)
def old (x : T) : Index T := some (some x)

/-- The first marked position is `none` and the second is `some none`. -/
structure Marked (H : Index T → Index T → ℤ) : Prop extends Hadamard H where
  corner : H none none = -1
  link : H none (some none) = -1
  mark : ∀ x, H (old x) (old x) = H (old x) none * H (old x) (some none)

/-- Restrict to the old indices and switch by the first column. -/
def core (H : Index T → Index T → ℤ) (i j : T) :=
  H (old i) none * H (old i) (old j) * H (old j) none

private theorem sq {x : ℤ} (hx : Sign x) : x*x = 1 := by
  rcases hx with rfl | rfl <;> decide

private theorem sign_prod {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> unfold Sign <;> decide

section Core
variable {H : Index T → Index T → ℤ} (h : Hadamard H)
include h

theorem diagonal (i : T) : core H i i = H (old i) (old i) := by
  unfold core
  rw [mul_comm _ (H (old i) (old i)), mul_assoc, sq (h.sign _ _), mul_one]

theorem raw_rows (i : T) : row (core H) i =
    -H none none - H none (some none) * (H (old i) none * H (old i) (some none)) := by
  have a := h.orth (old i) none (by simp [old])
  unfold dot at a
  rw [Fintype.sum_option, Fintype.sum_option] at a
  have eq : (∑ k, H (old i) (old k) * H (old k) none) =
      -(H (old i) none * H none none) - H (old i) (some none) * H none (some none) := by
    change H (old i) none * H none none + (H (old i) (some none) * H none (some none) +
      ∑ k, H (old i) (old k) * H none (old k)) = 0 at a
    simp_rw [h.symm none (old _)] at a
    omega
  unfold row core
  simp only [mul_assoc, ← mul_sum]
  rw [eq]
  rcases h.sign (old i) none with e | e <;> rw [e] <;> ring

theorem raw_products (i j : T) (e : i ≠ j) :
    dot (core H) i j = -1 - (H (old i) none * H (old i) (some none)) *
      (H (old j) none * H (old j) (some none)) := by
  have a := h.orth (old i) (old j) (by simpa [old] using e)
  unfold dot at a
  rw [Fintype.sum_option, Fintype.sum_option] at a
  have eq : (∑ k, H (old i) (old k) * H (old j) (old k)) =
      -(H (old i) none * H (old j) none) - H (old i) (some none) * H (old j) (some none) := by
    change H (old i) none * H (old j) none +
      (H (old i) (some none) * H (old j) (some none) +
        ∑ k, H (old i) (old k) * H (old j) (old k)) = 0 at a
    omega
  have step (k : T) : core H i k * core H j k =
      H (old i) none * H (old j) none * (H (old i) (old k) * H (old j) (old k)) := by
    unfold core
    rcases h.sign (old k) none with z | z <;> rw [z] <;> ring
  unfold dot
  simp_rw [step]
  rw [← mul_sum, eq]
  rcases h.sign (old i) none with z | z <;> rcases h.sign (old j) none with w | w <;>
    rw [z,w] <;> ring

theorem core_signed : Signed (core H) := by
  constructor
  · intro i j
    unfold core
    rw [h.symm (old i) (old j)]
    ring
  · intro i j
    exact sign_prod (sign_prod (h.sign _ _) (h.sign _ _)) (h.sign _ _)

end Core

/-- Delete the two marks and switch the signs using the first column.
The diagonal can be left in place in the four-pages identity. -/
theorem solve {H : Index T → Index T → ℤ} (h : Marked H)
    {n : ℕ} (size : Fintype.card T + 2 = 4*n) : IsBookRamsey (n-1) n (4*n-1) := by
  classical
  have s := core_signed h.toHadamard
  have v : Valid (core H) := ⟨s.symm,fun x y _ => s.sign x y⟩
  have rows (i : T) : row (core H) i = 1 + core H i i := by
    rw [raw_rows h.toHadamard,h.corner,h.link,diagonal h.toHadamard,h.mark]
    ring
  have gram (i j : T) (ne : i ≠ j) :
      dot (core H) i j = -1 - core H i i * core H j j := by
    rw [raw_products h.toHadamard i j ne,diagonal h.toHadamard,
      diagonal h.toHadamard,h.mark,h.mark]
  refine ⟨consecutive_upper n (by omega),fun m hm => ?_⟩
  apply witness v _ _ (by omega)
  all_goals
    intro i j ne col
    have z := four_pages v ne col
    rw [rows,rows,gram i j ne] at z
    rcases s.sign i i with u|u <;> rcases s.sign j j with w|w <;>
      rw [u,w] at z <;> omega

end Book.MarkedHadamard

namespace Book.Propus
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G]
/-- Periodic cross correlation, with additive notation for the index group. -/
def corr (f g : G → ℤ) (t : G) : ℤ := ∑ z, f z * g (z + t)

def back (f : G → ℤ) (t : G) : ℤ := f (-t)

end Book.Propus

namespace Book.MarkedHadamard
open Finset Barrier

namespace FullPropus

section Positions
variable {X : Type} [Fintype X] {H : X → X → ℤ}

private abbrev Rest (a b : X) := {x : X // x ≠ a ∧ x ≠ b}

private def put (a b : X) : Index (Rest a b) → X
  | none => a
  | some none => b
  | some (some i) => i.val

omit [Fintype X] in
private theorem bijective {a b : X} (h : a ≠ b) : Function.Bijective (put a b) := by
  constructor
  · rintro (_ | (_ | i)) (_ | (_ | j)) eq <;> simp only [put] at eq
    · rfl
    · exact (h eq).elim
    · exact (j.property.1 eq.symm).elim
    · exact (h eq.symm).elim
    · rfl
    · exact (j.property.2 eq.symm).elim
    · exact (i.property.1 eq).elim
    · exact (i.property.2 eq).elim
    · rw [Subtype.ext eq]
  · intro x
    by_cases e : x = a
    · exact ⟨none,e.symm⟩
    by_cases f : x = b
    · exact ⟨some none,f.symm⟩
    exact ⟨some (some ⟨x,e,f⟩),rfl⟩

theorem from_positions (h : Hadamard H) {a b : X} (ne : a ≠ b)
    (aa : H a a = -1) (ab : H a b = -1)
    (mark : ∀ x, x ≠ a → x ≠ b → H x x = H x a * H x b) :
    ∀ n : ℕ, Fintype.card X = 4*n → IsBookRamsey (n-1) n (4*n-1) := by
  intro n order
  classical
  let e := Equiv.ofBijective _ (bijective ne)
  have hh : Marked (fun i j => H (e i) (e j)) := by
    refine ⟨⟨⟨fun _ _ => h.symm _ _,fun _ _ => h.sign _ _⟩,?_⟩,aa,ab,?_⟩
    · intro i j ij
      exact (e.sum_comp (fun k => H (e i) k * H (e j) k)).trans
        (h.orth _ _ (e.injective.ne ij))
    · intro x
      exact mark x.val x.property.1 x.property.2
  have card := Fintype.card_congr e
  change Fintype.card (Option (Option (Rest a b))) = Fintype.card X at card
  rw [Fintype.card_option,Fintype.card_option] at card
  exact solve hh (by omega)
end Positions
end FullPropus
end Book.MarkedHadamard

namespace Book.Amicable
open Finset Barrier

variable {T : Type} [Fintype T]

/-- Inner product of a row from each of two matrices. -/
def gram (A B : T → T → ℤ) (i j : T) : ℤ := ∑ k, A i k * B j k

theorem prod_sign {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

theorem neg_sign {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> unfold Sign <;> decide

theorem square_sign {a : ℤ} (ha : Sign a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

/-- Exactly one of the entries is nonzero, and that entry is a sign. -/
def Separate (x y : ℤ) : Prop := (Sign x ∧ y = 0) ∨ (x = 0 ∧ Sign y)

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

end Book.Amicable

namespace Book.Kiyasu
open Finset Amicable

abbrev L := Fin 4
abbrev Block := L → L → ℤ
def unit {T : Type} [DecidableEq T] (x y : T) : ℤ := if x = y then 1 else 0

private def four {α : Type} (a b c d : α) (i : L) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def B : Block := four
  (four (-1) (-1) (-1) (-1)) (four (-1) 1 (-1) 1)
  (four (-1) (-1) 1 1) (four (-1) 1 1 (-1))
def C : Block := four
  (four (-1) 1 (-1) (-1)) (four (-1) 1 1 1)
  (four (-1) (-1) 1 (-1)) (four 1 1 1 (-1))
def P : Block := four
  (four 1 0 0 0) (four 0 0 0 (-1))
  (four 0 0 (-1) 0) (four 0 (-1) 0 0)
def Q : Block := four
  (four 0 (-1) 0 (-1)) (four 1 0 1 0)
  (four 0 (-1) 0 1) (four 1 0 (-1) 0)
def R : Block := four
  (four 0 (-1) 0 1) (four (-1) 0 1 0)
  (four 0 1 0 1) (four 1 0 1 0)
def D : Block := four
  (four 1 0 0 0) (four 0 0 0 1)
  (four 0 0 (-1) 0) (four 0 1 0 0)
def E : Block := four
  (four 0 0 1 0) (four 0 1 0 0)
  (four 1 0 0 0) (four 0 0 0 (-1))

theorem Bsym : ∀ i j, B i j = B j i := by decide +kernel
theorem Bsign : ∀ i j, Sign (B i j) := by unfold Sign; decide +kernel
theorem Csign : ∀ i j, Sign (C i j) := by unfold Sign; decide +kernel
theorem Bprod : ∀ i j, dot B i j = 4 * unit i j := by decide +kernel
theorem Cprod : ∀ i j, dot C i j = 4 * unit i j := by decide +kernel
theorem Ctprod : ∀ i j, (∑ k, C k i * C k j) = 4 * unit i j := by decide +kernel
theorem border : ∀ i j, (∑ k, B i k * C k j) + 2 * gram C P i j = 0 := by decide +kernel
theorem corner : ∀ i : L, i ≠ 0 → i ≠ 2 → B i i = B i 0 * B i 2 := by decide +kernel
theorem marks : ∀ i, P i i + (R i i - E i i) = C 0 i * C 2 i := by decide +kernel

abbrev Index (T : Type) := L ⊕ ((T × L) × Bool)

end Book.Kiyasu

/-!
# Two ternary arrays in the four-coordinate marked frame

For each of the two arrays the three input words have coefficients
in {0,1,-1}. Two words are even. The third occurs twice in each
row, with the argument reversed on odd coordinates. Its autocorrelation
therefore has coefficient two, without an evenness requirement.
-/

namespace Book.Kiyasu.Ternary
open Finset Amicable Propus

/-- The second and fourth coordinates use the reversed third word. -/
def left (i : L) : Bool := i == 0 || i == 2

def X (v : Bool) : Block := if v then D else P
def Y (v : Bool) : Block := if v then E else fun i j => if left i then E i j else -E i j
def Z (v : Bool) : Block := if v then R else fun i j => if left i then Q i j else -Q i j

private theorem symmetric : ∀ v i j,
    X v i j = X v j i ∧ Y v i j = Y v j i ∧ Z v i j = Z v j i ∧
      (left i = left j → Z v i j = 0) := by decide +kernel

private theorem products : ∀ v i j,
    gram (X v) (X v) i j = unit i j ∧
    gram (Y v) (Y v) i j = unit i j ∧
    gram (Z v) (Z v) i j = 2 * unit i j ∧
    gram (Y v) (X v) i j = -gram (X v) (Y v) i j ∧
    gram (Z v) (X v) i j = -gram (X v) (Z v) i j ∧
    gram (Z v) (Y v) i j = -gram (Y v) (Z v) i j ∧
    (left i = left j → gram (X v) (Z v) i j = 0 ∧ gram (Y v) (Z v) i j = 0) := by
  decide +kernel

private theorem disjoint : ∀ i j,
    (Sign (P i j) ∧ Sign (D i j) ∧ Y false i j = 0 ∧ E i j = 0 ∧
      Z false i j = 0 ∧ R i j = 0) ∨
    (P i j = 0 ∧ D i j = 0 ∧ Sign (Y false i j) ∧ Sign (E i j) ∧
      Z false i j = 0 ∧ R i j = 0) ∨
    (P i j = 0 ∧ D i j = 0 ∧ Y false i j = 0 ∧ E i j = 0 ∧
      Sign (Z false i j) ∧ Sign (R i j)) := by
  unfold Sign
  decide +kernel

private theorem diag : ∀ i, D i i = P i i ∧ Y false i i = -E i i ∧
    Z false i i = 0 ∧ R i i = 0 := by decide +kernel

variable {G : Type} [AddCommGroup G]

def turn (i : L) (f : G → ℤ) : G → ℤ := if left i then f else back f

def layer (v : Bool) (a b c : G → ℤ) (x y : G × L) : ℤ :=
  a (y.1-x.1) * X v x.2 y.2 + b (y.1-x.1) * Y v x.2 y.2 +
    turn x.2 c (y.1-x.1) * Z v x.2 y.2

private theorem reverse (i j : L) (c : G → ℤ) (h : left i ≠ left j) :
    turn i c = back (turn j c) := by
  funext t
  cases hi : left i <;> cases hj : left j <;> simp [turn,back,hi,hj] at h ⊢

variable {a b c d e f : G → ℤ}

theorem layer_symm (v : Bool) (ha : back a = a) (hb : back b = b)
    (x y : G × L) : layer v a b c x y = layer v a b c y x := by
  have eq (g : G → ℤ) (h : back g = g) : g (y.1-x.1) = g (x.1-y.1) := by
    have r := congrFun h (x.1-y.1)
    simpa [back] using r
  obtain ⟨hx,hy,hz,w⟩ := symmetric v x.2 y.2
  rw [layer,layer,eq a ha,eq b hb,hx,hy,← hz]
  by_cases t : left x.2 = left y.2
  · rw [w t]
    simp
  simp [reverse x.2 y.2 c t,back]

private theorem sign_times {x y : ℤ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> unfold Sign <;> decide

private theorem mul_sep {x y r s : ℤ} (h : Separate x y) (u : Sign r) (v : Sign s) :
    Separate (x*r) (y*s) := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨sign_times a u,by rw [b,zero_mul]⟩
  · exact Or.inr ⟨by rw [a,zero_mul],sign_times b v⟩

theorem layer_sep (ha : ∀ z, Separate (a z) (d z))
    (hb : ∀ z, Separate (b z) (e z)) (hc : ∀ z, Separate (c z) (f z))
    (x y : G × L) :
    Separate (layer false a b c x y) (layer true d e f x y) := by
  let t := y.1 - x.1
  have h : Separate (turn x.2 c t) (turn x.2 f t) := by
    unfold turn
    split
    · exact hc t
    · exact hc (-t)
  have simplify : ∀ i j, X false i j = P i j ∧ X true i j = D i j ∧
      Y true i j = E i j ∧ Z true i j = R i j := fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨p,q,r,s⟩ := simplify x.2 y.2
  simp only [layer,p,q,r,s]
  rcases disjoint x.2 y.2 with ⟨u,v,w,g,k,l⟩ | ⟨u,v,w,g,k,l⟩ | ⟨u,v,w,g,k,l⟩
  · simpa only [w,g,k,l,mul_zero,add_zero] using mul_sep (ha t) u v
  · simpa only [u,v,k,l,mul_zero,add_zero,zero_add] using mul_sep (hb t) w g
  · simpa only [u,v,w,g,mul_zero,zero_add] using mul_sep h k l

theorem layer_diag (ha : a 0 + d 0 = 1) (hb : b 0 - e 0 = 1) (x : G) (i : L) :
    layer false a b c (x,i) (x,i) + layer true d e f (x,i) (x,i) =
      C 0 i * C 2 i := by
  obtain ⟨g,h,r,s⟩ := diag i
  simp only [layer,sub_self]
  change a 0 * P i i + b 0 * Y false i i + turn i c 0 * Z false i i +
    (d 0 * D i i + e 0 * E i i + turn i f 0 * R i i) = _
  rw [← marks i,g,h,r,s]
  linear_combination P i i * ha - E i i * hb

variable [Fintype G]

theorem layer_rows (ha : ∑ z, a z = 1) (hb : ∑ z, b z = 0)
    (hc : ∑ z, c z = 0) (x : G) (i j : L) :
    (∑ y, layer false a b c (x,i) (y,j)) = P i j := by
  have ht : ∑ z, turn i c z = 0 := by
    unfold turn
    split
    · exact hc
    · exact (Equiv.sum_comp (Equiv.neg G) c).trans hc
  have r (g : G → ℤ) : (∑ z, g (z-x)) = ∑ z, g z := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-x)) g
  simp only [layer,sum_add_distrib,← sum_mul,r,ha,hb,ht,one_mul,zero_mul,add_zero]
  rfl

private theorem revcorr (g h : G → ℤ) (t : G) :
    corr (back g) (back h) t = corr h g t := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.neg G) (fun z => back g z * back h (z+t))]
  rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun z => h z * g (z+t))]
  apply sum_congr rfl
  intro z _
  change g (- -z) * h (-(-z+t)) = h (z + -t) * g (z + -t + t)
  rw [neg_neg,show -(-z+t) = z + -t by abel,show z + -t + t = z by abel,mul_comm]

private theorem shift (g h : G → ℤ) (x y : G) :
    (∑ z, g (z-x) * h (z-y)) = corr g h (x-y) := by
  rw [corr,← Equiv.sum_comp (Equiv.addRight (-x)) (fun z => g z * h (z+(x-y)))]
  apply sum_congr rfl
  intro z _
  change g (z-x) * h (z-y) = g (z + -x) * h (z + -x + (x-y))
  rw [show z + -x + (x-y) = z-y by abel,sub_eq_add_neg z x]

set_option maxHeartbeats 900000 in
private theorem expand (v : Bool) (x y : G) (i j : L) :
    gram (layer v a b c) (layer v a b c) (x,i) (y,j) =
      corr a a (x-y) * gram (X v) (X v) i j +
      corr b b (x-y) * gram (Y v) (Y v) i j +
      corr (turn i c) (turn j c) (x-y) * gram (Z v) (Z v) i j +
      corr a b (x-y) * gram (X v) (Y v) i j +
      corr b a (x-y) * gram (Y v) (X v) i j +
      corr a (turn j c) (x-y) * gram (X v) (Z v) i j +
      corr (turn i c) a (x-y) * gram (Z v) (X v) i j +
      corr b (turn j c) (x-y) * gram (Y v) (Z v) i j +
      corr (turn i c) b (x-y) * gram (Z v) (Y v) i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [← shift, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp only [gram,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [layer]
  ring

theorem layer_gram (v : Bool) (ha : back a = a) (hb : back b = b)
    (x y : G) (i j : L) :
    gram (layer v a b c) (layer v a b c) (x,i) (y,j) =
      (corr a a (x-y) + corr b b (x-y) + 2 * corr c c (x-y)) * unit i j := by
  obtain ⟨hx,hy,hz,hyx,hzx,hzy,s⟩ := products v i j
  have ab : corr b a (x-y) = corr a b (x-y) := by
    simpa only [ha,hb] using (revcorr a b (x-y)).symm
  have same : corr (turn i c) (turn j c) (x-y) * (2 * unit i j) =
      corr c c (x-y) * (2 * unit i j) := by
    by_cases h : i = j
    · subst j
      unfold turn
      split
      · rfl
      · rw [revcorr]
    simp [unit,h]
  rw [expand,hx,hy,hz,hyx,hzx,hzy,ab,same]
  by_cases h : left i = left j
  · rw [(s h).1,(s h).2]
    ring
  have eq (g : G → ℤ) (hg : back g = g) :
      corr (turn i c) g (x-y) = corr g (turn j c) (x-y) := by
    rw [reverse i j c h]
    simpa only [hg] using revcorr (turn j c) g (x-y)
  rw [eq a ha,eq b hb]
  ring

end Book.Kiyasu.Ternary

namespace Book.Kiyasu
open Finset Amicable Barrier MarkedHadamard

variable {G : Type} [Fintype G] [DecidableEq G]

structure Pair (U V : G × L → G × L → ℤ) : Prop where
  us : ∀ x y, U x y = U y x
  vs : ∀ x y, V x y = V y x
  sep : ∀ x y, Separate (U x y) (V x y)
  rows : ∀ x i j, (∑ z, U (x,i) (z,j)) = P i j
  diag : ∀ x i, U (x,i) (x,i) + V (x,i) (x,i) = C 0 i * C 2 i
  weightU : ∀ x y i j, gram U U (x,i) (y,j) =
    ((2*(Fintype.card G : ℤ)+1) * unit x y - 2) * unit i j
  weightV : ∀ x y i j, gram V V (x,i) (y,j) =
    (2*(Fintype.card G : ℤ)+1) * unit x y * unit i j

namespace Pair
variable {U V : G × L → G × L → ℤ}

def matrix (U V : G × L → G × L → ℤ) : Index G → Index G → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine U V x y

private theorem signed (h : Pair U V) :
    Signed (matrix U V) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,h.us x.1 y.1,h.vs x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases h.sep x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

omit [DecidableEq G] in
private theorem top (U V : G × L → G × L → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix U V) (.inl i) (.inl j) = 0 := by
  have rb : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have rc : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,rb,Fintype.sum_bool,sum_add_distrib,rc,sum_const_zero,zero_add]

private theorem mixed (h : Pair U V)
    (i j : L) (x : G) (r : Bool) :
    dot (matrix U V) (.inl i) (.inr ((x,j),r)) = 0 := by
  have pair (z : G) (k : L) :
      (∑ s, C i k * combine U V ((x,j),r) ((z,k),s)) =
        2 * (C i k * U (x,j) (z,k)) := by
    cases r <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, U (x,j) (z,k)) = P j k :=
    h.rows x j k
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset G))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : Pair U V)
    (x y : G) (i j : L) (r s : Bool)
    (ne : ((x,i),r) ≠ ((y,j),s)) :
    dot (matrix U V) (.inr ((x,i),r)) (.inr ((y,j),s)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine U V)
    (combine U V) ((x,i),r) ((y,j),s) = 0
  rw [Ctprod,combine_gram,h.weightU,h.weightV]
  by_cases e : x = y
  · subst y
    by_cases f : i = j
    · subst j
      have g : r ≠ s := fun t => ne (by rw [t])
      simp only [unit, ↓reduceIte,ite_eq_right g]
      ring
    simp [unit,f]
  simp only [unit,ite_eq_right e]
  ring

theorem hadamard (h : Pair U V) :
    Hadamard (matrix U V) := by
  refine ⟨signed h,?_⟩
  rintro (i | ⟨⟨x,i⟩,r⟩) (j | ⟨⟨y,j⟩,s⟩) ne
  · exact top U V i j (fun e => ne (by rw [e]))
  · exact mixed h i j y s
  · refine Eq.trans ?_ (mixed h j i x r)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h x y i j r s (fun e => ne (by rw [e]))

theorem marked (h : Pair U V) (x : Index G)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix U V x x = matrix U V x (.inl 0) * matrix U V x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,r⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa only [matrix,combine,↓reduceIte] using
      h.diag x i

theorem consecutive (h : Pair U V)
    {n : ℕ} (size : 2*Fintype.card G+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  apply FullPropus.from_positions (hadamard h) (a := .inl 0) (b := .inl 2)
    (by simp) rfl rfl (marked h) n
  simp only [Index,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

end Pair
end Book.Kiyasu

namespace Book.Kiyasu.Ternary
open Finset Amicable Propus

structure DoubleCover (G W : Type) [AddCommGroup G] [AddCommGroup W] where
  enum : G × Bool ≃ W
  proj : W →+ G
  jump : W
  down : ∀ x, proj (enum (x,false)) = x
  shift : ∀ x, enum (x,true) = enum (x,false) + jump

variable {G W : Type} [AddCommGroup G] [AddCommGroup W]

def restrict (q : DoubleCover G W) (d e f : W → ℤ) (x y : G × L) : ℤ :=
  layer true d e f (q.enum (x.1,false),x.2) (q.enum (y.1,false),y.2)

private theorem pull (q : DoubleCover G W) (a b c : G → ℤ) (x y : G) (i j : L) :
    layer false (a ∘ q.proj) (b ∘ q.proj) (c ∘ q.proj)
      (q.enum (x,false),i) (q.enum (y,false),j) =
    layer false a b c (x,i) (y,j) := by
  cases r : left i <;> simp [layer,turn,back,r,q.down]

private theorem anti {q : DoubleCover G W} {d e f : W → ℤ}
    (hd : ∀ t, d (t+q.jump) = -d t) (he : ∀ t, e (t+q.jump) = -e t)
    (hf : ∀ t, f (t+q.jump) = -f t) (x z : G) (i k : L) :
    layer true d e f (q.enum (x,false),i) (q.enum (z,true),k) =
      -restrict q d e f (x,i) (z,k) := by
  have r (t : W) : turn i f (t+q.jump) = -turn i f t := by
    unfold turn
    split
    · exact hf t
    · have v := hf (-(t+q.jump))
      rw [show -(t+q.jump)+q.jump = -t by abel] at v
      unfold back
      omega
  rw [restrict]
  simp only [layer,q.shift,show q.enum (z,false)+q.jump-q.enum (x,false) =
    q.enum (z,false)-q.enum (x,false)+q.jump by abel,hd,he,r]
  ring

variable [Fintype G] [Fintype W] [DecidableEq G] [DecidableEq W]

structure Twisted (q : DoubleCover G W) (a b c : G → ℤ) (d e f : W → ℤ) : Prop where
  ad : ∀ z, Separate (a (q.proj z)) (d z)
  be : ∀ z, Separate (b (q.proj z)) (e z)
  cf : ∀ z, Separate (c (q.proj z)) (f z)
  aeven : back a = a
  beven : back b = b
  deven : back d = d
  eeven : back e = e
  dshift : ∀ t, d (t+q.jump) = -d t
  eshift : ∀ t, e (t+q.jump) = -e t
  fshift : ∀ t, f (t+q.jump) = -f t
  az : a 0 + d 0 = 1
  bz : b 0 - e 0 = 1
  ar : ∑ z, a z = 1
  br : ∑ z, b z = 0
  cr : ∑ z, c z = 0
  weightU : ∀ t, corr a a t + corr b b t + 2*corr c c t =
    (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2
  weightV : ∀ t, t = 0 ∨ q.proj t ≠ 0 →
    corr d d t + corr e e t + 2*corr f f t =
      2*((2*(Fintype.card G : ℤ)+1)*unit t 0)

namespace Twisted
variable {q : DoubleCover G W} {a b c : G → ℤ} {d e f : W → ℤ}

private theorem double_gram (h : Twisted q a b c d e f) (x y : G) (i j : L) :
    gram (layer true d e f) (layer true d e f)
      (q.enum (x,false),i) (q.enum (y,false),j) =
      2 * gram (restrict q d e f) (restrict q d e f) (x,i) (y,j) := by
  let g (z : W) := ∑ k,
      layer true d e f (q.enum (x,false),i) (z,k) *
      layer true d e f (q.enum (y,false),j) (z,k)
  rw [gram,gram,Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ z, g z) = _
  rw [← Equiv.sum_comp q.enum g,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [g,Fintype.sum_bool,anti h.dshift h.eshift h.fshift,neg_mul_neg]
  rw [two_mul]
  rfl

private theorem restricted_gram (h : Twisted q a b c d e f) (x y : G) (i j : L) :
    gram (restrict q d e f) (restrict q d e f) (x,i) (y,j) =
      (2*(Fintype.card G : ℤ)+1)*unit x y*unit i j := by
  have rank : q.enum (x,false) - q.enum (y,false) = 0 ↔ x = y := by
    rw [sub_eq_zero,q.enum.injective.eq_iff]
    simp
  have cond : q.enum (x,false) - q.enum (y,false) = 0 ∨
      q.proj (q.enum (x,false) - q.enum (y,false)) ≠ 0 := by
    rw [rank,map_sub,q.down,q.down,Ne,sub_eq_zero]
    exact em _
  have p := h.double_gram x y i j
  rw [layer_gram true h.deven h.eeven,h.weightV _ cond,
      show unit (q.enum (x,false) - q.enum (y,false)) 0 = unit x y by simp [unit,rank]] at p
  rw [mul_assoc 2 _ (unit i j)] at p
  omega

theorem pair (h : Twisted q a b c d e f) :
    Pair (layer false a b c) (restrict q d e f) := by
  refine ⟨layer_symm false h.aeven h.beven,?_,?_,layer_rows h.ar h.br h.cr,?_,?_,
    h.restricted_gram⟩
  · intro x y
    exact layer_symm true h.deven h.eeven _ _
  · rintro ⟨x,i⟩ ⟨y,j⟩
    rw [← pull q a b c x y i j]
    exact layer_sep (a := a ∘ q.proj) (b := b ∘ q.proj) (c := c ∘ q.proj)
      h.ad h.be h.cf _ _
  · intro x i
    rw [← pull q a b c x x i i]
    exact layer_diag (a := a ∘ q.proj) (b := b ∘ q.proj) (c := c ∘ q.proj)
      (d := d) (e := e) (f := f) (by simpa using h.az) (by simpa using h.bz) _ _
  · intro x y i j
    rw [layer_gram false h.aeven h.beven,h.weightU]
    simp [unit,sub_eq_zero]

end Twisted
end Book.Kiyasu.Ternary

/-!
# Consecutive books at 89 pages

The two layers use C₂ × C₂ × C₁₁ and C₄ × C₂ × C₁₁. In the
second group, increasing the first coordinate by two reverses the
sign. The six support pairs are stored at indices 11*(2*i+j)+k.
-/

namespace Book.Kiyasu.Ternary.Case89
open Amicable Propus

abbrev G := Fin 2 × Fin 2 × Fin 11
abbrev W := Fin 4 × Fin 2 × Fin 11

private def low (z : W) : G :=
  (⟨z.1.val % 2,Nat.mod_lt _ (by decide)⟩,z.2)
private def up (x : G × Bool) : W :=
  (⟨x.1.1.val + if x.2 then 2 else 0, by split <;> omega⟩,x.1.2)
private def splitAt (z : W) : G × Bool := (low z,decide (2 ≤ z.1.val))

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

def cover : DoubleCover G W where
  enum := {
    toFun := up
    invFun := splitAt
    left_inv := by unfold Function.LeftInverse; decide +kernel
    right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel }
  proj := {
    toFun := low
    map_zero' := rfl
    map_add' := by decide +kernel }
  jump := (2,0,0)
  down := by decide +kernel
  shift := by decide +kernel

private def word (p n : ℕ) (t : G) : ℤ :=
  let k := 11*(2*t.1.val+t.2.1.val)+t.2.2.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

private def signedWord (p n : ℕ) (z : W) : ℤ :=
  if z.1.val < 2 then word p n (low z) else -word p n (low z)

def a := word 0x21024231168 0xc342c48800
def b := word 0x2245b6801 0xc100a49264
def c := word 0x300144008a3 0x6c02848208
def d := signedWord 0xc2009102091 0x10c90084606
def e := signedWord 0x5141300059a 0xa28c8000000
def f := signedWord 0xc83c1094514 0x1028323040

private def energyU (t : G) : Prop :=
  corr a a t + corr b b t + 2*corr c c t = (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2

private def energyV (t : W) : Prop :=
  t = 0 ∨ cover.proj t ≠ 0 →
    corr d d t + corr e e t + 2*corr f f t = 2*((2*(Fintype.card G : ℤ)+1)*unit t 0)

private theorem u00 : ∀ k, energyU (0,0,k) := by unfold energyU; decide +kernel
private theorem u01 : ∀ k, energyU (0,1,k) := by unfold energyU; decide +kernel
private theorem u10 : ∀ k, energyU (1,0,k) := by unfold energyU; decide +kernel
private theorem u11 : ∀ k, energyU (1,1,k) := by unfold energyU; decide +kernel
private theorem v00 : ∀ k, energyV (0,0,k) := by unfold energyV; decide +kernel
private theorem v01 : ∀ k, energyV (0,1,k) := by unfold energyV; decide +kernel
private theorem v10 : ∀ k, energyV (1,0,k) := by unfold energyV; decide +kernel
private theorem v11 : ∀ k, energyV (1,1,k) := by unfold energyV; decide +kernel
private theorem v20 : ∀ k, energyV (2,0,k) := by unfold energyV; decide +kernel
private theorem v21 : ∀ k, energyV (2,1,k) := by unfold energyV; decide +kernel
private theorem v30 : ∀ k, energyV (3,0,k) := by unfold energyV; decide +kernel
private theorem v31 : ∀ k, energyV (3,1,k) := by unfold energyV; decide +kernel

private theorem weightsU (z : G) : energyU z := by
  rcases z with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j
  · exact u00 k
  · exact u01 k
  · exact u10 k
  · exact u11 k

private theorem weightsV (z : W) : energyV z := by
  rcases z with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j
  · exact v00 k
  · exact v01 k
  · exact v10 k
  · exact v11 k
  · exact v20 k
  · exact v21 k
  · exact v30 k
  · exact v31 k

theorem checked : Twisted cover a b c d e f := by
  constructor
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact weightsU
  · exact weightsV

end Book.Kiyasu.Ternary.Case89

namespace Book

theorem value_88_89 : IsBookRamsey 88 89 355 :=
  Kiyasu.Pair.consecutive (n := 89) Kiyasu.Ternary.Case89.checked.pair
    (by simp [Kiyasu.Ternary.Case89.G])

end Book

#check Book.Contains
#check Book.Forces
#check Book.IsBookRamsey
#check Book.Kiyasu.Pair.consecutive
#check Book.value_88_89
#print axioms Book.consecutive_upper
#print axioms Book.Kiyasu.Ternary.Case89.checked
#print axioms Book.Kiyasu.Pair.hadamard
#print axioms Book.Kiyasu.Pair.consecutive
#print axioms Book.value_88_89
