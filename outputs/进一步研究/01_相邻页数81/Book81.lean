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
# The Ramsey number of books with 80 and 81 pages is 323

Standalone Lean 4 proof. The first three sections define the Ramsey
predicate and prove the classical upper bound by counting pages and
applying parity. Both bounds are formalized in this file.

The lower bound uses a marked symmetric Hadamard matrix of order 324.
Just three binary words on the abelian group (ℤ/9ℤ)² are needed. Every
sign, diagonal and correlation hypothesis is checked in the kernel.

The upper bound is due to Rousseau and Sheehan (1978). The block
construction is a propus array with a marked-column condition.
See Book.value_80_81 at the end.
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

end Book.Propus

namespace Book.MarkedHadamard
open Finset Barrier Propus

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

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

structure FullPropus (a c d : G → ℤ) : Prop where
  aSign : ∀ t, Sign (a t)
  cSign : ∀ t, Sign (c t)
  dSign : ∀ t, Sign (d t)
  even : ∀ t, d (-t) = d t
  c0 : c 0 = 1
  d0 : d 0 = -1
  diag : ∀ t, t ≠ 0 → c (-(t+t)) = c (-t) * d t
  energy : ∀ t, 2*corr a a t + corr c c t + corr d d t =
    if t = 0 then 4*(Fintype.card G : ℤ) else 0

namespace FullPropus
section Shift
omit [DecidableEq G]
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

end Shift

variable {a c d : G → ℤ} (h : FullPropus a c d)
include h

theorem orth (u v : (Bool × G) × Bool) :
    dot (weigh a c d) u v =
      if u = v then 4*(Fintype.card G : ℤ) else 0 := by
  rcases u with ⟨⟨b,x⟩,i⟩
  rcases v with ⟨⟨e,y⟩,j⟩
  have E := h.energy (y-x)
  simp only [sub_eq_zero,eq_comm (a := y) (b := x)] at E
  cases b <;> cases i <;> cases e <;> cases j <;>
    simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,weigh,mul_neg,neg_mul,neg_neg,
      sum_add_distrib,sum_neg_distrib,shift,np,revcorr,halfrev c a,halfleft c a,
      Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,and_true,
      false_and,and_false,↓reduceIte] <;> linarith

theorem hadamard : Hadamard (weigh a c d) := by
  refine ⟨⟨?_,?_⟩,fun u v ne => (h.orth u v).trans (ite_eq_right ne)⟩
  · rintro ⟨⟨b,x⟩,i⟩ ⟨⟨e,y⟩,j⟩
    have hd : d (y + -x) = d (x + -y) := by
      rw [← h.even (y + -x),show -(y + -x) = x + -y by abel]
    cases b <;> cases i <;> cases e <;> cases j <;>
      simp only [weigh,hd,add_comm y x]
  · rintro ⟨⟨b,x⟩,i⟩ ⟨⟨e,y⟩,j⟩
    have neg {z : ℤ} (hz : Sign z) : Sign (-z) := by
      rcases hz with rfl | rfl <;> unfold Sign <;> decide
    cases b <;> cases i <;> cases e <;> cases j <;>
      simp only [weigh,back] <;>
      first | exact h.aSign _ | exact h.cSign _ | exact h.dSign _
            | exact neg (h.aSign _) | exact neg (h.cSign _) | exact neg (h.dSign _)

theorem marked_product (x : (Bool × G) × Bool)
    (ne : x ≠ ((true,0),true)) (nf : x ≠ ((true,0),false)) :
    weigh a c d x x = weigh a c d x ((true,0),true) *
      weigh a c d x ((true,0),false) := by
  rcases x with ⟨⟨b,t⟩,i⟩
  cases b <;> cases i
  · simp only [weigh,add_neg_cancel,h.d0,zero_add]
    rcases h.aSign t with e | e <;> rw [e] <;> decide
  · simp only [weigh,add_neg_cancel,h.d0,zero_add,back]
    rcases h.aSign (-t) with e | e <;> rw [e] <;> decide
  · have ht : t ≠ 0 := fun z => nf (by rw [z])
    simp only [weigh,back,zero_add,h.even,h.diag t ht]
    ring
  · have ht : t ≠ 0 := fun z => ne (by rw [z])
    simp only [weigh,back,zero_add,h.even,h.diag t ht]
    ring

theorem consecutive {n : ℕ} (size : Fintype.card G = n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  apply from_positions h.hadamard (a := ((true,0),true)) (b := ((true,0),false))
    (by simp) (by simp [weigh,back,h.c0]) (by simp [weigh,h.d0]) h.marked_product n
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,size]
  ring

end FullPropus
end Book.MarkedHadamard

/-!
# A marked symmetric Hadamard matrix of order 324

The sequence group is Z/9 × Z/9. Bits are indexed by 9 x + y and
a set bit is a negative entry. The words are invariant under the map
(x,y) ↦ (x+6y,3x+4y). The proof checks all 81 lags directly.
-/

namespace Book.MarkedHadamard
namespace Case323
open Propus

abbrev G := Fin 9 × Fin 9

private def word (w : ℕ) (t : G) : ℤ :=
  if w.testBit (9*t.1.val+t.2.val) then -1 else 1

def a := word 0x1020b018d6cf1c13dbbc8
def c := word 0x16b816a84d80af41ab2b4
def d := word 0x15bd0750f7795705ad733

private def energy (x y : Fin 9) : Prop :=
  2*corr a a (x,y) + corr c c (x,y) + corr d d (x,y) =
    if (x,y) = (0 : G) then 4*(Fintype.card G : ℤ) else 0

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem row0 : ∀ y, energy 0 y := by unfold energy; decide +kernel
private theorem row1 : ∀ y, energy 1 y := by unfold energy; decide +kernel
private theorem row2 : ∀ y, energy 2 y := by unfold energy; decide +kernel
private theorem row3 : ∀ y, energy 3 y := by unfold energy; decide +kernel
private theorem row4 : ∀ y, energy 4 y := by unfold energy; decide +kernel
private theorem row5 : ∀ y, energy 5 y := by unfold energy; decide +kernel
private theorem row6 : ∀ y, energy 6 y := by unfold energy; decide +kernel
private theorem row7 : ∀ y, energy 7 y := by unfold energy; decide +kernel
private theorem row8 : ∀ y, energy 8 y := by unfold energy; decide +kernel

theorem checked : FullPropus a c d := by
  constructor
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · rintro ⟨x,y⟩
    change energy x y
    fin_cases x
    · exact row0 y
    · exact row1 y
    · exact row2 y
    · exact row3 y
    · exact row4 y
    · exact row5 y
    · exact row6 y
    · exact row7 y
    · exact row8 y

end Case323
end Book.MarkedHadamard

namespace Book
/-- The consecutive case n = 81. -/
theorem value_80_81 : IsBookRamsey 80 81 323 :=
  MarkedHadamard.Case323.checked.consecutive (n := 81)
    (by simp [MarkedHadamard.Case323.G])
end Book

/-! ## Statement and axiom audit -/
#check Book.Contains
#check Book.Forces
#check Book.IsBookRamsey
#check Book.MarkedHadamard.solve
#check Book.MarkedHadamard.Case323.checked
#check Book.MarkedHadamard.FullPropus.consecutive
#check Book.value_80_81
#print axioms Book.consecutive_upper
#print axioms Book.MarkedHadamard.solve
#print axioms Book.MarkedHadamard.Case323.checked
#print axioms Book.MarkedHadamard.FullPropus.consecutive
#print axioms Book.value_80_81
