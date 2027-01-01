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
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Ramsey number of books with 150 and 151 pages is 603

A standalone proof in Lean 4. The upper bound follows the page-counting
and parity argument of Rousseau and Sheehan. The lower bound uses a
symmetric Hadamard matrix of order 604 with two distinguished positions.
We supply the small skew conference matrix via 16 cyclic seeds, and the
other required input via a Paley conference matrix over a finite field.
Both inputs, the Yamada–Kiyasu block identities and the diagonal marking
are proved below. See Book.value_150_151 at the end.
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

namespace Book

open Finset
variable {V : Type} [Fintype V]

/-- Entrywise conditions, so no choice of vertex numbering is needed. -/
structure Conference (X : V → V → ℤ) : Prop where
  valid : Valid X
  diag : ∀ x, X x x = 0
  balanced : ∀ x, row X x = 0
  corr : ∀ x y, x ≠ y → dot X x y = -1
end Book

namespace Book
open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def paley (x y : F) : ℤ := quadraticChar F (x - y)

/-- The substitution z ↦ 1 + (x-y)/(y-z) permutes the field, with 0⁻¹ = 0.
The exceptional summand at z = y is exactly where the -1 comes from. -/
theorem paley_dot (hc : ringChar F ≠ 2) (x y : F) (h : x ≠ y) :
    dot paley x y = -1 := by
  let e : F ≃ F := (Equiv.subLeft y).trans ((Equiv.inv F).trans
    ((Equiv.mulLeft₀ (x - y) (sub_ne_zero.mpr h)).trans (Equiv.addLeft 1)))
  have summand (z : F) :
      paley x z * paley y z =
        quadraticChar F (e z) - (if y = z then (1 : ℤ) else 0) := by
    change quadraticChar F (x - z) * quadraticChar F (y - z) =
      quadraticChar F (1 + (x - y) * (y - z)⁻¹) - _
    by_cases hy : y = z
    · subst z
      simp
    have hn := sub_ne_zero.mpr hy
    have he : (x - z) * (y - z) = (y - z)^2 * (1 + (x - y) * (y - z)⁻¹) := by
      field_simp
      ring
    rw [← map_mul, he, map_mul, quadraticChar_sq_one' hn]
    simp [hy]
  unfold dot
  simp_rw [summand]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp e (quadraticChar F),
    quadraticChar_sum_zero hc]
  simp

theorem paley_conference (h : Fintype.card F % 4 = 1) :
    Conference (paley (F := F)) := by
  have hc : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  have hneg : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, paley_dot hc⟩
  · intro x y
    unfold paley
    rw [show x - y = (-1 : F) * (y - x) by ring, map_mul, hneg, one_mul]
  · intro x y hxy
    exact (quadraticChar_dichotomy (sub_ne_zero.mpr hxy)).symm
  · intro x
    simp [paley]
  · intro x
    exact ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
end Book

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

namespace Book.BipSkew
open Finset Amicable

/-- Only these four properties of a skew conference matrix are needed. -/
structure Conference {X : Type} [Fintype X] (S : X → X → ℤ) : Prop where
  diag : ∀ i, S i i = 0
  sign : ∀ i j, i ≠ j → Sign (S i j)
  skew : ∀ i j, S i j = -S j i
  orth : ∀ i j, i ≠ j → dot S i j = 0

structure Core {V : Type} [Fintype V] (D : V → V → ℤ) : Prop where
  diag : ∀ i, D i i = 0
  sign : ∀ i j, i ≠ j → Sign (D i j)
  skew : ∀ i j, D i j = -D j i
  rows : ∀ i, row D i = 0
  corr : ∀ i j, i ≠ j → dot D i j = -1

section Delete

variable {X : Type} [Fintype X] [DecidableEq X] {S : X → X → ℤ} (b : X)

abbrev Rest := ↥(univ.erase b)

def remove (S : X → X → ℤ) (x y : Rest b) : ℤ := S x b * S y b * S x y

private theorem total (f : X → ℤ) :
    ∑ x, f x = (∑ x : Rest b, f x) + f b := by
  rw [← sum_erase_add univ f (mem_univ b), ← sum_attach (univ.erase b) f]
  rfl

private theorem signB (h : Conference S) (x : Rest b) : Sign (S x b) :=
  h.sign _ _ (mem_erase.mp x.property).1

theorem core (h : Conference S) : Core (remove b S) where
  diag x := by simp [remove,h.diag]
  sign x y ne := prod_sign (prod_sign (signB b h x) (signB b h y))
    (h.sign _ _ (fun e => ne (Subtype.ext e)))
  skew x y := by
    unfold remove
    rw [h.skew x y, mul_comm (S x b) (S y b), mul_neg]
  rows x := by
    have d := h.orth x b (mem_erase.mp x.property).1
    unfold dot at d
    rw [total b,h.diag,mul_zero,add_zero] at d
    calc
      row (remove b S) x = -(S x b) * ∑ z : Rest b, S x z * S b z := by
        unfold row remove
        rw [mul_sum]
        exact sum_congr rfl (fun z _ => by rw [h.skew z b]; ring)
      _ = 0 := by rw [d,mul_zero]
  corr x y ne := by
    have d := h.orth (x : X) y (fun e => ne (Subtype.ext e))
    unfold dot at d
    rw [total b] at d
    have eq : (∑ z : Rest b, S x z * S y z) = -(S x b * S y b) :=
      eq_neg_of_add_eq_zero_left d
    calc
      dot (remove b S) x y = (S x b * S y b) * ∑ z : Rest b, S x z * S y z := by
        unfold dot remove
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        rcases signB b h z with e|e <;> rw [e] <;> ring
      _ = -1 := by rw [eq,mul_neg,square_sign (prod_sign (signB b h x) (signB b h y))]
end Delete
end Book.BipSkew

namespace Book.Wide
open Finset

def digit (x i : ℕ) : ℕ := (x >>> (8*i)) % 256

def entry {N : ℕ} (w : Fin N → ℕ) (i j : Fin N) : ℤ :=
  if i=j then 0 else 1-2*(digit (w i) j.val : ℤ)

private theorem telescoping (x N : ℕ) :
    ∃ k : ℕ, x = (x >>> (8*N)) + (∑ i : Fin N, digit x i.val) + 255*k := by
  induction N with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let t := x >>> (8*n)
    refine ⟨k + t/256,?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8]
    change x = t/256 + ((∑ i : Fin n, digit x i.val) + t%256) + _
    change x = t + (∑ i : Fin n, digit x i.val) + _ at h
    omega

theorem count {x N : ℕ} (small : N < 255) (size : x >>> (8*N) = 0)
    (bin : ∀ i : Fin N, digit x i.val ≤ 1) :
    (∑ i : Fin N, (digit x i.val : ℤ)) = (x % 255 : ℕ) := by
  have bound : (∑ i : Fin N, digit x i.val) ≤ N := by
    simpa using sum_le_sum (s := univ) (fun i _ => bin i)
  obtain ⟨k,h⟩ := telescoping x N
  rw [size] at h
  have eq : (∑ i : Fin N, digit x i.val) = x%255 := by omega
  exact_mod_cast eq

theorem xor_digit (x y i : ℕ) :
    digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  unfold digit
  rw [Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 8)
end Book.Wide

/-!
# Short checks of skew conference matrices

Adding the identity to a skew conference matrix gives a sign Hadamard
matrix. We verify the latter using the distances between its binary rows.
-/
namespace Book.Wide
open Finset

variable {N : ℕ}

def bitSign (x : ℕ) (i : Fin N) := 1-2*(digit x i.val : ℤ)

theorem bitSign_gram (small : N < 255) {x y : ℕ}
    (sx : x >>> (8*N) = 0) (sy : y >>> (8*N) = 0)
    (bx : ∀ i : Fin N, digit x i.val ≤ 1)
    (by' : ∀ i : Fin N, digit y i.val ≤ 1) :
    (∑ i : Fin N, bitSign x i * bitSign y i) =
      (N : ℤ) - 2 * (((x ^^^ y) % 255 : ℕ) : ℤ) := by
  have f (i : Fin N) : digit (x ^^^ y) i.val ≤ 1 ∧
      bitSign x i * bitSign y i = 1 - 2 * (digit (x ^^^ y) i.val : ℤ) := by
    rw [xor_digit]
    have a := bx i
    have b := by' i
    unfold bitSign
    rcases (show digit x i.val=0 ∨ digit x i.val=1 by omega) with h|h <;>
      rcases (show digit y i.val=0 ∨ digit y i.val=1 by omega) with g|g <;>
      rw [h,g] <;> decide
  have h := count (x := x ^^^ y) small
    (by rw [Nat.shiftRight_xor_distrib,sx,sy,Nat.xor_zero]) (fun i => (f i).1)
  simp only [fun i => (f i).2, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum, h]

theorem verify_skew (w : Fin N → ℕ) (small : N < 255)
    (size : ∀ i, w i >>> (8*N) = 0)
    (bin : ∀ i j : Fin N, digit (w i) j.val ≤ 1)
    (diag : ∀ i, digit (w i) i.val = 0)
    (skew : ∀ i j, i ≠ j → digit (w i) j.val + digit (w j) i.val = 1)
    (dist : ∀ i j, i ≠ j → 2*((w i ^^^ w j)%255) = N) :
    BipSkew.Conference (entry w) := by
  have sym (i j : Fin N) (e : i ≠ j) : bitSign (w i) j + bitSign (w j) i = 0 := by
    have := skew i j e
    unfold bitSign
    omega
  refine ⟨fun i => by simp [entry],?_,?_,?_⟩
  · intro i j e
    have := bin i j
    simp only [entry,e,↓reduceIte,Sign]
    omega
  · intro i j
    by_cases e : i=j
    · simp [e,entry]
    have := sym i j e
    simp only [entry,e,Ne.symm e,↓reduceIte]
    unfold bitSign at this
    omega
  · intro i j e
    have f (k : Fin N) : entry w i k * entry w j k =
        bitSign (w i) k * bitSign (w j) k -
          (if i=k then bitSign (w j) i else 0) - (if j=k then bitSign (w i) j else 0) := by
      by_cases a : i=k
      · subst k
        simp [entry,bitSign,e.symm,diag]
      by_cases b : j=k
      · subst k
        simp [entry,bitSign,e,diag]
      simp [entry,a,b,bitSign]
    have d := bitSign_gram small (size i) (size j) (bin i) (bin j)
    have dij := dist i j e
    have := sym i j e
    simp only [dot,f,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,d]
    omega

end Book.Wide

namespace Book
namespace GoodBlocks

private def turn (v a z : ℕ) : ℕ :=
  ((z + (z <<< (8*v))) >>> (8*a)) % (1 <<< (8*v))

def make (v : ℕ) (seed : Array ℕ) (i : Fin (4*v)) : ℕ :=
  let k := i.val / v
  let a := i.val % v
  let word := fun j => turn v (if k=j then v-a else a) (seed[4*k+j]?.getD 0)
  word 0 + (word 1 <<< (8*v)) + (word 2 <<< (16*v)) + (word 3 <<< (24*v))

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def words76 : Fin 76 → ℕ := make 19 #[
  0x1000100000000000001010101010100010000, 0x10101000001000101000100000101010000, 0x1000101010001010000010100010101000100, 0x1000001010000000000000000010100000100,
  0x1000000010100010000010001010000000101, 0x1000100000000000001010101010100010000, 0x10100000101010101010101000001010001, 0x1000101010001010000010100010101000100,
  0x10000000100000101000001000000010001, 0x1000001010000000000000000010100000100, 0x1000100000000000001010101010100010000, 0x1000000010100010000010001010000000101,
  0x10100000101010101010101000001010001, 0x10000000100000101000001000000010001, 0x10101000001000101000100000101010000, 0x1000100000000000001010101010100010000]

theorem checked76 : BipSkew.Conference (Wide.entry words76) := by
  apply Wide.verify_skew <;> decide +kernel
end GoodBlocks
end Book

/-!
# A four-coordinate frame for the Yamada–Kiyasu construction

The frame below writes the real form of Kumar's construction in two
orthogonal components on each pair of coordinates. The first component
uses a skew core. The second uses two symmetric blocks of a conference
matrix. Only the diagonal of the second block needs a normalisation.

Reference: K. Kumar, theorem B,
https://github.com/vatskishan03/Hadamard/blob/main/symmetric/YAMADA_KIYASU.md
-/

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

private theorem Psym : ∀ i j, P i j = P j i := by decide +kernel
private theorem Qskew : ∀ i j, Q i j = -Q j i := by decide +kernel
private theorem Rsym : ∀ i j, R i j = R j i := by decide +kernel
private theorem Dsym : ∀ i j, D i j = D j i := by decide +kernel
private theorem Esym : ∀ i j, E i j = E j i := by decide +kernel
private theorem Pprod : ∀ i j, gram P P i j = unit i j := by decide +kernel
private theorem Qprod : ∀ i j, gram Q Q i j = 2 * unit i j := by decide +kernel
private theorem Rprod : ∀ i j, gram R R i j = 2 * unit i j := by decide +kernel
private theorem Dprod : ∀ i j, gram D D i j = unit i j := by decide +kernel
private theorem Eprod : ∀ i j, gram E E i j = unit i j := by decide +kernel
private theorem PQ : ∀ i j, gram P Q i j = gram Q P i j := by decide +kernel
private theorem RD : ∀ i j, gram R D i j = -gram D R i j := by decide +kernel
private theorem RE : ∀ i j, gram R E i j = -gram E R i j := by decide +kernel
private theorem DE : ∀ i j, gram D E i j = -gram E D i j := by decide +kernel

/-- A symmetric conference matrix with blocks (M,N) and (N,−M),
where the off-diagonal block has been oriented to have diagonal −1. -/
structure Split {T : Type} [Fintype T] [DecidableEq T] (M N : T → T → ℤ) : Prop where
  ms : ∀ x y, M x y = M y x
  ns : ∀ x y, N x y = N y x
  md : ∀ x, M x x = 0
  nd : ∀ x, N x x = -1
  mo : ∀ x y, x ≠ y → Sign (M x y)
  no : ∀ x y, Sign (N x y)
  energy : ∀ x y, dot M x y + dot N x y = (2*(Fintype.card T : ℤ)-1) * unit x y
  commute : ∀ x y, gram M N x y = gram N M x y

variable {T : Type} [Fintype T] [DecidableEq T]
    {S M N : T → T → ℤ}

def partU (S : T → T → ℤ) (x y : T × L) : ℤ :=
  unit x.1 y.1 * P x.2 y.2 + S x.1 y.1 * Q x.2 y.2

def partV (M N : T → T → ℤ) (x y : T × L) : ℤ :=
  unit x.1 y.1 * R x.2 y.2 + M x.1 y.1 * D x.2 y.2 + N x.1 y.1 * E x.2 y.2

theorem Usym (h : BipSkew.Core S) (x y : T × L) :
    partU S x y = partU S y x := by
  unfold partU
  rw [h.skew x.1 y.1,Qskew x.2 y.2,Psym x.2 y.2,neg_mul_neg]
  simp [unit,eq_comm]

theorem Vsym (a : Split M N) (x y : T × L) :
    partV M N x y = partV M N y x := by
  unfold partV
  rw [a.ms x.1 y.1,a.ns x.1 y.1,Rsym x.2 y.2,Dsym x.2 y.2,Esym x.2 y.2]
  simp [unit,eq_comm]

theorem separate (h : BipSkew.Core S) (a : Split M N) (x y : T × L) :
    Separate (partU S x y) (partV M N x y) := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  by_cases e : x = y
  · subst y
    simp only [partU, partV, unit, ↓reduceIte, h.diag, a.md, a.nd]
    revert i j
    unfold Separate Sign
    decide +kernel
  rcases h.sign x y e with hs | hs <;>
    rcases a.mo x y e with hm | hm <;> rcases a.no x y with hn | hn <;>
    simp only [partU,partV,unit,ite_eq_right e,hs,hm,hn] <;>
    revert i j <;> unfold Separate Sign <;> decide +kernel

private theorem gram2 (u v w z : ℤ) (i j : L) :
    (∑ k, (u * P i k + v * Q i k) * (w * P j k + z * Q j k)) =
      (u*w + 2*(v*z)) * unit i j + (u*z+v*w) * gram Q P i j := by
  have basic :
      (∑ k, (u * P i k + v * Q i k) * (w * P j k + z * Q j k)) =
        u*w * gram P P i j + v*z * gram Q Q i j +
          u*z * gram P Q i j + v*w * gram Q P i j := by
    simp only [gram,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [basic,Pprod,Qprod,PQ]
  ring

private theorem gram3 (a b c u v w : ℤ) (i j : L) :
    (∑ k, (a * R i k + b * D i k + c * E i k) * (u * R j k + v * D j k + w * E j k)) =
      (2*(a*u)+b*v+c*w) * unit i j + (b*u-a*v) * gram D R i j +
        (c*u-a*w) * gram E R i j + (c*v-b*w) * gram E D i j := by
  have basic :
      (∑ k, (a * R i k + b * D i k + c * E i k) * (u * R j k + v * D j k + w * E j k)) =
        a*u * gram R R i j + b*v * gram D D i j + c*w * gram E E i j +
        b*u * gram D R i j + a*v * gram R D i j +
        c*u * gram E R i j + a*w * gram R E i j +
        c*v * gram E D i j + b*w * gram D E i j := by
    simp only [gram,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [basic,Rprod,Dprod,Eprod,RD,RE,DE]
  ring

private theorem skew_dot (h : BipSkew.Core S) (x y : T) :
    dot S x y = (Fintype.card T : ℤ)*unit x y - 1 := by
  by_cases e : x = y
  · subst y
    have sq (z : T) : S x z * S x z = 1 - unit x z := by
      by_cases ex : x = z
      · subst z; simp [h.diag,unit]
      simpa [unit,ex] using square_sign (h.sign x z ex)
    simp [dot,sq,unit,sum_sub_distrib]
  simp [h.corr x y e,unit,e]

private theorem left (f : T → T → ℤ) (x y : T) :
    (∑ z, unit x z * f y z) = f y x := by simp [unit,ite_mul]

private theorem right (f : T → T → ℤ) (x y : T) :
    (∑ z, f x z * unit y z) = f x y := by simp [unit,mul_ite]

theorem Uprod (h : BipSkew.Core S) (x y : T) (i j : L) :
    gram (partU S) (partU S) (x,i) (y,j) =
      ((2*(Fintype.card T : ℤ)+1)*unit x y - 2) * unit i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [partU,gram2,sum_add_distrib,← sum_mul,← mul_sum,left,right]
  have e := skew_dot h x y
  unfold dot at e
  rw [e,h.skew y x,neg_add_cancel,zero_mul,add_zero]
  simp only [unit, eq_comm (a := y) (b := x)]
  ring

theorem Vprod (a : Split M N) (x y : T) (i j : L) :
    gram (partV M N) (partV M N) (x,i) (y,j) =
      (2*(Fintype.card T : ℤ)+1) * unit x y * unit i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [partV,gram3,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,left,right]
  have c := a.commute x y
  have e := a.energy x y
  unfold gram at c
  unfold dot at e
  rw [c,sub_self,a.ms y x,a.ns y x,sub_self,sub_self]
  rw [add_assoc (2 * _),e]
  simp only [unit,eq_comm (a := y) (b := x)]
  ring

end Book.Kiyasu

/-!
# Orienting the pairs of a symmetric conference matrix

Given a signed colour-reversing involution, each two-cycle has exactly
one orientation making the off-diagonal block have diagonal −1. Cutting
the matrix in these coordinates supplies the input for the marked frame.
-/

namespace Book.Kiyasu
open Finset Amicable

structure Swap {X : Type} [Fintype X] (W : X → X → ℤ) (t : X → X) (s : X → ℤ) : Prop where
  symm : ∀ x y, W x y = W y x
  diag : ∀ x, W x x = 0
  full : ∀ x y, x ≠ y → Sign (W x y)
  orth : ∀ x y, x ≠ y → dot W x y = 0
  inv : Function.Involutive t
  sign : ∀ x, Sign (s x)
  neg : ∀ x, s (t x) = -s x
  flip : ∀ x y, W (t x) (t y) = -(s x * s y * W x y)

namespace Swap
variable {X : Type} [Fintype X] {W : X → X → ℤ} {t : X → X} {s : X → ℤ}
    (h : Swap W t s)

def Orient (W : X → X → ℤ) (t : X → X) (s : X → ℤ) := { x : X // s x * W x (t x) = -1 }

def entry (b : Orient W t s × Bool) : X := if b.2 then t b.1.val else b.1.val

def left (x y : Orient W t s) : ℤ := W x.val y.val
def right (x y : Orient W t s) : ℤ := s y.val * W x.val (t y.val)

include h

private theorem ne (x : X) : x ≠ t x := by
  intro e
  have a := h.neg x
  rw [← e] at a
  rcases h.sign x with c|c <;> omega

private theorem rev (x : X) : s (t x) * W (t x) (t (t x)) = -(s x * W x (t x)) := by
  rw [h.inv,h.neg,h.symm (t x) x,neg_mul]

theorem distinct (x y : Orient W t s) : x.val ≠ t y.val := by
  intro e
  have a := x.property
  rw [e,h.rev,y.property] at a
  contradiction

theorem bijective : Function.Bijective (entry (W := W) (t := t) (s := s)) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ e
    cases b <;> cases c <;> simp only [entry, Bool.false_eq_true,↓reduceIte] at e
    · rw [Subtype.ext e]
    · exact (h.distinct x y e).elim
    · exact (h.distinct y x e.symm).elim
    · rw [Subtype.ext (h.inv.injective e)]
  · intro x
    rcases prod_sign (h.sign x) (h.full x _ (h.ne x)) with e | e
    · exact ⟨(⟨x,e⟩,false),rfl⟩
    · exact ⟨(⟨t x, by rw [h.rev,e]⟩,true),h.inv x⟩

variable [Fintype (Orient W t s)]

theorem card : 2 * Fintype.card (Orient W t s) = Fintype.card X := by
  have a := Fintype.card_congr (Equiv.ofBijective _ h.bijective)
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm] at a
  exact a

private theorem total (f : X → ℤ) :
    (∑ z, f z) = ∑ z : Orient W t s, (f z.val + f (t z.val)) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h.bijective) f,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_bool,add_comm]
  rfl

omit [Fintype (Orient W t s)] in
private theorem reflected (x y : X) : s x * W (t x) y = s y * W x (t y) := by
  have a := h.flip x (t y)
  rw [h.inv,h.neg] at a
  rw [a]
  rcases h.sign x with c|c <;> rw [c] <;> ring

omit [Fintype (Orient W t s)] in
private theorem right_symm (x y : Orient W t s) : right x y = right y x := by
  rw [right,right,h.symm x.val (t y.val)]
  exact h.reflected _ _

private theorem mixed (x y : Orient W t s) :
    gram left right x y = gram right left x y := by
  have a := h.orth x.val (t y.val) (h.distinct x y)
  rw [dot,h.total] at a
  have e (z : Orient W t s) :
      left x z * right y z - right x z * left y z =
        s y.val * (W x.val z.val * W (t y.val) z.val +
          W x.val (t z.val) * W (t y.val) (t z.val)) := by
    unfold left right
    rw [← h.reflected y.val z.val,h.flip y.val z.val]
    rcases h.sign y.val with c|c <;> rw [c] <;> ring
  rw [gram,gram,← sub_eq_zero,← sum_sub_distrib]
  simp only [e,← mul_sum,a,mul_zero]

variable [DecidableEq (Orient W t s)]

private theorem energy (x y : Orient W t s) :
    dot left x y + dot right x y = (2*(Fintype.card (Orient W t s) : ℤ)-1) * unit x y := by
  have e (z : Orient W t s) :
      left x z * left y z + right x z * right y z =
        W x.val z.val * W y.val z.val + W x.val (t z.val) * W y.val (t z.val) := by
    unfold left right
    rcases h.sign z.val with c|c <;> rw [c] <;> ring
  have both : dot left x y + dot right x y = dot W x.val y.val := by
    rw [dot,dot,dot,h.total,← sum_add_distrib]
    exact sum_congr rfl fun z _ => e z
  rw [both]
  by_cases b : x = y
  · subst y
    classical
    have sq (z : X) : W x.val z * W x.val z = 1 - if x.val = z then 1 else 0 := by
      by_cases c : x.val = z
      · subst z; simp [h.diag]
      simpa [c] using square_sign (h.full _ _ c)
    simp [dot,sq,sum_sub_distrib,unit,← h.card]
  rw [h.orth _ _ (fun c => b (Subtype.ext c))]
  simp [unit,b]

theorem split : Split (left (W := W) (t := t) (s := s)) right := by
  refine ⟨fun _ _ => h.symm _ _, h.right_symm, fun _ => h.diag _, fun x => x.property,
    fun x y ne => h.full _ _ (fun c => ne (Subtype.ext c)), ?_, h.energy, h.mixed⟩
  exact fun x y => prod_sign (h.sign y.val) (h.full _ _ (h.distinct x y))

end Swap
end Book.Kiyasu

namespace Book.Kiyasu
open Finset Amicable Barrier MarkedHadamard

abbrev Index (T : Type) := L ⊕ ((T × L) × Bool)

variable {T : Type} [Fintype T] [DecidableEq T]
    {S M N : T → T → ℤ}

def matrix (S M N : T → T → ℤ) : Index T → Index T → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine (partU S) (partV M N) x y

private theorem signed (h : BipSkew.Core S) (a : Split M N) :
    Signed (matrix S M N) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,Usym h x.1 y.1,Vsym a x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases separate h a x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

private theorem top (S M N : T → T → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix S M N) (.inl i) (.inl j) = 0 := by
  have b : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have c : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,b,Fintype.sum_bool,sum_add_distrib,c,sum_const_zero,zero_add]

private theorem mixed (h : BipSkew.Core S) (M N : T → T → ℤ)
    (i j : L) (x : T) (b : Bool) :
    dot (matrix S M N) (.inl i) (.inr ((x,j),b)) = 0 := by
  have pair (z : T) (k : L) :
      (∑ c, C i k * combine (partU S) (partV M N) ((x,j),b) ((z,k),c)) =
        2 * (C i k * partU S (x,j) (z,k)) := by
    cases b <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, partU S (x,j) (z,k)) = P j k := by
    have r : ∑ z, S x z = 0 := h.rows x
    simp [partU,unit,sum_add_distrib,← sum_mul,r]
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset T))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : BipSkew.Core S) (a : Split M N)
    (x y : T) (i j : L) (b c : Bool)
    (ne : ((x,i),b) ≠ ((y,j),c)) :
    dot (matrix S M N) (.inr ((x,i),b)) (.inr ((y,j),c)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine (partU S) (partV M N))
    (combine (partU S) (partV M N)) ((x,i),b) ((y,j),c) = 0
  rw [Ctprod,combine_gram,Uprod h,Vprod a]
  by_cases e : x = y
  · subst y
    by_cases f : i = j
    · subst j
      have g : b ≠ c := fun t => ne (by rw [t])
      simp only [unit, ↓reduceIte,ite_eq_right g]
      ring
    simp [unit,f]
  simp only [unit,ite_eq_right e]
  ring

theorem hadamard (h : BipSkew.Core S) (a : Split M N) :
    Hadamard (matrix S M N) := by
  refine ⟨signed h a,?_⟩
  rintro (i | ⟨⟨x,i⟩,b⟩) (j | ⟨⟨y,j⟩,c⟩) ne
  · exact top S M N i j (fun e => ne (by rw [e]))
  · exact mixed h M N i j y c
  · refine Eq.trans ?_ (mixed h M N j i x b)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h a x y i j b c (fun e => ne (by rw [e]))

theorem marked (h : BipSkew.Core S) (a : Split M N) (x : Index T)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix S M N x x = matrix S M N x (.inl 0) * matrix S M N x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,b⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa [matrix,combine,partU,partV,unit,h.diag,a.md,a.nd,sub_eq_add_neg] using marks i

theorem consecutive (h : BipSkew.Core S) (a : Split M N)
    {n : ℕ} (size : 2*Fintype.card T+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  apply FullPropus.from_positions (hadamard h a) (a := .inl 0) (b := .inl 2)
    (by simp) rfl rfl (marked h a) n
  simp only [Index,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

end Book.Kiyasu

/-!
# Constructing both symmetric blocks over the base field

On the projective line the map x ↦ ν/x, with ν a nonsquare, reverses
Paley signs up to switching. It exchanges zero and infinity. Orienting
the two-cycles by their signs gives a pair of symmetric matrices which
can be combined with *any* skew conference matrix of order (q+3)/2.
-/

namespace Book.Kiyasu
open Finset Amicable

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def projective : Option F → Option F → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some x, some y => paley x y

def reverse (c : F) : Option F → Option F
  | none => some 0
  | some x => if x = 0 then none else some (c / x)

noncomputable def scale : Option F → ℤ
  | none => 1
  | some x => if x = 0 then -1 else quadraticChar F x

private theorem symm (hq : Fintype.card F % 4 = 1) (x y : Option F) :
    projective x y = projective y x := by
  cases x <;> cases y <;> try rfl
  exact (paley_conference hq).valid.1 _ _

private theorem orth (hq : Fintype.card F % 4 = 1) (x y : Option F) (ne : x ≠ y) :
    dot projective x y = 0 := by
  have h := paley_conference hq
  have r (z : F) : ∑ t, paley z t = 0 := h.balanced z
  rw [dot,Fintype.sum_option]
  rcases x with _ | x <;> rcases y with _ | y
  · exact (ne rfl).elim
  · simp [projective,r]
  · simp [projective,r]
  · have e : ∑ t, paley x t * paley y t = -1 := h.corr x y (fun t => ne (by rw [t]))
    simp [projective,e]

private theorem mult {a b c : ℤ} (s : Sign a) (e : a*b = c) : b = a*c := by
  rw [← e,← mul_assoc,square_sign s,one_mul]

private theorem flip_nonzero {c x y : F} (hq : Fintype.card F % 4 = 1)
    (hc : quadraticChar F c = -1) (hx : x ≠ 0) (hy : y ≠ 0) :
    paley (c/x) (c/y) = -(quadraticChar F x * quadraticChar F y * paley x y) := by
  have a : Sign (quadraticChar F x * quadraticChar F y) :=
    prod_sign (quadraticChar_dichotomy hx).symm (quadraticChar_dichotomy hy).symm
  have e : quadraticChar F x * quadraticChar F y * paley (c/x) (c/y) = -paley x y := by
    rw [(paley_conference hq).valid.1 x y]
    unfold paley
    rw [← map_mul,← map_mul,show x*y*(c/x-c/y) = c*(y-x) by field_simp,map_mul,hc]
    ring
  simpa only [mul_neg] using mult a e

private theorem nonzero {c x : F} (hc : quadraticChar F c = -1) (hx : x ≠ 0) :
    quadraticChar F (c/x) = -quadraticChar F x := by
  have a : Sign (quadraticChar F x) := (quadraticChar_dichotomy hx).symm
  have b : quadraticChar F x * quadraticChar F (c/x) = -1 := by
    rw [← map_mul,mul_div_cancel₀ _ hx,hc]
  simpa using mult a b

theorem projective_swap {c : F} (hq : Fintype.card F % 4 = 1)
    (hc : quadraticChar F c = -1) : Swap projective (reverse c) scale := by
  have hn : c ≠ 0 := by
    intro e
    simp [e] at hc
  have r (x : F) : paley 0 x = quadraticChar F x := by
    rw [(paley_conference hq).valid.1]
    simp [paley]
  refine ⟨symm hq,?_,?_,orth hq,?_,?_,?_,?_⟩
  · rintro (_ | x)
    · rfl
    · exact (paley_conference hq).diag _
  · rintro (_ | x) (_ | y) ne
    · exact (ne rfl).elim
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact (paley_conference hq).valid.2 x y (fun e => ne (by rw [e]))
  · rintro (_ | x)
    · simp [reverse]
    by_cases hx : x = 0
    · simp [hx,reverse]
    simp only [reverse,hx,div_ne_zero hn hx,↓reduceIte,Option.some.injEq]
    field_simp
  · rintro (_ | x)
    · exact Or.inr rfl
    by_cases hx : x = 0
    · simp [hx,scale,Sign]
    simpa [scale,hx,Sign] using (quadraticChar_dichotomy hx).symm
  · rintro (_ | x)
    · simp [reverse,scale]
    by_cases hx : x = 0
    · simp [hx,reverse,scale]
    simp [reverse,scale,hx,div_ne_zero hn hx,nonzero hc hx]
  · rintro (_ | x) (_ | y)
    · simp [reverse,projective,scale,paley]
    · by_cases hy : y = 0
      · simp [hy,reverse,projective,scale]
      simp [reverse,projective,scale,hy,r,nonzero hc hy]
    · by_cases hx : x = 0
      · simp [hx,reverse,projective,scale]
      simp [reverse,projective,scale,hx,paley,nonzero hc hx]
    · by_cases hx : x = 0
      · subst x
        by_cases hy : y = 0
        · simp [hy,reverse,projective,scale,paley]
        simp [reverse,projective,scale,hy,r]
        exact (square_sign (show Sign (quadraticChar F y) from (quadraticChar_dichotomy hy).symm)).symm
      by_cases hy : y = 0
      · subst y
        simp [reverse,projective,scale,hx,paley]
        exact (square_sign (show Sign (quadraticChar F x) from (quadraticChar_dichotomy hx).symm)).symm
      simp only [reverse,projective,scale,hx,hy,↓reduceIte]
      exact flip_nonzero hq hc hx hy

theorem field_split (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (M N : T → T → ℤ),
      Split M N ∧ 2 * Fintype.card T = Fintype.card F + 1 := by
  classical
  have hF : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  obtain ⟨c,hc⟩ := quadraticChar_exists_neg_one hF
  have a := projective_swap hq hc
  let T := Swap.Orient projective (reverse c) scale
  let _ : Fintype T := by unfold T Swap.Orient; infer_instance
  refine ⟨T,inferInstance,inferInstance,Swap.left,Swap.right,a.split,?_⟩
  exact a.card.trans Fintype.card_option
end Field

private theorem reindex {X T : Type} [Fintype X] [Fintype T]
    {S : X → X → ℤ} (h : BipSkew.Core S) (e : T ≃ X) :
    BipSkew.Core (fun i j => S (e i) (e j)) := by
  refine ⟨fun _ => h.diag _,fun _ _ ne => h.sign _ _ (e.injective.ne ne),
    fun _ _ => h.skew _ _,?_,?_⟩
  · intro i
    exact (e.sum_comp (S (e i))).trans (h.rows _)
  · intro i j ne
    exact (e.sum_comp (fun k => S (e i) k * S (e j) k)).trans (h.corr _ _ (e.injective.ne ne))

/-- Field order q and a skew conference matrix of order (q+3)/2
give the consecutive page number q+2. -/
theorem prime_power {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : BipSkew.Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*Fintype.card X = p^e + 3) :
    IsBookRamsey (p^e + 1) (p^e + 2) (4*p^e + 7) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨T,iT,dT,M,N,a,r⟩ := field_split (GaloisField p e) (by rw [card]; exact hq)
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have u : Fintype.card (BipSkew.Rest z) = Fintype.card X - 1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ z),card_univ]
  let i : T ≃ BipSkew.Rest z := Fintype.equivOfCardEq (by omega)
  have result := consecutive (n := p^e+2) (reindex (BipSkew.core z h) i) a (by omega)
  rw [show p^e+2-1 = p^e+1 by omega,show 4*(p^e+2)-1 = 4*p^e+7 by omega] at result
  exact result

end Book.Kiyasu

namespace Book

theorem value_150_151 : IsBookRamsey 150 151 603 :=
  Kiyasu.prime_power GoodBlocks.checked76 149 1 (by decide) (by decide)
    (by decide) (by decide)

end Book

/-! ## Statement and axiom audit -/
#check Book.Contains
#check Book.Forces
#check Book.IsBookRamsey
#check Book.MarkedHadamard.solve
#check Book.GoodBlocks.checked76
#check Book.Kiyasu.projective_swap
#check Book.Kiyasu.hadamard
#check Book.Kiyasu.marked
#check Book.Kiyasu.prime_power
#check Book.value_150_151
#print axioms Book.consecutive_upper
#print axioms Book.MarkedHadamard.solve
#print axioms Book.GoodBlocks.checked76
#print axioms Book.Kiyasu.prime_power
#print axioms Book.value_150_151
