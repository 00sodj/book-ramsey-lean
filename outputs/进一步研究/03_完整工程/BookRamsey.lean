import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.NumberTheory.SumFourSquares

/-!
# Triangular books and two Ramsey problems for complete bipartite graphs

This file is self-contained over Mathlib. Recheck using Lean 4.36.0.
The certificates in Book.W59, Book.W103, and Book.W183 give explicit
colourings. All numerical tables and autocorrelation inequalities are
verified by reduction. These three cases have earlier public constructions.

The main finite results for a gap of two are grouped in the section
'Explicit lower-bound certificates and exact values for a gap of two'.
Each application of Book.EvenPair.of_words or Book.EvenPair.of_product
supplies a complete, independently checkable colouring certificate.

Book.quartic_families proves both Ramsey bounds for every prime
represented by either of the two quadratic polynomials in the theorem.
The proof includes the character construction and the Jacobi sum argument.
Book.arithmetic_102_103 and Book.arithmetic_182_183 do not use the
explicit colouring certificates above.

The separate theorem Book.prime_power gives an infinite family for
a gap of two by an eightfold construction and a trace argument.

The continuous interval includes n=6 (value 22).
Theorems Book.Barrier.even_books and Book.Barrier.gap_two_size
obstruct a specific tensor construction. They concern only this model.
Book.szekeres and Book.Board.tile_prime_power provide more odd-order examples.

Theorems Book.joint_odd_powers and Book.joint_even_unbounded establish
simultaneous exact values for the gap-two book problem and the ordinary
diagonal Ramsey problem for K₂,ₙ, including infinitely many even n.
The shared graph construction is a special case of Kabanov's construction
(arXiv:2502.12503). The ordinary K₂,ₙ problem and its conference graph
criterion are due to Exoo, Harborth and Mengersen (1991).
Theorems Book.sixteen_prime_power, Book.thirtytwo_prime_power and
Book.skew_prime_power give other families for the book problem.

Book.triple_unbounded establishes simultaneous sharp values for all three
Ramsey problems at arbitrarily large even parameters. Book.Bip.rigidity
and Book.Bip.characterization treat all critical two-colourings of a
balanced complete bipartite host, for n at least three. Theorem
Book.Bip.unbalanced_at_two explains the threshold. See also Beineke and
Schwenk (1976), and Carnielli and Monte Carmelo (2000), Theorem 11.

Book.Bip.Pair.exact_value uses two balanced sequences. The sequences
need not have reflection symmetry. Book.binary_paths and its variants
use finite Walsh arrays to give infinite families unconditionally.

The last sections give the separate statements Book.value_64_66,
Book.Bip.through_161, Book.value_265_267 and Book.gap_two_odd_through_267.
The n = 267 proof uses a 133-term triple in Book.Propus.Case267.
The integer t indexes a translation modulo 133. All 133 weighted
autocorrelations are checked explicitly. The general theorem
Book.Propus.Triple.exact_value proves the implication to the Ramsey number.
Book.triple_parity shows there are arbitrarily large common sharp
parameters of either prescribed parity. There is no claim here of
an all-parameter solution of the nearly diagonal book conjecture.

For earlier public constructions see
https://github.com/nihilist-narwhal/book-ramsey-offdiag ,
https://github.com/nihilist-narwhal/book-ramsey-5q and
https://github.com/nihilist-narwhal/book-ramsey-diag .
For the conjecture and background, see arXiv:2410.03625,
arXiv:2610.36522 and arXiv:2606.07214.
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

/-!
# A two-layer construction

The diagonally opposite blocks have opposite signs. Mixed correlations
cancel by the reflection z ↦ x + y - z. Within each layer only |G| - 1
translations need checking, instead of all pairs of vertices.
-/

namespace Book.Double

open Finset
variable {G : Type} [AddCommGroup G] [Fintype G]

def corr (A B : G → ℤ) (d : G) : ℤ :=
  ∑ z, (A z * A (z + d) + B z * B (z + d))

structure Data (A B : G → ℤ) : Prop where
  diag : A 0 = 0
  symm : ∀ z, A (-z) = A z
  signA : ∀ z, z ≠ 0 → Sign (A z)
  signB : ∀ z, Sign (B z)
  sumA : ∑ z, A z = 0
  sumB : ∑ z, B z = 1
  bound : ∀ d, d ≠ 0 → corr A B d ≤ 0

def K (A B : G → ℤ) : Bool × G → Bool × G → ℤ
  | (false, x), (false, y) => A (y - x)
  | (false, x), (true,  y) => B (y - x)
  | (true,  x), (false, y) => B (x - y)
  | (true,  x), (true,  y) => -A (x - y)

variable {A B : G → ℤ}

omit [Fintype G] in
theorem valid_of (h₁ : ∀ z, A (-z) = A z)
    (h₂ : ∀ z, z ≠ 0 → Sign (A z)) (h₃ : ∀ z, Sign (B z)) : Valid (K A B) := by
  have hs (x y : G) : A (x-y) = A (y-x) := by
    rw [← neg_sub y x, h₁]
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j <;> simp only [K]
    · exact hs y x
    · rw [hs x y]
  · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
    cases i <;> cases j
    · exact h₂ _ (sub_ne_zero.mpr (by simpa [ne_eq, eq_comm] using hxy))
    · exact h₃ _
    · exact h₃ _
    · have hn : x ≠ y := by simpa using hxy
      rcases h₂ _ (sub_ne_zero.mpr hn) with e | e <;> simp [K, Sign, e]

theorem valid (h : Data A B) : Valid (K A B) :=
  valid_of h.symm h.signA h.signB

theorem diag (h : Data A B) (x : Bool × G) : K A B x x = 0 := by
  rcases x with ⟨i,x⟩
  cases i <;> simp [K, h.diag]

theorem row_eq (h : Data A B) (x : Bool × G) : row (K A B) x = 1 := by
  rcases x with ⟨i,x⟩
  unfold row
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases i
  · change (∑ z, B (z - x)) + (∑ z, A (z - x)) = 1
    rw [show (∑ z, B (z - x)) = 1 from ((Equiv.subRight x).sum_comp B).trans h.sumB,
      show (∑ z, A (z - x)) = 0 from ((Equiv.subRight x).sum_comp A).trans h.sumA, add_zero]
  · change (∑ z, -A (x - z)) + (∑ z, B (x - z)) = 1
    rw [Finset.sum_neg_distrib,
      show (∑ z, A (x - z)) = 0 from ((Equiv.subLeft x).sum_comp A).trans h.sumA,
      show (∑ z, B (x - z)) = 1 from ((Equiv.subLeft x).sum_comp B).trans h.sumB]
    decide

private theorem mixed (A B : G → ℤ) (x y : G) :
    dot (K A B) (false,x) (true,y) = 0 := by
  unfold dot
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ z, B (z-x) * -A (y-z)) + (∑ z, A (z-x) * B (y-z)) = 0
  rw [← Equiv.sum_comp (Equiv.subLeft (x+y)) (fun z => B (z-x) * -A (y-z)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro z _
  change B (x+y-z-x) * -A (y-(x+y-z)) + _ = 0
  rw [show x+y-z-x = y-z by abel, show y-(x+y-z) = z-x by abel]
  ring

theorem dot_le_of (h : ∀ d, d ≠ 0 → corr A B d ≤ 0)
    (p q : Bool × G) (hpq : p ≠ q) :
    dot (K A B) p q ≤ 0 := by
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  cases i <;> cases j
  · have hn : x ≠ y := by simpa using hpq
    suffices dot (K A B) (false,x) (false,y) = corr A B (x-y) by
      rw [this]
      exact h _ (sub_ne_zero.mpr hn)
    unfold dot corr
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
      ← Equiv.sum_comp (Equiv.subRight x) (fun z => A z * A (z+(x-y)) + B z * B (z+(x-y)))]
    apply Finset.sum_congr rfl
    intro z _
    change B (z-x) * B (z-y) + A (z-x) * A (z-y) =
      A (z-x) * A (z-x+(x-y)) + B (z-x) * B (z-x+(x-y))
    rw [show z-x+(x-y) = z-y by abel, add_comm]
  · exact (mixed A B x y).le
  · have he : dot (K A B) (true,x) (false,y) = dot (K A B) (false,y) (true,x) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    exact (he.trans (mixed A B y x)).le
  · have hn : x ≠ y := by simpa using hpq
    suffices dot (K A B) (true,x) (true,y) = corr A B (y-x) by
      rw [this]
      exact h _ (sub_ne_zero.mpr hn.symm)
    unfold dot corr
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
      ← Equiv.sum_comp (Equiv.subLeft x) (fun z => A z * A (z+(y-x)) + B z * B (z+(y-x)))]
    apply Finset.sum_congr rfl
    intro z _
    change -A (x-z) * -A (y-z) + B (x-z) * B (y-z) =
      A (x-z) * A (x-z+(y-x)) + B (x-z) * B (x-z+(y-x))
    rw [show x-z+(y-x) = y-z by abel, neg_mul_neg]

theorem dot_le (h : Data A B) (p q : Bool × G) (hpq : p ≠ q) :
    dot (K A B) p q ≤ 0 :=
  dot_le_of h.bound p q hpq

theorem exact_value (h : Data A B) {n : ℕ} (hn : Fintype.card G + 1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  classical
  have hc : Fintype.card (Bool × G) + 2 = 4*n := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  refine ⟨consecutive_upper n (by omega), fun m hm => ?_⟩
  apply witness (valid h) _ _ (by omega)
  · intro x y hxy he
    have e := four_pages (valid h) hxy he
    have hd := dot_le h x y hxy
    rw [row_eq h, row_eq h, diag h, diag h] at e
    omega
  · intro x y hxy he
    have e := four_pages (valid h) hxy he
    have hd := dot_le h x y hxy
    rw [row_eq h, row_eq h, diag h, diag h] at e
    omega

end Book.Double

/-!
# A smaller certificate by multiplicative symmetry

For a unit g that preserves both sign sequences, the correlation at g*d
equals the correlation at d. A finite walk along g thus suffices to reduce
every shift to one of the representatives checked below.
-/

namespace Book.Double

variable {G : Type} [CommRing G] [Fintype G]

def hits (g : G) (keep : G → Bool) : ℕ → G → Bool
  | 0, d => keep d
  | n+1, d => keep d || hits g keep n (g*d)

theorem by_orbits {A B : G → ℤ} (g h : G) (inv : g*h = 1)
    (keep : G → Bool) (limit : ℕ)
    (stable : ∀ x, A (g*x) = A x ∧ B (g*x) = B x)
    (covered : ∀ x, x ≠ 0 → hits g keep limit x = true)
    (verified : ∀ x, keep x = true → corr A B x ≤ 0) :
    ∀ d, d ≠ 0 → corr A B d ≤ 0 := by
  let e : G ≃ G :=
    ⟨fun x => g*x, fun x => h*x,
      fun x => by change h * (g * x) = x
                  rw [← mul_assoc, mul_comm h g, inv, one_mul],
      fun x => by change g * (h * x) = x
                  rw [← mul_assoc, inv, one_mul]⟩
  have same (d : G) : corr A B (g*d) = corr A B d := by
    unfold corr
    rw [← e.sum_comp (fun z => A z * A (z+g*d) + B z * B (z+g*d))]
    apply Finset.sum_congr rfl
    intro z _
    change A (g*z) * A (g*z+g*d) + B (g*z) * B (g*z+g*d) = _
    rw [← mul_add, (stable z).1, (stable z).2, (stable (z+d)).1, (stable (z+d)).2]
  have step (n : ℕ) : ∀ x, hits g keep n x = true → corr A B x ≤ 0 := by
    induction n with
    | zero =>
      intro x h
      exact verified x (by simpa only [hits] using h)
    | succ n ih =>
      intro x h
      rw [hits, Bool.or_eq_true] at h
      rcases h with a | a
      · exact verified x a
      · rw [← same x]
        exact ih _ a
  exact fun d h => step limit d (covered d h)

end Book.Double

/-!
# The 234-vertex colouring

The sequence positions are x + 3y + 9z, with x,y modulo 3 and z modulo 13.
A set bit means red, except that A(0) is zero. The two words are data.
Symmetry, sums and all 116 nonzero-shift inequalities are kernel-checked.
-/

namespace Book.W59
open Finset
abbrev G := Fin 3 × Fin 3 × Fin 13

def idx (x : G) : ℕ := x.1.val + 3 * x.2.1.val + 9 * x.2.2.val

def A (x : G) : ℤ :=
  if idx x = 0 then 0 else if Nat.testBit 0x51bd146137abd773b85184f7212a6 (idx x) then -1 else 1

def B (x : G) : ℤ :=
  if Nat.testBit 0xba6baea0ad76bda2d0ba82da20a1b (idx x) then -1 else 1

private theorem signsA (z : G) (h : z ≠ 0) : Sign (A z) := by
  have nz : ∀ x : G, x ≠ 0 → idx x ≠ 0 := by decide +kernel
  simp only [A, ite_eq_right (nz z h), Sign]
  split <;> simp

private theorem signsB (z : G) : Sign (B z) := by
  unfold B Sign
  split <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem checked : Double.Data A B where
  diag := by decide +kernel
  symm := by decide +kernel
  signA := signsA
  signB := signsB
  sumA := by decide +kernel
  sumB := by decide +kernel
  bound := by decide +kernel

end Book.W59

/-- Exact solution of the consecutive triangular book problem at n = 59. -/
theorem Book.value_58_59 : Book.IsBookRamsey 58 59 235 := by
  apply Book.Double.exact_value (n := 59) Book.W59.checked
  simp [Book.W59.G]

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

/-!
# The two small matrices

The least significant bit is entry (0,0); rows are stored consecutively.
A set bit means +1. Only these 128 entries need numerical checking.
-/

namespace Book.Eight

open Finset

abbrev I := Fin 8

def entry (w : ℕ) (i j : I) : ℤ :=
  if w.testBit (8 * i.val + j.val) then 1 else -1

def H := entry 0x8D2B7D24E8B141E7
def C := entry 0x3936FAF5A3536F9F

theorem H_sign (i j : I) : Sign (H i j) := by
  unfold H entry Sign
  split <;> simp

theorem C_sign (i j : I) : Sign (C i j) := by
  unfold C entry Sign
  split <;> simp

theorem H_symm : ∀ i j, H i j = H j i := by decide +kernel
theorem C_symm : ∀ i j, C i j = C j i := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem H_ortho : ∀ i j, dot H i j = if i = j then 8 else 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem C_ortho : ∀ i j, dot C i j = if i = j then 8 else 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem anti : ∀ i j, (∑ k, H i k * C j k) + (∑ k, C i k * H j k) = 0 := by
  decide +kernel

theorem C_row : ∀ i, row C i = 2 + 2 * C i i := by decide +kernel

end Book.Eight

/-!
# An eightfold construction

X is the Seidel matrix of a conference graph. On eight copies of its vertex
set we use H times X between distinct base points, and C above each point.
The diagonal of the resulting matrix K is kept for the algebra only.
-/

namespace Book

open Finset
variable {V : Type} [Fintype V]

/-- Entrywise conditions, so no choice of vertex numbering is needed. -/
structure Conference (X : V → V → ℤ) : Prop where
  valid : Valid X
  diag : ∀ x, X x x = 0
  balanced : ∀ x, row X x = 0
  corr : ∀ x y, x ≠ y → dot X x y = -1

namespace Eight

variable [DecidableEq V] {X : V → V → ℤ}

def lift (X : V → V → ℤ) (x y : I × V) : ℤ :=
  H x.1 y.1 * X x.2 y.2 + if x.2 = y.2 then C x.1 y.1 else 0

theorem lift_valid (h : Conference X) : Valid (lift X) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩
    simp only [lift]
    rw [H_symm i j, h.valid.1 x y, C_symm i j]
    simp only [eq_comm (a := x)]
  · rintro ⟨i, x⟩ ⟨j, y⟩ _
    by_cases e : x = y
    · subst y
      simpa [lift, h.diag] using C_sign i j
    · simp only [lift, e, ↓reduceIte, add_zero]
      rcases H_sign i j with ha | ha <;>
        rcases h.valid.2 x y e with hb | hb <;> simp [Sign, ha, hb]

theorem lift_row (h : Conference X) (x : I × V) :
    row (lift X) x = 2 + 2 * lift X x x := by
  rcases x with ⟨i,x⟩
  have hx : ∑ z, X x z = 0 := h.balanced x
  unfold row
  rw [Fintype.sum_prod_type]
  simp [lift, Finset.sum_add_distrib, ← Finset.mul_sum, hx, h.diag]
  exact C_row i

private theorem one_block (i j k : I) (x y : V) :
    (∑ z, lift X (i,x) (k,z) * lift X (j,y) (k,z)) =
      H i k * H j k * dot X x y +
      H i k * C j k * X x y + C i k * H j k * X y x +
      (if x = y then C i k * C j k else 0) := by
  have point (z : V) :
      lift X (i,x) (k,z) * lift X (j,y) (k,z) =
        H i k * H j k * (X x z * X y z) +
        (if y = z then H i k * C j k * X x z else 0) +
        (if x = z then C i k * H j k * X y z else 0) +
        (if x = z then (if z = y then C i k * C j k else 0) else 0) := by
    by_cases a : x = z <;> by_cases b : y = z <;>
      simp [lift, a, b, eq_comm (a := z) (b := y)] <;> ring
  simp_rw [point]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, mem_univ,
    ite_true, dot]

theorem lift_dot (h : Conference X) (i j : I) (x y : V) :
    dot (lift X) (i,x) (j,y) =
      (if i = j then 8 else 0) * dot X x y +
      (if x = y then (if i = j then 8 else 0) else 0) := by
  unfold dot
  rw [Fintype.sum_prod_type]
  simp_rw [one_block]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h.valid.1 y x]
  have hH : ∑ k, H i k * H j k = if i = j then 8 else 0 := H_ortho i j
  have hC : ∑ k, C i k * C j k = if i = j then 8 else 0 := C_ortho i j
  have hc : (∑ k, C i k * H j k) = -(∑ k, H i k * C j k) := by
    linarith [anti i j]
  rw [hH, hc]
  by_cases e : x = y
  · simp only [e, ↓reduceIte, hC, dot]
    ring
  · simp only [e, ↓reduceIte, Finset.sum_const_zero, dot]
    ring

theorem lift_nonpos (h : Conference X) (x y : I × V) (hne : x ≠ y) :
    dot (lift X) x y ≤ 0 := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rw [lift_dot h]
  by_cases hij : i = j
  · subst j
    have hxy : x ≠ y := fun e => hne (by rw [e])
    simp [h.corr x y hxy, hxy]
  · simp [hij]

theorem lower (h : Conference X) (m : ℕ) (hm : m < 8 * Fintype.card V + 1) :
    ¬ Forces m (2 * Fintype.card V - 1) (2 * Fintype.card V + 1) := by
  have card : Fintype.card (I × V) = 8 * Fintype.card V := by simp [I]
  apply witness (lift_valid h) _ _ (by omega)
  · intro x y hxy ht
    have e := four_pages (lift_valid h) hxy ht
    rw [lift_row h x, lift_row h y, card] at e
    have d := lift_nonpos h x y hxy
    omega
  · intro x y hxy ht
    have e := four_pages (lift_valid h) hxy ht
    rw [lift_row h x, lift_row h y, card] at e
    have d := lift_nonpos h x y hxy
    omega

end Eight
end Book

/-! The quadratic character supplies the conference matrix over every
finite field whose order is congruent to one modulo four. -/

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

/-- An existence statement with an explicit field cardinality. -/
theorem has_conference_of_prime_power (p e : ℕ) [Fact p.Prime] (he : e ≠ 0)
    (h : p ^ e % 4 = 1) :
    ∃ (F : Type) (_ : Fintype F) (X : F → F → ℤ), Fintype.card F = p ^ e ∧ Conference X := by
  classical
  let _ := Fintype.ofFinite (GaloisField p e)
  have hq : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  exact ⟨GaloisField p e, inferInstance, paley, hq, paley_conference (by rw [hq]; exact h)⟩

end Book

/-!
# Exact values

For each conference graph of positive order q, the eightfold construction
and the trace obstruction give R(B_{2q-1}, B_{2q+1}) = 8q+1. In particular,
the formula applies to all prime powers congruent to 1 modulo 4.
-/

namespace Book

theorem of_conference {V : Type} [Fintype V] {X : V → V → ℤ}
    (h : Conference X) (hq : 0 < Fintype.card V) :
    IsBookRamsey (2 * Fintype.card V - 1) (2 * Fintype.card V + 1)
      (8 * Fintype.card V + 1) := by
  classical
  refine ⟨?_, Eight.lower h⟩
  have u := gap_two_upper (2 * Fintype.card V + 1) (by omega) (by omega)
  rw [show 4 * (2 * Fintype.card V + 1) - 3 = 8 * Fintype.card V + 1 by omega,
      show 2 * Fintype.card V + 1 - 2 = 2 * Fintype.card V - 1 by omega] at u
  exact u

/-- Main unconditional family. -/
theorem prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 1) :
    IsBookRamsey (2 * p ^ e - 1) (2 * p ^ e + 1) (8 * p ^ e + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, fF, X, hc, hX⟩ := has_conference_of_prime_power p e he hq
  rw [← hc]
  exact of_conference hX (by rw [hc]; exact pow_pos hp.pos _)

/-- An explicit infinite subfamily. -/
theorem powers_of_five (k : ℕ) :
    IsBookRamsey (2 * 5 ^ (k+1) - 1) (2 * 5 ^ (k+1) + 1) (8 * 5 ^ (k+1) + 1) := by
  apply prime_power 5 (k + 1) (by decide) (by omega)
  rw [Nat.pow_mod, show 5 % 4 = 1 by rfl, one_pow]
  rfl

theorem value_25_27 : IsBookRamsey 25 27 105 :=
  prime_power 13 1 (by decide) (by decide) (by decide)

theorem value_33_35 : IsBookRamsey 33 35 137 :=
  prime_power 17 1 (by decide) (by decide) (by decide)

theorem value_49_51 : IsBookRamsey 49 51 201 :=
  prime_power 5 2 (by decide) (by decide) (by decide)

theorem value_57_59 : IsBookRamsey 57 59 233 :=
  prime_power 29 1 (by decide) (by decide) (by decide)

/-- This proves just the upper half of the consecutive case. -/
theorem upper_58_59 : Forces 235 58 59 := consecutive_upper 59 (by decide)

end Book

/-!
# The 410-vertex colouring

Both layers are indexed by the additive group of integers modulo 205.
The least significant bit means residue zero, and a set bit denotes red.
Multiplication by 39 reduces the 204 nonzero shifts to 12 orbits.
-/

namespace Book.W103

open Fin.CommRing

abbrev G := Fin 205

def A (x : G) : ℤ :=
  if x.val = 0 then 0 else if Nat.testBit
    0x5cf96bf08a36ba847426839b73b670590b88575b1443f5a7ce8 x.val then -1 else 1

def B (x : G) : ℤ :=
  if Nat.testBit
    0x6a1518f9f9ee1f735b64117f14c81fa6cd6d49a0289c18dda86 x.val then -1 else 1

private theorem signsA (x : G) (hx : x ≠ 0) : Sign (A x) := by
  have hv : x.val ≠ 0 := fun h => hx (Fin.ext h)
  simp only [A, ite_eq_right hv, Sign]
  split <;> simp

private theorem signsB (x : G) : Sign (B x) := by
  unfold B Sign
  split <;> simp

/-- Representatives 1, 2, 3, 4, 5, 6, 7, 8, 11, 15, 41, 82. -/
def keep (x : G) : Bool := Nat.testBit 0x4000000000200000089fe x.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked : Double.Data A B where
  diag := by decide +kernel
  symm := by decide +kernel
  signA := signsA
  signB := signsB
  sumA := by decide +kernel
  sumB := by decide +kernel
  bound := Double.by_orbits (A := A) (B := B) 39 184 (by decide +kernel) keep 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Book.W103

/-- Exact solution of the consecutive triangular book problem at n = 103. -/
theorem Book.value_102_103 : Book.IsBookRamsey 102 103 411 := by
  apply Book.Double.exact_value (n := 103) Book.W103.checked
  simp [Book.W103.G]

/-!
# The 730-vertex colouring

Both layers are indexed by the additive group of integers modulo 365.
The least significant bit means residue zero, and a set bit denotes red.
Multiplication by 19 reduces the 364 nonzero shifts to 12 orbits.
-/

namespace Book.W183

open Fin.CommRing

abbrev G := Fin 365

def A (x : G) : ℤ :=
  if x.val = 0 then 0 else if Nat.testBit
    0x45919b5c4e4f6cda8487e187fcb3829f2718d755eab40b55eabac6393e50734ff861f84856cdbc9c8eb6626880 x.val then -1 else 1

def B (x : G) : ℤ :=
  if Nat.testBit
    0x2b20897140acb61ff9e8713b7b9d99ae82b32ff47ce19496726486ada7e08915a9409e6abc20ecf0afd87ab688e x.val then -1 else 1

private theorem signsA (x : G) (hx : x ≠ 0) : Sign (A x) := by
  have hv : x.val ≠ 0 := fun h => hx (Fin.ext h)
  simp only [A, ite_eq_right hv, Sign]
  split <;> simp

private theorem signsB (x : G) : Sign (B x) := by
  unfold B Sign
  split <;> simp

/-- Representatives 1, 2, 4, 5, 7, 8, 11, 22, 25, 29, 73, 146. -/
def keep (x : G) : Bool := Nat.testBit 0x40000000000000000020000000000224009b6 x.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked : Double.Data A B where
  diag := by decide +kernel
  symm := by decide +kernel
  signA := signsA
  signB := signsB
  sumA := by decide +kernel
  sumB := by decide +kernel
  bound := Double.by_orbits (A := A) (B := B) 19 269 (by decide +kernel) keep 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Book.W183

/-- Exact solution of the consecutive triangular book problem at n = 183. -/
theorem Book.value_182_183 : Book.IsBookRamsey 182 183 731 := by
  apply Book.Double.exact_value (n := 183) Book.W183.checked
  simp [Book.W183.G]

/-!
# Integer coordinates for quartic characters

The five symbols 0,1,2,3,4 represent 0,1,i,-i,-1. Multiplication of
symbols is multiplication modulo 5. The tables below have only five
entries and make the character arithmetic completely explicit.
-/

namespace Book.Quartic
open Finset Fin.CommRing

abbrev U := Fin 5

/-- Indicator of the zero symbol. -/
def D (x : U) : ℤ := if x = 0 then 1 else 0

/-- Real and imaginary components, followed by the square character. -/
def R (x : U) : ℤ := if x = 1 then 1 else if x = 4 then -1 else 0
def I (x : U) : ℤ := if x = 2 then 1 else if x = 3 then -1 else 0
def Q (x : U) : ℤ := R (x*x)

/-- Real part of the product with the conjugate. -/
def W (a b : U) : ℤ := R a * R b + I a * I b

/-- The linear combination of Jacobi sums used in the construction. -/
def H (a b : U) : ℤ := 2 * R (a*b) + I (a*b)

def eps (e : Bool) : ℤ := if e then 1 else -1

def ux (x : U) : ℤ := if x = 0 then 0 else if x = 1 ∨ x = 3 then -1 else 1
def vx (x : U) : ℤ := if x = 0 then 0 else if x = 1 ∨ x = 2 then 1 else -1

def left (j : Bool) (x a : U) : ℤ := eps j * Q x * D a + (1 - 2 * D x) * Q a
def right (j e : Bool) (x a : U) : ℤ :=
  (D x - eps j * Q x) * D a + eps e * D x * Q a + ux x * R a + vx x * I a

def block (j e : Bool) (s a b : U) : ℤ :=
  ∑ x, (left j x a * left j (x+s) b + right j e x a * right j e (x+s) b)

theorem left_even : ∀ (j : Bool) (x a : U), left j (-x) a = left j x a := by decide +kernel
theorem left_sign : ∀ (j : Bool) (x a : U), (x ≠ 0 ∨ a ≠ 0) → left j x a = -1 ∨ left j x a = 1 := by
  decide +kernel
theorem right_sign : ∀ j e x a, right j e x a = -1 ∨ right j e x a = 1 := by decide +kernel
theorem left_sum : ∀ j a, (∑ x, left j x a) = 3 * Q a := by decide +kernel
theorem right_sum : ∀ j e a, (∑ x, right j e x a) = D a + eps e * Q a := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem horizontal : ∀ j e s a b,
    block j e s a b + block j e s b a =
    2 * ((11 * D s - 2 - 2 * eps j * Q s) * (D a * D b) +
      (eps e * D s - (2 + eps e) * eps j * Q s) * (D a * Q b + Q a * D b) +
      (1 + 5 * D s) * (Q a * Q b) + (5 * D s - 1) * W a b - Q s * H a b) := by
  decide +kernel

theorem divW : ∀ a b : U, a ≠ 0 → W a (a*b) = R b := by decide +kernel
theorem divQ : ∀ a b : U, a ≠ 0 → Q a * Q (a*b) = Q b := by decide +kernel
theorem diagW : ∀ a, W a a = 1 - D a := by decide +kernel
theorem diagQ : ∀ a, Q a * Q a = 1 - D a := by decide +kernel
theorem diagH : ∀ a, H a a = 2 * Q a := by decide +kernel
theorem scaleH : ∀ d a b : U, H (d*a) (d*b) = Q d * H a b := by decide +kernel
theorem times_i : ∀ a : U, R (2*a) = -I a ∧ I (2*a) = R a ∧ Q (2*a) = -Q a := by
  decide +kernel
theorem q_bounds : ∀ a : U, -1 ≤ Q a ∧ Q a ≤ 1 := by decide +kernel

end Book.Quartic

/-! # Correlations of an even quartic character over a finite field -/

namespace Book.Quartic
open Finset Fin.CommRing

variable {F : Type} [Field F]

structure EvenChar (c : F → U) : Prop where
  zero : c 0 = 0
  one : c 1 = 1
  nz : ∀ x, x ≠ 0 → c x ≠ 0
  mul : ∀ x y, c (x*y) = c x * c y
  neg : ∀ x, c (-x) = c x
  gen : ∃ j, c j = 2

variable [Fintype F] {c : F → U}

theorem EvenChar.sums (h : EvenChar c) :
    (∑ x, R (c x)) = 0 ∧ (∑ x, I (c x)) = 0 ∧ (∑ x, Q (c x)) = 0 := by
  obtain ⟨j,hj⟩ := h.gen
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [h.zero] at hj
    contradiction
  have move (T : U → ℤ) : (∑ x, T (2*c x)) = ∑ x, T (c x) := by
    simp_rw [← hj, ← h.mul]
    exact Equiv.sum_comp (Equiv.mulLeft₀ j hj0) (fun x => T (c x))
  have r := move R
  have i := move I
  have q := move Q
  simp_rw [fun x => (times_i x).1, sum_neg_distrib] at r
  simp_rw [fun x => (times_i x).2.1] at i
  simp_rw [fun x => (times_i x).2.2, sum_neg_distrib] at q
  omega

variable [DecidableEq F]

omit [Fintype F] in
theorem EvenChar.at_zero (h : EvenChar c) (t : F) :
    D (c t) = if t = 0 then (1 : ℤ) else 0 := by
  by_cases ht : t = 0
  · simp [ht, h.zero, D]
  · simp [ht, D, h.nz t ht]

theorem EvenChar.sumD (h : EvenChar c) : ∑ x, D (c x) = 1 := by
  simp [h.at_zero]

theorem EvenChar.sumDD (h : EvenChar c) (t : F) :
    (∑ x, D (c x) * D (c (x+t))) = D (c t) := by
  simp_rw [fun x => show D (c x) * D (c (x+t)) =
    if x = 0 then D (c t) else 0 from by
      by_cases hx : x = 0 <;> simp [hx, h.at_zero]]
  simp

theorem EvenChar.sumDQ (h : EvenChar c) (t : F) :
    (∑ x, (D (c x) * Q (c (x+t)) + Q (c x) * D (c (x+t)))) = 2 * Q (c t) := by
  have l (x : F) : D (c x) * Q (c (x+t)) = if x = 0 then Q (c t) else 0 := by
    by_cases hx : x = 0 <;> simp [hx, h.at_zero]
  have r (x : F) : Q (c x) * D (c (x+t)) = if x = -t then Q (c t) else 0 := by
    by_cases hx : x = -t
    · simp [hx, h.neg, h.at_zero]
    · simp [hx, h.at_zero, show x+t ≠ 0 from mt eq_neg_of_add_eq_zero_left hx]
  simp [l, r, sum_add_distrib, two_mul]

/-- A common proof for real-part and quadratic autocorrelation.
For t nonzero, x ↦ 1 + t/x is a permutation with 0 mapped to 1. -/
private theorem sum_auto (h : EvenChar c) (f : U → U → ℤ) (g : U → ℤ)
    (l : ∀ b, f 0 b = 0) (o : g 1 = 1)
    (diag : ∀ a, f a a = 1 - D a) (div : ∀ a b : U, a ≠ 0 → f a (a*b) = g b)
    (sum : ∑ x, g (c x) = 0) (t : F) :
    (∑ x, f (c x) (c (x+t))) = (Fintype.card F : ℤ) * D (c t) - 1 := by
  by_cases ht : t = 0
  · subst t
    simp only [add_zero, diag, sum_sub_distrib, h.sumD, sum_const, card_univ,
      nsmul_eq_mul, mul_one, h.zero, show D 0 = 1 by decide]
  let e := (Equiv.inv F).trans ((Equiv.mulLeft₀ t ht).trans (Equiv.addLeft 1))
  have step (x : F) :
      f (c x) (c (x+t)) = g (c (e x)) - D (c x) := by
    by_cases hx : x = 0
    · subst x
      simp [e, h.zero, l, h.one, o, D]
    have r : x+t = x * e x := by
      change x+t = x * (1+t*x⁻¹)
      field_simp
    rw [r, h.mul, div _ _ (h.nz _ hx), h.at_zero, ite_eq_right hx, sub_zero]
  simp_rw [step]
  rw [sum_sub_distrib, e.sum_comp (fun x => g (c x)), sum, h.sumD, h.at_zero,
    ite_eq_right ht, mul_zero]

theorem EvenChar.sumW (h : EvenChar c) (t : F) :
    (∑ x, W (c x) (c (x+t))) = (Fintype.card F : ℤ) * D (c t) - 1 :=
  sum_auto h W R (by decide +kernel) (by decide) diagW divW h.sums.1 t

theorem EvenChar.sumQQ (h : EvenChar c) (t : F) :
    (∑ x, Q (c x) * Q (c (x+t))) = (Fintype.card F : ℤ) * D (c t) - 1 :=
  sum_auto h (fun a b => Q a * Q b) Q (by decide +kernel) (by decide)
    diagQ divQ h.sums.2.2 t

def combination (c : F → U) : ℤ := ∑ x, H (c x) (c (x+1))

omit [DecidableEq F] in
theorem EvenChar.sumH (h : EvenChar c) (t : F) :
    (∑ x, H (c x) (c (x+t))) = Q (c t) * combination c := by
  by_cases ht : t = 0
  · subst t
    simp only [add_zero, diagH, ← mul_sum, h.sums.2.2, mul_zero, h.zero]
    rw [show Q 0 = 0 by decide, zero_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => H (c x) (c (x+t)))]
  unfold combination
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change H (c (t*x)) (c (t*x+t)) = _
  rw [show t*x+t = t*(x+1) by ring, h.mul, h.mul, scaleH]

end Book.Quartic

/-!
# From the character identity to a book Ramsey number

For a shift (s,t), first sum over the five positions in the first
coordinate. Reflection in the second coordinate permits symmetrizing
the two character values. The vertical sums have already been proved.
-/

namespace Book.Quartic
open Finset Fin.CommRing

variable {F : Type} [Field F]

def seqA (j : Bool) (c : F → U) (z : U × F) : ℤ := left j z.1 (c z.2)
def seqB (j e : Bool) (c : F → U) (z : U × F) : ℤ := right j e z.1 (c z.2)

variable [Fintype F] {c : F → U}

private theorem twice_corr (h : EvenChar c) (j e : Bool) (s : U) (t : F) :
    2 * Double.corr (seqA j c) (seqB j e c) (s,t) =
      ∑ y, (block j e s (c y) (c (y+t)) + block j e s (c (y+t)) (c y)) := by
  have eq : Double.corr (seqA j c) (seqB j e c) (s,t) =
      ∑ y, block j e s (c y) (c (y+t)) := by
    unfold Double.corr
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [eq, two_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subLeft (-t)) (fun y => block j e s (c y) (c (y+t)))]
  apply Finset.sum_congr rfl
  intro y _
  change block j e s (c (-t-y)) (c (-t-y+t)) = _
  rw [show -t-y+t = -y by abel, show -t-y = -(y+t) by abel, h.neg, h.neg]

theorem EvenChar.corr_formula (h : EvenChar c) (j e : Bool)
    (hc : combination c = eps j * (-4 - 2 * eps e)) (s : U) (t : F) :
    Double.corr (seqA j c) (seqB j e c) (s,t) =
     (10 * (Fintype.card F : ℤ) + 11) * D s * D (c t) -
     (2 + 2 * eps j * Q s) * D (c t) - 10 * D s + 2 * eps e * D s * Q (c t) := by
  classical
  have hv := twice_corr h j e s t
  simp_rw [horizontal] at hv
  rw [← mul_sum, mul_right_inj' (show (2:ℤ) ≠ 0 by decide)] at hv
  rw [hv, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only [← mul_sum, h.sumDD, h.sumDQ, h.sumW, h.sumQQ, h.sumH, hc]
  ring

theorem EvenChar.data (h : EvenChar c) (j e : Bool) (hc : combination c = eps j * (-4 - 2 * eps e)) :
    Double.Data (seqA j c) (seqB j e c) := by
  classical
  constructor
  · change left j 0 (c 0) = 0
    rw [h.zero]
    cases j <;> decide
  · rintro ⟨x,y⟩
    change left j (-x) (c (-y)) = left j x (c y)
    rw [h.neg, left_even]
  · rintro ⟨x,y⟩ hn
    apply left_sign j x (c y)
    by_cases hx : x = 0
    · right
      apply h.nz
      intro hy
      exact hn (Prod.ext hx hy)
    · exact Or.inl hx
  · rintro ⟨x,y⟩
    exact right_sign j e x (c y)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ y, ∑ x, left j x (c y)) = 0
    simp only [left_sum, ← mul_sum, h.sums.2.2, mul_zero]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ y, ∑ x, right j e x (c y)) = 1
    simp only [right_sum, sum_add_distrib, ← mul_sum, h.sums.2.2, h.sumD, mul_zero, add_zero]
  · rintro ⟨s,t⟩ hn
    rw [h.corr_formula j e hc]
    by_cases hs : s = 0
    · have ht : t ≠ 0 := fun ht => hn (Prod.ext hs ht)
      rw [hs, h.at_zero, ite_eq_right ht, show D 0 = 1 by decide]
      have hb := q_bounds (c t)
      cases e <;> simp only [eps, Bool.false_eq_true, ite_false, ite_true] <;> omega
    · rw [show D s = 0 by simp [D,hs], h.at_zero]
      have hb := q_bounds s
      cases j <;> simp only [eps, Bool.false_eq_true, ite_false, ite_true] <;> split <;> omega

/-- A sufficient condition in terms of a single Jacobi sum over a finite field. -/
theorem from_character (h : EvenChar c) (j e : Bool)
    (hc : combination c = eps j * (-4 - 2 * eps e)) {n : ℕ} (hn : 5 * Fintype.card F + 1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  apply Double.exact_value (h.data j e hc)
  rw [Fintype.card_prod, Fintype.card_fin]
  exact hn

end Book.Quartic

/-!
# Norm of the quartic Jacobi sum

All identities are over integers. For fixed z ≠ 0 make the substitution
x = u z, then sum first over z. At z = 0 both sums in the substitution
vanish, one of them by cancellation of the real parts.
-/

namespace Book.Quartic
open Finset Fin.CommRing

private theorem scaleW : ∀ a b d f : U, b ≠ 0 →
    W ((a*b)*(a*d)) (b*f) = Q a * W d f := by decide +kernel

private theorem invW : ∀ a b : U, a*b = 1 → Q a * W b 1 = R a := by decide +kernel
private theorem W_zero : ∀ a, W 0 a = 0 ∧ W a 0 = 0 := by decide +kernel

variable {F : Type} [Field F] [Fintype F] {c : F → U}

def jacRe (c : F → U) : ℤ := ∑ x, R (c x * c (x+1))
def jacIm (c : F → U) : ℤ := ∑ x, I (c x * c (x+1))

theorem combination_eq (c : F → U) : combination c = 2 * jacRe c + jacIm c := by
  simp only [combination, H, sum_add_distrib, ← mul_sum, jacRe, jacIm]

private theorem shift_W (h : EvenChar c) (u : F) [DecidableEq F] :
    (∑ z, W (c (z+u⁻¹)) (c (z+1))) =
       (if u = 1 then (Fintype.card F : ℤ) else 0) - 1 := by
  have eq := h.sumW (1-u⁻¹)
  rw [← Equiv.sum_comp (Equiv.addRight (u⁻¹))
    (fun z => W (c z) (c (z+(1-u⁻¹))))] at eq
  change (∑ z, W (c (z+u⁻¹)) (c (z+u⁻¹+(1-u⁻¹)))) = _ at eq
  simp_rw [show ∀ z : F, z+u⁻¹+(1-u⁻¹) = z+1 by intro z; ring] at eq
  rw [eq, h.at_zero]
  by_cases hu : u = 1
  · simp [hu]
  · have ne : 1-u⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp hu))
    simp [ne,hu]

private theorem change_ratio (h : EvenChar c) (z : F) :
    (∑ x, W (c x * c (x+1)) (c z * c (z+1))) =
    ∑ u, Q (c u) * W (c (z+u⁻¹)) (c (z+1)) := by
  by_cases hz : z = 0
  · subst z
    have at0 (u : F) : Q (c u) * W (c u⁻¹) 1 = R (c u) := by
      by_cases hu : u = 0
      · rw [hu, h.zero, show Q 0 = 0 by decide, zero_mul]
        decide
      · apply invW
        rw [← h.mul, mul_inv_cancel₀ hu, h.one]
    simp only [h.zero, zero_mul, zero_add, h.one, fun a => (W_zero a).2, at0,
      sum_const_zero, h.sums.1]
  rw [← Equiv.sum_comp (Equiv.mulRight₀ z hz)
    (fun x => W (c x * c (x+1)) (c z * c (z+1)))]
  apply Finset.sum_congr rfl
  intro u _
  change W (c (u*z) * c (u*z+1)) (c z * c (z+1)) = _
  by_cases hu : u = 0
  · simp only [hu, zero_mul, h.zero, fun a => (W_zero a).1, show Q 0 = 0 by decide]
  have fac : u*z+1 = u*(z+u⁻¹) := by rw [mul_add, mul_inv_cancel₀ hu]
  rw [fac, h.mul, h.mul, scaleW _ _ _ _ (h.nz _ hz)]

/-- Integer norm of the Jacobi sum, with no appeal to an analytic bound. -/
theorem EvenChar.norm (h : EvenChar c) :
    jacRe c ^ 2 + jacIm c ^ 2 = (Fintype.card F : ℤ) := by
  classical
  have expand : jacRe c ^ 2 + jacIm c ^ 2 =
      ∑ z, ∑ x, W (c x * c (x+1)) (c z * c (z+1)) := by
    simp only [jacRe, jacIm, W, sq, sum_add_distrib, ← sum_mul, ← mul_sum]
  rw [expand]
  simp_rw [change_ratio h]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, shift_W h, mul_sub, mul_one]
  rw [sum_sub_distrib, h.sums.2.2, sub_zero]
  simp [mul_ite, h.one, show Q 1 = 1 by decide]

end Book.Quartic

/-!
# The sign of the real part

Count x with c(x)c(x+1) = -1 in the group of fourth roots. These
indices pair off by x ↦ -1-x. The fixed point is excluded using
(i+1)² = 2i. This determines the real coordinate modulo four.
-/

namespace Book.Quartic
open Finset Fin.CommRing

private def minus (z : U) : ℤ := if z = 4 then 1 else 0

private theorem split_R : ∀ a b : U,
    2 * R (a*b) = Q a * Q b + (1 - D a - D b + D a * D b) - 4 * minus (a*b) := by
  decide +kernel

private theorem sym_minus : ∀ a b : U, minus (a*b) = minus (b*a) := by
  decide +kernel

private theorem square_two : ∀ a b d : U, b ≠ 0 → a*a = 1 → b*b = d*a → d*d = 1 := by
  decide +kernel

private theorem fixed_minus : ∀ d a : U, d*d = 1 → d*a = 1 → minus (a*a) = 0 := by
  decide +kernel

variable {F : Type} [Field F] {c : F → U}

private theorem two_character (h : EvenChar c) (ht : (2:F) ≠ 0)
    (hi : ∃ i : F, i*i = -1) : c 2 * c 2 = 1 := by
  obtain ⟨i,hi⟩ := hi
  have hn : i+1 ≠ 0 := by
    intro hi0
    have e := eq_neg_of_add_eq_zero_left hi0
    rw [e, neg_mul_neg, one_mul] at hi
    apply ht
    calc
      (2:F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := congrArg ((1:F) + ·) hi
      _ = 0 := add_neg_cancel _
  refine square_two (c i) (c (i+1)) (c 2) (h.nz _ hn) ?_ ?_
  · rw [← h.mul, hi, h.neg, h.one]
  · rw [← h.mul, ← h.mul, show (i+1)*(i+1) = 2*i by
      linear_combination hi]

variable [Fintype F]

private theorem even_negatives (h : EvenChar c) (ht : (2:F) ≠ 0)
    (hi : ∃ i : F, i*i = -1) :
    ∃ m : ℤ, (∑ x, minus (c x * c (x+1))) = 2 * m := by
  let e := Equiv.subLeft (-1 : F)
  let r := Fintype.equivFin F
  let w := fun x => minus (c x * c (x+1))
  let lower := fun x => if r x < r (e x) then w x else 0
  have ee (x : F) : e (e x) = x := sub_sub_cancel _ _
  have flip (x : F) : w (e x) = w x := by
    change minus (c (-1-x) * c (-1-x+1)) = minus (c x * c (x+1))
    rw [show -1-x+1 = -x by abel, show -1-x = -(x+1) by abel, h.neg, h.neg,
      sym_minus]
  have pair (x : F) : w x = lower x + lower (e x) := by
    unfold lower
    rw [ee, flip]
    rcases lt_trichotomy (r x) (r (e x)) with hl | he | hg
    · simp [hl, not_lt.mpr hl.le]
    · have he' : x = -1-x := r.injective he
      have ht' : 2*x = -1 := by rw [two_mul]; exact eq_sub_iff_add_eq.mp he'
      have h1 : x+1 = -x := by linear_combination ht'
      have hc : w x = 0 := by
        unfold w
        rw [h1, h.neg]
        apply fixed_minus _ _ (two_character h ht hi)
        rw [← h.mul, ht', h.neg, h.one]
      simp [he, hc]
    · simp [hg, not_lt.mpr hg.le]
  refine ⟨∑ x, lower x, ?_⟩
  change (∑ x, w x) = _
  rw [Finset.sum_congr rfl (fun x _ => pair x), sum_add_distrib,
    Equiv.sum_comp e lower, two_mul]

theorem EvenChar.real_mod (h : EvenChar c) (ht : (2:F) ≠ 0)
    (hi : ∃ i : F, i*i = -1) (hp : Fintype.card F % 8 = 1) :
    jacRe c % 4 = 3 := by
  classical
  obtain ⟨m, hm⟩ := even_negatives h ht hi
  have hshift : (∑ x : F, D (c (x+1))) = 1 :=
    (Equiv.sum_comp (Equiv.addRight (1:F)) (fun x => D (c x))).trans h.sumD
  have eq : 2 * jacRe c = (Fintype.card F : ℤ) - 3 - 8 * m := by
    unfold jacRe
    rw [mul_sum]
    simp_rw [split_R]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hm, h.sumD, hshift,
      h.sumDD, h.sumQQ, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [h.one, show D 1 = 0 by decide]
    ring
  omega

end Book.Quartic

/-!
# Select the orientation of a quartic character

Two representations of an odd prime as a sum of two squares have
the same real coordinate if both real coordinates are 3 modulo 4.
Conjugation then gives the required sign of the imaginary coordinate.
-/

namespace Book.Quartic
open Finset Fin.CommRing

theorem prime_coordinates {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    {a b c d : ℤ} (h1 : a^2+b^2 = (p:ℤ)) (h2 : c^2+d^2 = (p:ℤ))
    (ha : a % 4 = 3) (hc : c % 4 = 3) :
    c = a ∧ (d = b ∨ d = -b) := by
  have hd : d % 2 = 0 := by
    have he := congrArg (fun x : ℤ => x % 2) h2
    change (c^2+d^2) % 2 = (p:ℤ) % 2 at he
    rw [Int.add_emod, sq, sq, Int.mul_emod c, Int.mul_emod d,
      show c%2 = 1 by omega] at he
    by_contra h
    rw [show d%2 = 1 by omega] at he
    omega
  have sp := sq_pos_of_ne_zero (show a+d ≠ 0 by omega)
  have sm := sq_pos_of_ne_zero (show a-d ≠ 0 by omega)
  have pp := sq_nonneg (b+c)
  have pm := sq_nonneg (b-c)
  have prod : (a*d-c*b)*(a*d+c*b) = (p:ℤ)*(d^2-b^2) := by
    linear_combination d^2 * h1 - b^2 * h2
  have divides : (p:ℤ) ∣ (a*d-c*b)*(a*d+c*b) := ⟨_,prod⟩
  have zero : (p:ℤ)*(d^2-b^2) = 0 := by
    rw [← prod]
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd divides with hl | hr
    · have l : -(p:ℤ) < a*d-c*b := by nlinarith only [h1,h2,sp,pm]
      have r : a*d-c*b < (p:ℤ) := by nlinarith only [h1,h2,sm,pp]
      rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hl (by omega), zero_mul]
    · have l : -(p:ℤ) < a*d+c*b := by nlinarith only [h1,h2,sp,pp]
      have r : a*d+c*b < (p:ℤ) := by nlinarith only [h1,h2,sm,pm]
      rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hr (by omega), mul_zero]
  have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have db := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left ne)
  have ca : c^2 = a^2 := by omega
  have orca := sq_eq_sq_iff_eq_or_eq_neg.mp ca
  exact ⟨by omega, sq_eq_sq_iff_eq_or_eq_neg.mp db⟩

def bar (a : U) : U := a*a*a

theorem bar_mul : ∀ a b : U, bar (a*b) = bar a * bar b := by decide +kernel
theorem bar_nz : ∀ a : U, a ≠ 0 → bar a ≠ 0 := by decide +kernel
theorem bar_R : ∀ a : U, R (bar a) = R a := by decide +kernel
theorem bar_I : ∀ a : U, I (bar a) = -I a := by decide +kernel

variable {F : Type} [Field F] {c : F → U}

theorem EvenChar.conj (h : EvenChar c) : EvenChar (fun x => bar (c x)) := by
  constructor
  · rw [h.zero]
    decide
  · rw [h.one]
    decide
  · exact fun x hx => bar_nz _ (h.nz x hx)
  · intro x y
    rw [h.mul, bar_mul]
  · intro x
    rw [h.neg]
  · obtain ⟨j,hj⟩ := h.gen
    refine ⟨j*j*j, ?_⟩
    rw [h.mul, h.mul, hj]
    decide

variable [Fintype F]

theorem combination_conj (c : F → U) :
    combination (fun x => bar (c x)) = 2 * jacRe c - jacIm c := by
  rw [combination_eq]
  simp only [jacRe, jacIm, ← bar_mul, bar_R, bar_I, sum_neg_distrib, sub_eq_add_neg]

/-- An arithmetic sufficient condition over any finite field of prime order. -/
theorem from_norm (h : EvenChar c) (ht : (2:F) ≠ 0)
    (hi : ∃ i : F, i*i = -1) (hp : (Fintype.card F).Prime) (h8 : Fintype.card F % 8 = 1)
    (a b : ℤ) (ha : a%4 = 3) (hs : a^2+b^2 = (Fintype.card F : ℤ))
    (j e : Bool) (he : 2*a+b = eps j * (-4-2*eps e))
    {n : ℕ} (hn : 5 * Fintype.card F + 1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  obtain ⟨hr,him⟩ := prime_coordinates hp h8 hs h.norm ha (h.real_mod ht hi h8)
  rcases him with him | him
  · apply from_character h j e _ hn
    rw [combination_eq, hr, him, he]
  · apply from_character h.conj j e _ hn
    rw [combination_conj, hr, him]
    omega

end Book.Quartic

/-!
# Even quartic characters

A nonsquare j gives a square root i of -1 by raising j to (q-1)/4.
Use the five symbols as names for 0 and the four fourth roots of unity.
This constructs the character without choosing a generator of the field.
-/

namespace Book.Quartic
open Fin.CommRing

variable {F : Type} [Field F]

private def rootValue (i : F) (x : U) : F :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then i else if x = 3 then -i else -1

private theorem symbols : ∀ a : U, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  decide +kernel

private theorem root_mul {i : F} (hi : i * i = -1) (a b : U) :
    rootValue i (a * b) = rootValue i a * rootValue i b := by
  rcases symbols a with rfl | rfl | rfl | rfl | rfl <;>
    rcases symbols b with rfl | rfl | rfl | rfl | rfl <;>
    simp [rootValue, hi]

private theorem root_inj {i : F} (hF : ringChar F ≠ 2) (hi : i * i = -1) :
    Function.Injective (rootValue i) := by
  have hm := Ring.neg_one_ne_one_of_char_ne_two hF
  have h0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have h1 : i ≠ 1 := by
    rintro rfl
    exact hm (by simpa using hi.symm)
  have h2 : i ≠ -1 := by
    rintro rfl
    exact hm (by simpa using hi.symm)
  have h3 : -i ≠ i := mt (Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h0
  have h4 : -i ≠ 1 := mt neg_eq_iff_eq_neg.mp h2
  intro a b
  rcases symbols a with rfl | rfl | rfl | rfl | rfl <;>
    rcases symbols b with rfl | rfl | rfl | rfl | rfl <;>
    simp [rootValue, h0, h1, h2, h3, h4, hm, h0.symm, h1.symm, h2.symm, h3.symm,
      h4.symm, hm.symm]

/-- Existence over any finite field of order congruent to one modulo eight. -/
theorem even_exists_field (F : Type) [Field F] [Fintype F] (hp : Fintype.card F % 8 = 1) :
    ∃ c : F → U, EvenChar c ∧ ∃ i : F, i*i = -1 := by
  classical
  have hF : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  let k := Fintype.card F / 4
  have hk : k * 2 = Fintype.card F / 2 := by unfold k; omega
  have hk0 : k ≠ 0 := by
    have h := Fintype.one_lt_card (α := F)
    unfold k
    omega
  have he : Even k := ⟨Fintype.card F / 8, by unfold k; omega⟩
  obtain ⟨j, hj⟩ := quadraticChar_exists_neg_one hF
  let i := j ^ k
  have hi : i * i = -1 := by
    change j^k * j^k = -1
    rw [← pow_two, ← pow_mul, hk, ← quadraticChar_eq_pow_of_char_ne_two' hF, hj]
    simp
  have hs (x : F) : ∃ a, rootValue i a = x ^ k := by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, zero_pow hk0]; rfl⟩
    have h : (x ^ k) ^ 2 = 1 ∨ (x ^ k) ^ 2 = -1 := by
      rw [← pow_mul, hk]
      exact FiniteField.pow_dichotomy hF hx
    rcases h with h | h
    · rcases sq_eq_one_iff.mp h with e | e
      · exact ⟨1, e.symm⟩
      · exact ⟨4, e.symm⟩
    · rw [← hi, ← pow_two] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
      · exact ⟨2, e.symm⟩
      · exact ⟨3, e.symm⟩
  choose c hc using hs
  have inj := root_inj hF hi
  refine ⟨c, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, i, hi⟩
  · apply inj
    rw [hc, zero_pow hk0]
    rfl
  · apply inj
    rw [hc, one_pow]
    rfl
  · intro x hx heq
    exact pow_ne_zero k hx ((hc x).symm.trans <| congrArg (rootValue i) heq)
  · intro x y
    apply inj
    rw [root_mul hi, hc, hc, hc, mul_pow]
  · intro x
    apply inj
    rw [hc, hc, he.neg_pow]
  · exact ⟨j, inj (hc j)⟩

theorem even_exists (p : ℕ) [Fact p.Prime] (hp : p % 8 = 1) :
    ∃ c : ZMod p → U, EvenChar c ∧ ∃ i : ZMod p, i*i = -1 := by
  apply even_exists_field
  rw [ZMod.card]
  exact hp

end Book.Quartic

/-!
# Two prime quadratic families

These are the prime families in the public manuscript on quartic-coset
constructions (github.com/nihilist-narwhal/book-ramsey-5q). The proof
below derives the required Jacobi sum and proves both Ramsey bounds for
every integer parameter satisfying primality. It makes no assumption
that either quadratic polynomial produces infinitely many primes.
-/

namespace Book
open Quartic

/-- Prime-order criterion, with the Jacobi sum eliminated from the hypotheses. -/
theorem quartic_prime (p : ℕ) (hp : p.Prime) (hp8 : p%8 = 1) (a b : ℤ)
    (ha : a%4 = 3) (hs : a^2+b^2 = (p:ℤ))
    (hl : 2*a+b = -6 ∨ 2*a+b = -2 ∨ 2*a+b = 2 ∨ 2*a+b = 6)
    {n : ℕ} (hn : 5*p+1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,h,hi⟩ := even_exists p hp8
  have ht : (2:ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    have := hp.two_le
    intro he
    have := Nat.le_of_dvd (by decide : 0 < 2) he
    omega
  obtain ⟨j,e,he⟩ : ∃ j e, 2*a+b = eps j * (-4-2*eps e) := by
    rcases hl with hl|hl|hl|hl
    · exact ⟨true,true,hl⟩
    · exact ⟨true,false,hl⟩
    · exact ⟨false,false,hl⟩
    · exact ⟨false,true,hl⟩
  exact from_norm h ht hi (by rwa [ZMod.card]) (by rwa [ZMod.card])
    a b ha (by rwa [ZMod.card]) j e he (by rwa [ZMod.card])

private theorem mod_eight {p : ℕ} {a : ℤ} (k : ℤ) (ha : a%4 = 3)
    (hs : a^2 + (4*k)^2 = (p:ℤ)) : p % 8 = 1 := by
  obtain ⟨m,hm⟩ : ∃ m : ℤ, a = 4*m-1 := ⟨(a+1)/4, by omega⟩
  have eq : (p:ℤ) = 8*(2*m^2-m+2*k^2)+1 := by rw [← hs, hm]; ring
  omega

/-- For every prime p = 20k² - 4k + 1 or 20k² - 12k + 9, both bounds
for R(B_{(5p-1)/2}, B_{(5p+1)/2}) are proved. The parameter k may be negative. -/
theorem quartic_families (k : ℤ) (p : ℕ) (hp : p.Prime)
    (hk : (p:ℤ) = 20*k^2-4*k+1 ∨ (p:ℤ) = 20*k^2-12*k+9) :
    IsBookRamsey ((5*p-1)/2) ((5*p+1)/2) (10*p+1) := by
  obtain ⟨a,b,ha,hs,hl,h8⟩ :
      ∃ a b : ℤ, a%4 = 3 ∧ a^2+b^2 = (p:ℤ) ∧
      (2*a+b = -6 ∨ 2*a+b = -2 ∨ 2*a+b = 2 ∨ 2*a+b = 6) ∧ p%8 = 1 := by
    rcases hk with hk | hk
    · by_cases he : k % 2 = 0
      · refine ⟨2*k-1,-4*k,by omega,by rw [hk]; ring,by omega,?_⟩
        exact mod_eight (a:=2*k-1) k (by omega) (by rw [hk]; ring)
      · refine ⟨1-2*k,4*k,by omega,by rw [hk]; ring,by omega,?_⟩
        exact mod_eight (a:=1-2*k) k (by omega) (by rw [hk]; ring)
    · by_cases he : k % 2 = 0
      · refine ⟨3-2*k,4*k,by omega,by rw [hk]; ring,by omega,?_⟩
        exact mod_eight (a:=3-2*k) k (by omega) (by rw [hk]; ring)
      · refine ⟨2*k-3,-4*k,by omega,by rw [hk]; ring,by omega,?_⟩
        exact mod_eight (a:=2*k-3) k (by omega) (by rw [hk]; ring)
  have e := quartic_prime p hp h8 a b ha hs hl (n:=(5*p+1)/2) (by omega)
  rw [show (5*p+1)/2-1 = (5*p-1)/2 by omega,
      show 4*((5*p+1)/2)-1 = 10*p+1 by omega] at e
  exact e

set_option maxRecDepth 10000

/-- Independent derivations of the two explicit-certificate cases. -/
theorem arithmetic_102_103 : IsBookRamsey 102 103 411 :=
  quartic_families (-1) 41 (by decide +kernel) (by decide)

theorem arithmetic_182_183 : IsBookRamsey 182 183 731 :=
  quartic_families 2 73 (by decide +kernel) (by decide)

theorem value_222_223 : IsBookRamsey 222 223 891 :=
  quartic_families (-2) 89 (by decide +kernel) (by decide)

theorem value_282_283 : IsBookRamsey 282 283 1131 :=
  quartic_families (-2) 113 (by decide +kernel) (by decide)

theorem value_482_483 : IsBookRamsey 482 483 1931 :=
  quartic_families (-3) 193 (by decide +kernel) (by decide)

theorem value_702_703 : IsBookRamsey 702 703 2811 :=
  quartic_families 4 281 (by decide +kernel) (by decide)

theorem value_842_843 : IsBookRamsey 842 843 3371 :=
  quartic_families (-4) 337 (by decide +kernel) (by decide)

theorem value_1122_1123 : IsBookRamsey 1122 1123 4491 :=
  quartic_families 5 449 (by decide +kernel) (by decide)

theorem value_1422_1423 : IsBookRamsey 1422 1423 5691 :=
  quartic_families (-5) 569 (by decide +kernel) (by decide)

end Book

/-!
# Two layers for books differing by two pages

Use the even-order complement-block criterion, cf. the public manuscript
github.com/nihilist-narwhal/book-ramsey-offdiag, Theorem 5.
Here the two diagonals are +1 and -1. Both are retained when computing
inner products. Subtracting twice the diagonal leaves every row sum at 2.
A rotation of the connection sets therefore needs just one inequality.
-/

namespace Book.Double
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {A B : G → ℤ}

structure GapData (A B : G → ℤ) : Prop where
  diag : A 0 = 1
  symm : ∀ z, A (-z) = A z
  signA : ∀ z, Sign (A z)
  signB : ∀ z, Sign (B z)
  sumA : ∑ z, A z = 2
  sumB : ∑ z, B z = 2
  bound : ∀ d, d ≠ 0 → corr A B d ≤ 0

theorem GapData.row_eq (h : GapData A B) (x : Bool × G) :
    row (K A B) x = 2 + 2 * K A B x x := by
  rcases x with ⟨i,x⟩
  unfold row
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases i
  · change (∑ z, B (z - x)) + (∑ z, A (z - x)) = 2 + 2 * A (x - x)
    rw [show (∑ z, B (z - x)) = 2 from ((Equiv.subRight x).sum_comp B).trans h.sumB,
      show (∑ z, A (z - x)) = 2 from ((Equiv.subRight x).sum_comp A).trans h.sumA,
      sub_self, h.diag]
    decide
  · change (∑ z, -A (x - z)) + (∑ z, B (x - z)) = 2 + 2 * -A (x - x)
    rw [Finset.sum_neg_distrib,
      show (∑ z, A (x - z)) = 2 from ((Equiv.subLeft x).sum_comp A).trans h.sumA,
      show (∑ z, B (x - z)) = 2 from ((Equiv.subLeft x).sum_comp B).trans h.sumB,
      sub_self, h.diag]
    decide

/-- A full exact-value criterion with no restriction to cyclic groups. -/
theorem gap_exact (h : GapData A B) {n : ℕ} (hn : Fintype.card G + 2 = 2*n)
    (h3 : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have hc : Fintype.card (Bool × G) + 4 = 4*n := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have hv : Valid (K A B) := valid_of h.symm (fun z _ => h.signA z) h.signB
  refine ⟨gap_two_upper n h3 he, fun m hm => ?_⟩
  apply witness hv _ _ (by omega)
  · intro x y hxy hxy'
    have pages_eq := four_pages hv hxy hxy'
    have hd := dot_le_of h.bound x y hxy
    rw [h.row_eq, h.row_eq] at pages_eq
    omega
  · intro x y hxy hxy'
    have pages_eq := four_pages hv hxy hxy'
    have hd := dot_le_of h.bound x y hxy
    rw [h.row_eq, h.row_eq] at pages_eq
    omega

end Book.Double

namespace Book.EvenPair
open Finset

/-- Least significant bit at zero. A set bit means -1. -/
def word (w i : ℕ) : ℤ := if w.testBit i then -1 else 1

private theorem sign_word (w i : ℕ) : Sign (word w i) := by
  unfold word Sign
  split <;> simp

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The index encodes a tuple of residues as one bit position. Each
conjunct is checked in the kernel, with no premise from a search program. -/
abbrev Check (idx : G → ℕ) (a b : ℕ) : Prop :=
  let A : G → ℤ := fun x => word a (idx x)
  let B : G → ℤ := fun x => word b (idx x)
  A 0 = 1 ∧ (∀ z, A (-z) = A z) ∧
  (∑ z, A z) = 2 ∧ (∑ z, B z) = 2 ∧
  (∀ d, d ≠ 0 → Double.corr A B d ≤ 0)

theorem of_index (n : ℕ) (idx : G → ℕ) (a b : ℕ) (h : Check idx a b)
    (hm : Fintype.card G + 2 = 2*n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  rcases h with ⟨hd, hs, ha, hb, hc⟩
  have data : Double.GapData (fun x => word a (idx x)) (fun x => word b (idx x)) :=
    ⟨hd,hs,fun z => sign_word a (idx z),fun z => sign_word b (idx z),ha,hb,hc⟩
  exact Double.gap_exact data hm hn he

theorem of_words (n m : ℕ) [NeZero m] (a b : ℕ) (h : Check (@Fin.val m) a b)
    (hm : m+2 = 2*n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) :=
  of_index n (@Fin.val m) a b h (by rwa [Fintype.card_fin]) hn he

def index3 {p q r : ℕ} (x : Fin p × Fin q × Fin r) : ℕ :=
  x.1.val + p * x.2.1.val + (p*q) * x.2.2.val

theorem of_product (n p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] (a b : ℕ)
    (h : Check (@index3 p q r) a b)
    (hm : p*(q*r)+2 = 2*n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) :=
  of_index n (@index3 p q r) a b h
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact hm) hn he

end Book.EvenPair

/-!
# Explicit lower-bound certificates and exact values for a gap of two

For each n, the two hexadecimal words have 2n-2 positions.
Position zero is the least significant bit, a set bit means -1.
These words are the only search output used in the formal proof.
-/

namespace Book

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem value_30_32 : IsBookRamsey 30 32 125 :=
  EvenPair.of_words 32 62 0x272720d775827272 0x3ddb28a0a3d207ca
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_32_34 : IsBookRamsey 32 34 133 :=
  EvenPair.of_words 34 66 0xc66a16dddb42b318 0xf8cfb02eaf493814
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_34_36 : IsBookRamsey 34 36 141 :=
  EvenPair.of_words 36 70 0x353f14cb0069947e56 0x279fc30add51b30b08
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_36_38 : IsBookRamsey 36 38 149 :=
  EvenPair.of_words 38 74 0x3b0d9f52104257cd86e 0x7b5c32c54588b7a1dc
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_38_40 : IsBookRamsey 38 40 157 :=
  EvenPair.of_words 40 78 0x233c145a77772d141e62 0x1048764c8a5697f077ce
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_40_42 : IsBookRamsey 40 42 165 :=
  EvenPair.of_words 42 82 0x87132bfca529fea64708 0x2c8aa9f09344e3e46f61c
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_42_44 : IsBookRamsey 42 44 173 :=
  EvenPair.of_words 44 86 0x2ad24633db226de63125aa 0x5bbc2fc2e448015cf1e3e
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_43_45 : IsBookRamsey 43 45 177 :=
  EvenPair.of_words 45 88 0x5b9ac7c815935027c6b3b4 0x1cc52693c6042febdd5c58
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_44_46 : IsBookRamsey 44 46 181 :=
  EvenPair.of_words 46 90 0x178dee0ad92024da83bd8f4 0x121de7cda0d586a28cfca8c
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_46_48 : IsBookRamsey 46 48 189 :=
  EvenPair.of_words 48 94 0x9f273d588594d08d5e727c8 0x1ecb50bcbe885d11030dcb3e
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_48_50 : IsBookRamsey 48 50 197 :=
  EvenPair.of_product 50 7 7 2 0xea7974f2b90096199330d2fe 0x1c64ad29b1efc0c8a50a661fe
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_50_52 : IsBookRamsey 50 52 205 :=
  EvenPair.of_words 52 102 0x1a7c6c4f74ca002997791b1f2c 0x11b2a0a7887ea94f6dc4178bac
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_52_54 : IsBookRamsey 52 54 213 :=
  EvenPair.of_words 54 106 0x2ce26f50dbe140143ed857b239a 0x2fadcd3ce670a816a6e81c49a38
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_54_56 : IsBookRamsey 54 56 221 :=
  EvenPair.of_words 56 110 0x2db97180ed748550975b80c74eda 0x20e223441be81e32c9687cdcdebb
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_56_58 : IsBookRamsey 56 58 229 :=
  EvenPair.of_words 58 114 0x2eef086d3628958d48a365b087bba 0x31660f1caa0b07f2538c07c89dbd7
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_58_60 : IsBookRamsey 58 60 237 :=
  EvenPair.of_words 60 118 0x8d457c914a7e6e3b3f29449f51588 0xfad4dc6c09d691f7b2478318740b6
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_60_62 : IsBookRamsey 60 62 245 :=
  EvenPair.of_words 62 122 0x174fb0c6afd21b0006c25fab186f974 0x29bc2e4a9a383199ab89b535ea4439e
    (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-!
# A parity obstruction for conference graph lifts

Write H for a symmetric sign Hadamard matrix of order t, and C for any
zero-diagonal symmetric sign matrix. For an even gap k put
K = C + diag(C 1 - k). If HK + KH has no off-diagonal entries then
t + 2k is congruent to 4 modulo 8, provided 4 divides t.

The application concerns H ⊗ P + C ⊗ I with P the balanced Seidel
matrix of a conference graph. This is the unbordered model with a
conference graph core. No regularity assumption is made on C.
The sum, correlation and page-count identities are also used in the
sharper bound for a gap of two.
-/

namespace Book.Barrier
open Finset

variable {I : Type} [Fintype I] {H C K : I → I → ℤ}

structure Signed (H : I → I → ℤ) : Prop where
  symm : ∀ i j, H i j = H j i
  sign : ∀ i j, Sign (H i j)

structure Hadamard (H : I → I → ℤ) : Prop extends Signed H where
  orth : ∀ i j, i ≠ j → dot H i j = 0

private theorem Hadamard.square [DecidableEq I] (h : Hadamard H) (i j : I) :
    dot H i j = if i = j then (Fintype.card I : ℤ) else 0 := by
  by_cases hij : i = j
  · subst j
    have hs (r : I) : H i r * H i r = 1 := by
      rcases h.sign i r with e | e <;> norm_num [e]
    simp [dot, hs]
  · simp [hij, h.orth i j hij]

/-- Entries of the anticommutator of two symmetric matrices. -/
def cross (H K : I → I → ℤ) (i j : I) : ℤ :=
  (∑ r, H i r * K j r) + (∑ r, K i r * H j r)

private theorem commute (h : Hadamard H) (hs : ∀ i j, K i j = K j i) (i j : I) :
    (∑ r, H i r * cross H K j r) = ∑ r, H j r * cross H K i r := by
  classical
  have term (u v : I) :
      (∑ r, H u r * cross H K v r) =
        (∑ r, ∑ s, H u r * K r s * H v s) + K v u * Fintype.card I := by
    simp only [cross, mul_add, sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro r _
      rw [mul_sum]
      exact sum_congr rfl (fun s _ => by ring)
    · simp_rw [mul_sum]
      rw [sum_comm]
      have ht (s : I) :
          (∑ r, H u r * (K v s * H r s)) =
            K v s * (if u = s then (Fintype.card I : ℤ) else 0) := by
        rw [← h.square]
        unfold dot
        rw [mul_sum]
        exact sum_congr rfl (fun r _ => by rw [h.symm r s]; ring)
      simp_rw [ht]
      simp
  rw [term, term, hs j i, sum_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  exact sum_congr rfl (fun r _ => by rw [hs r s]; ring)

/-- The anticommutator commutes with H. If it is diagonal, all its
diagonal entries agree because every entry of H is nonzero. -/
private theorem scalar [DecidableEq I] (h : Hadamard H) (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, i ≠ j → cross H K i j = 0) (x : I) :
    ∀ i j, cross H K i j = if i = j then cross H K x x else 0 := by
  have diag (u v : I) : cross H K u v = if u = v then cross H K u u else 0 := by
    by_cases e : u = v
    · simp [e]
    · simp [e, hz u v e]
  have term (u v : I) :
      (∑ r, H u r * cross H K v r) = H u v * cross H K v v := by
    calc
      _ = ∑ r, H u r * (if v = r then cross H K v v else 0) :=
          sum_congr rfl (fun r _ => by rw [diag v r])
      _ = _ := by simp
  intro i j
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    have d := commute h hs x i
    rw [term, term, h.symm i x] at d
    rcases h.sign x i with a | a <;> rw [a] at d <;> omega
  · simp [e, hz i j e]

theorem mod_sum (m : ℤ) (f g : I → ℤ) (e : ∀ i, f i % m = g i % m) :
    (∑ i, f i) % m = (∑ i, g i) % m := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Int.add_emod, e, ih, ← Int.add_emod]

private theorem square_mod_two (x : ℤ) : x*x % 2 = x % 2 := by
  rw [Int.mul_emod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h] <;> decide

private theorem odd_square (x : ℤ) (h : x % 2 = 1) : x*x % 8 = 1 := by
  rw [Int.mul_emod]
  rcases show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega with
    e | e | e | e <;> rw [e] <;> decide

theorem row_square (M : I → I → ℤ) (hs : ∀ i j, M i j = M j i) (i : I) :
    row (dot M) i = ∑ j, M i j * row M j := by
  unfold dot row
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl (fun r _ => by rw [hs r j])

/-- Over the two-element field, the row-sum vector of a symmetric matrix
is the diagonal of its square. If constant, this vector is unchanged on
applying the matrix again. -/
private theorem square_parity (L : I → I → ℤ) (hs : ∀ i j, L i j = L j i)
    (s : ℤ) (h : ∀ i, dot L i i % 2 = s % 2) (x : I) :
    row (dot L) x % 2 = s % 2 := by
  have hr (i : I) : row L i % 2 = s % 2 := by
    rw [← h i]
    exact mod_sum 2 (L i) (fun j => L i j * L i j) (fun j => (square_mod_two _).symm)
  rw [row_square L hs]
  calc
    _ = (∑ j, L x j * s) % 2 := mod_sum 2 _ _ (fun j => by
      rw [Int.mul_emod, hr, ← Int.mul_emod])
    _ = _ := by
      rw [← sum_mul]
      change row L x * s % 2 = s % 2
      rw [Int.mul_emod, hr, ← Int.mul_emod, square_mod_two]

private theorem total_mod_four (hv : Valid C) (hz : ∀ i, C i i = 0)
    (ht : (Fintype.card I : ℤ) % 4 = 0) : (∑ i, row C i) % 4 = 0 := by
  classical
  let ord := Fintype.equivFin I
  let a : I → I → ℤ := fun i j => if C i j = 1 then 1 else 0
  let f : I → I → ℤ := fun i j => if ord i < ord j then a i j else 0
  have split_edge (i j : I) : a i j = f i j + f j i := by
    by_cases e : i = j
    · subst j
      simp [a, f, hz]
    rcases lt_or_gt_of_ne (ord.injective.ne e) with h | h
    · simp [f, h, not_lt.mpr h.le]
    · simp [a, f, h, not_lt.mpr h.le, hv.1 j i]
  have twice : (∑ i, ∑ j, a i j) = 2 * (∑ i, ∑ j, f i j) := by
    simp_rw [split_edge, sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i), two_mul]
  have count (i) : row C i = 2 * (∑ j, a i j) - ((Fintype.card I : ℤ) - 1) := by
    have e : 2 * (∑ j, a i j) = row C i + Fintype.card I - 1 := degree_eq hv hz i
    omega
  simp_rw [count]
  rw [sum_sub_distrib, ← mul_sum, twice, sum_const, card_univ, nsmul_eq_mul]
  have rem : (Fintype.card I : ℤ) * (Fintype.card I - 1 : ℤ) % 4 = 0 := by
    rw [Int.mul_emod, ht, zero_mul]
    decide
  omega

private theorem odd_factor {x y : ℤ} (hx : x % 2 = 1) (hy : y % 4 = 0) :
    (x * y) % 8 = y % 8 := by
  rw [Int.mul_emod]
  rcases show y % 8 = 0 ∨ y % 8 = 4 by omega with h | h <;> rw [h] <;> omega

private theorem even_factor {x y : ℤ} (hx : x % 2 = 0) (hy : y % 4 = 0) :
    (x * y) % 8 = 0 := by
  rw [Int.mul_emod]
  rcases show y % 8 = 0 ∨ y % 8 = 4 by omega with h | h <;> rw [h] <;> omega

private theorem even_residue {k : ℤ} (hk : k % 2 = 0) :
    ((2-k)*(2-k) + 2*k) % 8 = 4 := by
  rw [Int.add_emod, Int.mul_emod]
  rcases show (2-k)%8 = 0 ∨ (2-k)%8 = 2 ∨ (2-k)%8 = 4 ∨ (2-k)%8 = 6 by omega with
    e | e | e | e <;> rw [e] <;> omega

section Adjusted

variable [DecidableEq I]

/-- Inserting the adjusted row sums on the diagonal of C. -/
def adjusted (C : I → I → ℤ) (k : ℤ) (i j : I) : ℤ :=
  C i j + if i = j then row C i - k else 0

private theorem adj_symm (hv : Valid C) (k : ℤ) (i j : I) :
    adjusted C k i j = adjusted C k j i := by
  by_cases e : i = j
  · rw [e]
  · simp [adjusted, hv.1 i j, e, Ne.symm e]

private theorem adj_row (C : I → I → ℤ) (k : ℤ) (i : I) :
    row (adjusted C k) i = 2 * row C i - k := by
  simp [row, adjusted, sum_add_distrib]
  ring

private theorem adj_odd (hv : Valid C) (hz : ∀ i, C i i = 0)
    (ht : (Fintype.card I : ℤ) % 4 = 0) {k : ℤ} (hk : k % 2 = 0) (i j : I) :
    adjusted C k i j % 2 = 1 := by
  by_cases e : i = j
  · subst j
    simp only [adjusted, hz, ↓reduceIte]
    have := degree_eq hv hz i
    omega
  · rcases hv.2 i j e with a | a <;> norm_num [adjusted, e, a]

/-- K² 1 has the same residue in every coordinate, even when C has
varying row sums. The handshake lemma controls the correction term. -/
private theorem adj_square_sum (hv : Valid C) (hz : ∀ i, C i i = 0)
    (ht : (Fintype.card I : ℤ) % 4 = 0) {k : ℤ} (hk : k % 2 = 0) (i : I) :
    row (dot (adjusted C k)) i % 8 = (2-k)*(2-k) % 8 := by
  have hr (j : I) : 2*(row C j - 1) % 4 = 0 := by
    have := degree_eq hv hz j
    omega
  have hs : (∑ j, 2*(row C j - 1)) % 8 = 0 := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have := total_mod_four hv hz ht
    omega
  have term (j : I) :
      adjusted C k i j * row (adjusted C k) j % 8 =
      (adjusted C k i j * (2-k) + 2*(row C j - 1)) % 8 := by
    rw [adj_row, show 2 * row C j - k = 2-k + 2*(row C j - 1) by ring,
      mul_add, Int.add_emod, odd_factor (adj_odd hv hz ht hk i j) (hr j), ← Int.add_emod]
  rw [row_square _ (adj_symm hv k), mod_sum 8 _ _ term, sum_add_distrib, ← sum_mul]
  change (row (adjusted C k) i * (2-k) + (∑ j, 2*(row C j - 1))) % 8 = _
  have zero := even_factor (x := 2-k) (by omega) (hr i)
  rw [adj_row, show (2*row C i-k)*(2-k) = (2-k)*(2-k) + (2-k)*(2*(row C i-1)) by ring]
  omega

/-- A universal obstruction for the unbordered conference graph model.
Only the off-diagonal equations are assumed. -/
theorem necessary_congruence [Nonempty I] (h : Hadamard H)
    (hv : Valid C) (hz : ∀ i, C i i = 0) (ht : (Fintype.card I : ℤ) % 4 = 0)
    {k : ℤ} (hk : k % 2 = 0)
    (he : ∀ i j, i ≠ j → cross H (adjusted C k) i j = 0) :
    ((Fintype.card I : ℤ) + 2*k) % 8 = 4 := by
  obtain ⟨x⟩ := ‹Nonempty I›
  let A := adjusted C k
  let L (i j : I) := (H i j + A i j) / 2
  have ha (i j : I) : A i j % 2 = 1 := adj_odd hv hz ht hk i j
  have has (i j : I) : A i j = A j i := adj_symm hv k i j
  have hl (i j : I) : 2 * L i j = H i j + A i j := by
    unfold L
    have := ha i j
    rcases h.sign i j with e | e <;> omega
  have hls (i j : I) : L i j = L j i := by
    unfold L
    rw [h.symm i j, has i j]
  have sc := scalar h has he x
  have eq (i j : I) :
      4 * dot L i j = dot H i j + dot A i j + cross H A i j := by
    unfold dot cross
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [show 4 * (L i r * L j r) = 2 * L i r * (2 * L j r) by ring, hl, hl]
    ring
  have main (i : I) : (4 * dot L i i) % 8 =
      (2 * (Fintype.card I : ℤ) + cross H A x x) % 8 := by
    have d : dot A i i % 8 = (Fintype.card I : ℤ) % 8 := by
      unfold dot
      rw [mod_sum 8 _ (fun _ => 1) (fun j => odd_square _ (ha i j))]
      simp
    rw [eq, h.square, sc]
    simp only [↓reduceIte]
    omega
  have same (i) : dot L i i % 2 = dot L x x % 2 := by
    have := main i
    have := main x
    omega
  have tot : 4 * row (dot L) x = Fintype.card I + row (dot A) x + cross H A x x := by
    unfold row
    rw [mul_sum]
    have sum_cross : (∑ j, cross H A x j) = cross H A x x := by
      calc
        _ = ∑ j, if x = j then cross H A x x else 0 := sum_congr rfl (fun j _ => sc x j)
        _ = _ := by simp
    simp only [eq, h.square, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_cross]
  have hr : row (dot A) x % 8 = (2-k)*(2-k) % 8 := adj_square_sum hv hz ht hk x
  have hp := square_parity L hls (dot L x x) same x
  have hx := main x
  have hres := even_residue hk
  omega

end Adjusted

section Core

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℤ}

/-- The unbordered lift H ⊗ P + C ⊗ I. -/
def tensor (H C : I → I → ℤ) (P : V → V → ℤ) (u v : I × V) : ℤ :=
  H u.1 v.1 * P u.2 v.2 + if u.2 = v.2 then C u.1 v.1 else 0

/-- Positive entries give blue edges. -/
def colors (H C : I → I → ℤ) (P : V → V → ℤ) (u v : I × V) : Bool :=
  decide (tensor H C P u v = 1)

omit [Fintype I] in
theorem tensor_valid (h : Signed H) (hv : Valid C) (hp : Conference P) :
    Valid (tensor H C P) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩
    simp only [tensor, h.symm i j, hv.1 i j, hp.valid.1 x y, eq_comm (a := x) (b := y)]
  · rintro ⟨i,x⟩ ⟨j,y⟩ hne
    by_cases e : x = y
    · subst y
      have hij : i ≠ j := fun he => hne (Prod.ext he rfl)
      simpa [tensor, hp.diag] using hv.2 i j hij
    · rcases h.sign i j with a | a <;>
        rcases hp.valid.2 x y e with b | b <;> simp [Sign, tensor, e, a, b]

omit [Fintype I] in
private theorem tensor_diag (H : I → I → ℤ) (hz : ∀ i, C i i = 0)
    (hp : Conference P) (u : I × V) : tensor H C P u u = 0 := by
  simp [tensor, hp.diag, hz]

theorem tensor_row (H C : I → I → ℤ) (hp : Conference P) (i : I) (x : V) :
    row (tensor H C P) (i,x) = row C i := by
  have hx : ∑ z, P x z = 0 := hp.balanced x
  unfold row
  rw [Fintype.sum_prod_type]
  simp [tensor, sum_add_distrib, ← mul_sum, hx]

theorem tensor_dot (H C : I → I → ℤ) (hp : Conference P) (i j : I) (x y : V) :
    dot (tensor H C P) (i,x) (j,y) =
      dot H i j * dot P x y + cross H C i j * P x y +
      (if x = y then dot C i j else 0) := by
  have term (r : I) (z : V) :
      tensor H C P (i,x) (r,z) * tensor H C P (j,y) (r,z) =
        H i r * H j r * (P x z * P y z) +
        (if y = z then H i r * C j r * P x z else 0) +
        (if x = z then C i r * H j r * P y z else 0) +
        (if x = z then (if z = y then C i r * C j r else 0) else 0) := by
    by_cases a : x = z <;> by_cases b : y = z <;>
      simp [tensor, a, b, eq_comm (a := z) (b := y)] <;> ring
  unfold dot
  rw [Fintype.sum_prod_type]
  simp only [term, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte,
    ← sum_mul, hp.valid.1 y x]
  by_cases e : x = y
  · simp only [e, ↓reduceIte, hp.diag, mul_zero, add_zero]
  · simp only [e, ↓reduceIte, sum_const_zero, add_zero, cross]
    ring

private theorem adj_cross [DecidableEq I] (h : Signed H) (C : I → I → ℤ)
    (k : ℤ) (i j : I) :
    cross H (adjusted C k) i j =
      cross H C i j + H i j * (row C i + row C j - 2*k) := by
  simp only [cross, adjusted, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [h.symm j i]
  ring

omit [DecidableEq V] in
private theorem core_sign [Nontrivial V] (hp : Conference P) (s : ℤ) (hs : Sign s) :
    ∃ x y, x ≠ y ∧ P x y = s := by
  classical
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  by_contra! he
  have e (y : V) : P x y = (if x = y then s else 0) - s := by
    by_cases hxy : x = y
    · simp [hxy, hp.diag]
    have no := he x y hxy
    rw [ite_eq_right hxy]
    rcases hp.valid.2 x y hxy with a | a <;> rcases hs with b | b <;> omega
  have hz : ∑ z, P x z = 0 := hp.balanced x
  simp_rw [e] at hz
  rw [sum_sub_distrib, sum_ite_eq, sum_const, card_univ, nsmul_eq_mul] at hz
  simp only [mem_univ, ↓reduceIte] at hz
  have := Fintype.one_lt_card (α := V)
  rcases hs with h | h <;> rw [h] at hz <;> omega

theorem necessary_ineq (h : Signed H) (hv : Valid C) (hz : ∀ i, C i i = 0)
    (hp : Conference P) {a b : ℕ}
    (order : Fintype.card I * Fintype.card V = 2 * (a + b))
    (avoids : ¬(Contains (colors H C P) false a ∨ Contains (colors H C P) true b))
    (u v : I × V) (hne : u ≠ v) :
    dot (tensor H C P) u v + tensor H C P u v *
      (row (tensor H C P) u + row (tensor H C P) v - 2 * ((b : ℤ) - a)) ≤ 0 := by
  classical
  have hs := tensor_valid h hv hp
  have rep (r s : I × V) (hr : r ≠ s) : tensor H C P r s = val (colors H C P r s) := by
    rcases hs.2 r s hr with e | e <;> norm_num [colors, val, e]
  rcases hs.2 u v hne with e | e
  · have hc : (pages (tensor H C P) (-1) u v).card < a := by
      by_contra! hx
      exact avoids (Or.inl ((contains_iff rep false a).mpr ⟨u,v,hne,e,hx⟩))
    have eq := four_pages hs hne e
    rw [tensor_diag H hz hp, tensor_diag H hz hp, Fintype.card_prod, order] at eq
    rw [e]
    omega
  · have hc : (pages (tensor H C P) 1 u v).card < b := by
      by_contra! hx
      exact avoids (Or.inr ((contains_iff rep true b).mpr ⟨u,v,hne,e,hx⟩))
    have eq := four_pages hs hne e
    rw [tensor_diag H hz hp, tensor_diag H hz hp, Fintype.card_prod, order] at eq
    rw [e]
    omega

theorem cross_bound [DecidableEq I] [Nontrivial V] (h : Signed H)
    (hv : Valid C) (hz : ∀ i, C i i = 0) (hp : Conference P) {a b : ℕ}
    (order : Fintype.card I * Fintype.card V = 2 * (a + b))
    (avoids : ¬(Contains (colors H C P) false a ∨ Contains (colors H C P) true b))
    {i j : I} (hij : i ≠ j) (s : ℤ) (hs : Sign s) :
    cross H (adjusted C ((b : ℤ) - a)) i j * s ≤ dot H i j := by
  obtain ⟨x,y,hxy,e⟩ := core_sign hp s hs
  have ineq := necessary_ineq h hv hz hp order avoids (i,x) (j,y)
    (fun he => hij (congrArg Prod.fst he))
  have edge : tensor H C P (i,x) (j,y) = H i j * P x y := by simp [tensor, hxy]
  rw [tensor_dot H C hp, hp.corr x y hxy, ite_eq_right hxy, tensor_row H C hp,
    tensor_row H C hp, edge, e] at ineq
  rw [adj_cross h C]
  linear_combination ineq

omit [DecidableEq V] in
theorem sizes [Nontrivial V] (hp : Conference P) {a b : ℕ}
    (ha : a % 2 = 0) (hb : b % 2 = 0)
    (order : Fintype.card I * Fintype.card V = 2 * (a + b)) :
    (Fintype.card V : ℤ) % 2 = 1 ∧ (Fintype.card I : ℤ) % 4 = 0 := by
  classical
  have odd : (Fintype.card V : ℤ) % 2 = 1 := by
    obtain ⟨x, _, _⟩ := exists_pair_ne V
    have he := degree_eq hp.valid hp.diag x
    rw [hp.balanced] at he
    omega
  have prod : (Fintype.card I : ℤ) * Fintype.card V = 2 * ((a : ℤ) + b) := by
    exact_mod_cast order
  have ht : (Fintype.card I : ℤ) % 4 = 0 := by
    have h4 : (Fintype.card I : ℤ) * Fintype.card V % 4 = 0 := by omega
    rw [Int.mul_emod] at h4
    rcases show (Fintype.card V : ℤ) % 4 = 1 ∨ (Fintype.card V : ℤ) % 4 = 3 by
      omega with e | e <;> rw [e] at h4 <;> omega
  exact ⟨odd, ht⟩

/-- At the order 2(a+b), every such coloring contains a forbidden book
if both page counts are even. In particular this rules out every even n
for the gap-two problem with a = n-2 and b = n. -/
theorem even_books [Nonempty I] [Nontrivial V] (h : Hadamard H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (order : Fintype.card I * Fintype.card V = 2 * (a + b)) :
    Contains (colors H C P) false a ∨ Contains (colors H C P) true b := by
  classical
  by_contra hn
  let k : ℤ := (b : ℤ) - a
  have hk : k % 2 = 0 := by unfold k; omega
  have anticomm (i j : I) (hij : i ≠ j) : cross H (adjusted C k) i j = 0 := by
    have p := cross_bound h.toSigned hv hz hp order hn hij 1 (Or.inr rfl)
    have m := cross_bound h.toSigned hv hz hp order hn hij (-1) (Or.inl rfl)
    rw [h.orth i j hij] at p m
    unfold k
    omega
  obtain ⟨odd, ht⟩ := sizes hp ha hb order
  have prod : (Fintype.card I : ℤ) * Fintype.card V = 2 * ((a : ℤ) + b) := by
    exact_mod_cast order
  have nc := necessary_congruence h hv hz ht hk anticomm
  have ht8 : (Fintype.card I : ℤ) * Fintype.card V % 8 = (Fintype.card I : ℤ) % 8 := by
    rw [mul_comm]
    exact odd_factor odd ht
  unfold k at nc
  omega

theorem conference_norm (hp : Conference P) (x : V) :
    dot P x x = Fintype.card V - (1 : ℤ) := by
  have diag (y : V) : P x y * P x y = 1 - if x = y then 1 else 0 := by
    by_cases e : x = y
    · simp [e, hp.diag]
    · rcases hp.valid.2 x y e with a | a <;> norm_num [a, e]
  unfold dot
  simp_rw [diag]
  simp [sum_sub_distrib]

/-- A sufficiently large core forces orthogonality. For each pair of
distinct rows the mixed block inequalities give a nonnegative dot product,
and the diagonal blocks give an upper bound strictly below two. -/
private theorem forced_orthogonality [Nontrivial V] (h : Signed H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) {a b : ℕ}
    (ht : (Fintype.card I : ℤ) % 4 = 0)
    (order : Fintype.card I * Fintype.card V = 2 * (a + b))
    (large : (Fintype.card I : ℤ) + 2 * |(b : ℤ) - a| < 2 * Fintype.card V + 2)
    (avoids : ¬(Contains (colors H C P) false a ∨ Contains (colors H C P) true b)) :
    Hadamard H := by
  classical
  refine ⟨h, fun i j hij => ?_⟩
  have p := cross_bound h hv hz hp order avoids hij 1 (Or.inr rfl)
  have m := cross_bound h hv hz hp order avoids hij (-1) (Or.inl rfl)
  have parity : dot H i j % 2 = 0 := by
    have e (r : I) : H i r * H j r % 2 = (1 : ℤ) % 2 := by
      rcases h.sign i r with a | a <;>
        rcases h.sign j r with b | b <;> norm_num [a,b]
    unfold dot
    rw [mod_sum 2 _ (fun _ => 1) e, sum_const, card_univ, nsmul_eq_mul, mul_one]
    omega
  by_contra hn
  have two : 2 ≤ dot H i j := by omega
  have hq : 0 ≤ (Fintype.card V : ℤ) - 1 := by
    have := Fintype.one_lt_card (α := V)
    omega
  have lower := mul_le_mul_of_nonneg_right two hq
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  have ineq := necessary_ineq h hv hz hp order avoids (i,x) (j,x)
    (fun he => hij (congrArg Prod.fst he))
  have edge : tensor H C P (i,x) (j,x) = C i j := by simp [tensor, hp.diag]
  rw [tensor_dot H C hp, conference_norm hp x, hp.diag, ite_eq_left rfl,
    tensor_row H C hp, tensor_row H C hp, edge] at ineq
  have pagesC := four_pages hv hij (t := C i j) rfl
  rw [hz, hz] at pagesC
  have hab := le_abs_self ((b : ℤ) - a)
  have hba := neg_le_abs ((b : ℤ) - a)
  rcases hv.2 i j hij with he | he <;> rw [he] at pagesC ineq <;> omega

/-- With no Hadamard assumption, the same obstruction still applies when
2(q−1) > t−4 + 2|b−a|, where q is the order of the conference graph. -/
theorem even_books_large [Nonempty I] [Nontrivial V] (h : Signed H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (order : Fintype.card I * Fintype.card V = 2 * (a + b))
    (large : (Fintype.card I : ℤ) + 2 * |(b : ℤ) - a| < 2 * Fintype.card V + 2) :
    Contains (colors H C P) false a ∨ Contains (colors H C P) true b := by
  by_contra hn
  have ht := (sizes hp ha hb order).2
  have hh := forced_orthogonality h hv hz hp ht order large hn
  exact hn (even_books hh hv hz hp ha hb order)

end Core

end Book.Barrier

/-!
# A stronger obstruction at gap two

Let t be the number of layers, q the number of vertices in the
conference graph, and H an arbitrary symmetric sign matrix of order t.
Suppose the lift avoids both books at the putative sharp lower bound.
Every off-diagonal entry gᵢⱼ of H² is nonnegative. If the row sums of
H are all congruent modulo four, each gᵢⱼ is divisible by four. Otherwise
the pairs between the two residue classes alone give total at least
4(t−1). Together with page counting, either case forces t ≥ 4(q−1).
-/

namespace Book.Barrier
open Finset

variable {I : Type} [Fintype I] {H C : I → I → ℤ}

private theorem even_row (h : Signed H) (ht : (Fintype.card I : ℤ) % 4 = 0) (i : I) :
    row H i % 2 = 0 := by
  have e (r : I) : H i r % 2 = (1 : ℤ) % 2 := by
    rcases h.sign i r with a | a <;> norm_num [a]
  unfold row
  rw [mod_sum 2 _ (fun _ => 1) e, sum_const, card_univ, nsmul_eq_mul, mul_one]
  omega

private theorem dot_mod_four (h : Signed H) (ht : (Fintype.card I : ℤ) % 4 = 0) (i j : I) :
    dot H i j % 4 = (row H i + row H j) % 4 := by
  have e (r : I) : H i r * H j r % 4 = (H i r + H j r - 1) % 4 := by
    rcases h.sign i r with a | a <;> rcases h.sign j r with b | b <;> norm_num [a,b]
  unfold dot row
  rw [mod_sum 4 _ _ e, sum_sub_distrib, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  omega

private theorem sign_norm (hv : Valid C) (hz : ∀ i, C i i = 0) (i : I) :
    dot C i i = (Fintype.card I : ℤ) - 1 := by
  classical
  have term (j : I) : C i j * C i j = 1 - if i = j then 1 else 0 := by
    by_cases e : i = j
    · simp [e, hz]
    · rcases hv.2 i j e with a | a <;> norm_num [a,e]
  unfold dot
  simp_rw [term]
  simp [sum_sub_distrib]

/-- Total of the quadratic correction in the page inequalities. -/
private theorem total_correction (hv : Valid C) :
    (∑ i, ∑ j, (dot C i j + C i j * row C i + C i j * row C j - 4 * C i j)) ≥
      -(Fintype.card I : ℤ) := by
  have left : (∑ i, ∑ j, C i j * row C i) = ∑ i, row C i * row C i := by
    simp only [← sum_mul, row]
  have right : (∑ i, ∑ j, C i j * row C j) = ∑ i, row C i * row C i := by
    rw [sum_comm, ← left]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl (fun i _ => by rw [hv.1 i j])
  have total : (∑ i, ∑ j, dot C i j) = ∑ i, row C i * row C i := by
    rw [← right]
    exact sum_congr rfl (fun i _ => row_square C hv.1 i)
  have last : (∑ i, ∑ j, 4 * C i j) = ∑ i, 4 * row C i := by
    simp only [row, ← mul_sum]
  have bound (i : I) :
      (-1 : ℤ) ≤ row C i * row C i + row C i * row C i + row C i * row C i - 4 * row C i := by
    rcases le_or_gt (row C i) 0 with e | e
    · nlinarith
    · have : 1 ≤ row C i := by omega
      nlinarith
  have neg : ∑ _i : I, (-1 : ℤ) = -(Fintype.card I : ℤ) := by simp
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [total, left, right, last, ← neg, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum (fun i _ => bound i)

section OffDiagonal

variable [DecidableEq I]

private def off (H : I → I → ℤ) (i j : I) : ℤ := if i = j then 0 else dot H i j
private def mass (H : I → I → ℤ) : ℤ := ∑ i, ∑ j, off H i j

/-- Summing the same-base-point inequalities gives the upper bound on
the sum of the off-diagonal entries of H². -/
private theorem mass_upper (hv : Valid C) (hz : ∀ i, C i i = 0) (q : ℤ)
    (h : ∀ i j, i ≠ j → (q-1) * dot H i j + dot C i j +
      C i j * (row C i + row C j - 4) ≤ 0) :
    (q-1) * mass H ≤ (Fintype.card I : ℤ)^2 := by
  have eq (i j : I) :
      (q-1) * off H i j + (dot C i j + C i j * row C i + C i j * row C j - 4 * C i j) ≤
      if i = j then (Fintype.card I : ℤ) - 1 else 0 := by
    by_cases e : i = j
    · subst j
      simp [off, hz, sign_norm hv hz]
    · simp only [off, e, ↓reduceIte]
      linear_combination h i j e
  have he := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => eq i j))
  have hm : (∑ i, ∑ j, (q-1) * off H i j) = (q-1) * mass H := by
    simp only [mass, ← mul_sum]
  have diag : (∑ i : I, ∑ j : I, if i = j then (Fintype.card I : ℤ) - 1 else 0) =
      Fintype.card I * ((Fintype.card I : ℤ) - 1) := by simp [mul_sub]
  have hc := total_correction hv
  rw [diag] at he
  simp only [sum_add_distrib] at he hc
  rw [hm] at he
  linarith

omit [DecidableEq I] in
private theorem separated_sum (d : I → ℤ) :
    (∑ i, ∑ j, 2 * (d i + d j - 2 * d i * d j)) =
      4 * (∑ i, d i) * ((Fintype.card I : ℤ) - ∑ i, d i) := by
  simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- If the row sums split into two residue classes, every ordered pair
crossing the partition contributes at least two. -/
private theorem mass_lower (h : Signed H) (ht : (Fintype.card I : ℤ) % 4 = 0)
    (nonneg : ∀ i j, i ≠ j → 0 ≤ dot H i j) {x y : I}
    (diff : row H x % 4 ≠ row H y % 4) :
    4 * ((Fintype.card I : ℤ) - 1) ≤ mass H := by
  let d (i : I) : ℤ := if row H i % 4 = row H x % 4 then 0 else 1
  have dlo (i : I) : 0 ≤ d i := by unfold d; split <;> decide
  have dhi (i : I) : 0 ≤ 1 - d i := by unfold d; split <;> decide
  have dl : 0 < ∑ i, d i := sum_pos' (fun i _ => dlo i)
    ⟨y, mem_univ y, by simp [d, Ne.symm diff]⟩
  have dh : 0 < ∑ i, (1 - d i) := sum_pos' (fun i _ => dhi i)
    ⟨x, mem_univ x, by simp [d]⟩
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at dh
  have e (i j : I) : 2 * (d i + d j - 2*d i*d j) ≤ off H i j := by
    by_cases hij : i = j
    · subst j
      simp only [off, ↓reduceIte]
      unfold d
      split <;> decide
    rw [off, ite_eq_right hij]
    have g := nonneg i j hij
    have ii := even_row h ht i
    have jj := even_row h ht j
    have xx := even_row h ht x
    have ij := dot_mod_four h ht i j
    unfold d
    split <;> split <;> omega
  calc
    _ ≤ 4 * (∑ i, d i) * ((Fintype.card I : ℤ) - ∑ i, d i) := by
      have h₁ : 0 ≤ (∑ i, d i) - 1 := by omega
      have h₂ : 0 ≤ (Fintype.card I : ℤ) - (∑ i, d i) - 1 := by omega
      nlinarith only [mul_nonneg h₁ h₂]
    _ = _ := (separated_sum d).symm
    _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => e i j))

end OffDiagonal

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {P : V → V → ℤ}
  {a b : ℕ}

private theorem same_base_inequality (h : Signed H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) (gap : (b : ℤ) - a = 2)
    (order : Fintype.card I * Fintype.card V = 2 * (a + b))
    (avoids : ¬(Contains (colors H C P) false a ∨ Contains (colors H C P) true b))
    (i j : I) (hij : i ≠ j) :
    ((Fintype.card V : ℤ) - 1) * dot H i j + dot C i j +
      C i j * (row C i + row C j - 4) ≤ 0 := by
  obtain ⟨x, _, _⟩ := exists_pair_ne V
  have ineq := necessary_ineq h hv hz hp order avoids (i,x) (j,x)
    (fun he => hij (congrArg Prod.fst he))
  have edge : tensor H C P (i,x) (j,x) = C i j := by simp [tensor, hp.diag]
  rw [tensor_dot H C hp, conference_norm hp x, hp.diag, ite_eq_left rfl,
    tensor_row H C hp, tensor_row H C hp, edge, gap] at ineq
  linear_combination ineq

private theorem numeric_bound (t q m : ℤ) (ht : 0 < t) (ht4 : t % 4 = 0)
    (hq : 1 ≤ q) (lower : 4*(t-1) ≤ m) (upper : (q-1)*m ≤ t^2) :
    4*(q-1) ≤ t := by
  by_contra hn
  have h₀ : t + 4 ≤ 4*(q-1) := by omega
  have h₁ : (t+4)*(t-1) ≤ t^2 := by
    calc
      _ ≤ 4*(q-1)*(t-1) := mul_le_mul_of_nonneg_right h₀ (by omega)
      _ = (q-1)*(4*(t-1)) := by ring
      _ ≤ (q-1)*m := mul_le_mul_of_nonneg_left lower (by omega)
      _ ≤ _ := upper
  have h₄ : 4 ≤ t := by omega
  nlinarith

/-- For an even gap-two instance, any successful lift uses at least
4(q−1) layers. H is only assumed to be a symmetric sign matrix. -/
theorem gap_two_layers [Nonempty I] (h : Signed H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (gap : (b : ℤ) - a = 2)
    (order : Fintype.card I * Fintype.card V = 2 * (a + b))
    (avoids : ¬(Contains (colors H C P) false a ∨ Contains (colors H C P) true b)) :
    4 * ((Fintype.card V : ℤ) - 1) ≤ Fintype.card I := by
  classical
  have ht := (sizes hp ha hb order).2
  have hq : 1 ≤ (Fintype.card V : ℤ) := by
    have := Fintype.one_lt_card (α := V)
    omega
  have nonneg (i j : I) (hij : i ≠ j) : 0 ≤ dot H i j := by
    have p := cross_bound h hv hz hp order avoids hij 1 (Or.inr rfl)
    have m := cross_bound h hv hz hp order avoids hij (-1) (Or.inl rfl)
    omega
  have same_base := same_base_inequality h hv hz hp gap order avoids
  by_cases uniform : ∀ i j, row H i % 4 = row H j % 4
  · by_contra small
    have hh : Hadamard H := by
      refine ⟨h, fun i j hij => ?_⟩
      by_contra ne
      have four : 4 ≤ dot H i j := by
        have d := dot_mod_four h ht i j
        have e := even_row h ht i
        have u := uniform i j
        have g := nonneg i j hij
        omega
      have lower := mul_le_mul_of_nonneg_left four
        (show 0 ≤ (Fintype.card V : ℤ) - 1 by omega)
      have ineq := same_base i j hij
      have pc := four_pages hv hij (t := C i j) rfl
      rw [hz, hz] at pc
      rcases hv.2 i j hij with e | e <;> rw [e] at pc ineq <;> omega
    exact avoids (even_books hh hv hz hp ha hb order)
  · push Not at uniform
    obtain ⟨i,j,hij⟩ := uniform
    have pos : 0 < (Fintype.card I : ℤ) := by exact_mod_cast Fintype.card_pos
    exact numeric_bound _ _ (mass H) pos ht hq (mass_lower h ht nonneg hij)
      (mass_upper hv hz _ same_base)

/-- For even n, 4(q−1) is divisible by eight while t is not. The
preceding lower bound thus sharpens to 4q layers and n ≥ q² + 1. -/
theorem gap_two_size [Nonempty I] (h : Signed H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) {n : ℕ} (he : n % 2 = 0)
    (order : Fintype.card I * Fintype.card V = 4*(n-1))
    (avoids : ¬(Contains (colors H C P) false (n-2) ∨ Contains (colors H C P) true n)) :
    4 * Fintype.card V ≤ Fintype.card I ∧ Fintype.card V ^ 2 ≤ n - 1 := by
  have hn : 2 ≤ n := by
    have p := Nat.mul_pos (Fintype.card_pos (α := I)) (Fintype.card_pos (α := V))
    omega
  have ha : (n-2) % 2 = 0 := by omega
  have gap : (n : ℤ) - ↑(n-2) = 2 := by omega
  have size : Fintype.card I * Fintype.card V = 2 * ((n-2) + n) := by omega
  have layers := gap_two_layers h hv hz hp ha he gap size avoids
  obtain ⟨odd, ht⟩ := sizes hp ha he size
  have rem : Fintype.card I * Fintype.card V % 8 = 4 := by omega
  have hr : Fintype.card I % 8 = 4 := by
    by_contra ne
    have zero : Fintype.card I % 8 = 0 := by omega
    rw [Nat.mul_mod, zero, zero_mul] at rem
    omega
  have minimum : 4 * Fintype.card V ≤ Fintype.card I := by omega
  refine ⟨minimum, ?_⟩
  have bound := Nat.mul_le_mul_right (Fintype.card V) minimum
  rw [order, mul_assoc, ← pow_two] at bound
  omega

/-- In particular, the model cannot witness sharpness when q² ≥ n. -/
theorem gap_two_small [Nonempty I] (h : Signed H) (hv : Valid C)
    (hz : ∀ i, C i i = 0) (hp : Conference P) {n : ℕ} (he : n % 2 = 0)
    (order : Fintype.card I * Fintype.card V = 4*(n-1))
    (small : n ≤ Fintype.card V ^ 2) :
    Contains (colors H C P) false (n-2) ∨ Contains (colors H C P) true n := by
  by_contra avoids
  have lower := (gap_two_size h hv hz hp he order avoids).2
  have pos := pow_pos (Fintype.card_pos (α := V)) 2
  omega

end Book.Barrier

/-!
# The conference-matrix construction for odd parameters

Based on the Hadamard--conference construction in Theorem 5 of
github.com/nihilist-narwhal/book-ramsey-diag. Here the diagonal is
retained to simplify the cancellation. The conference matrix includes
the border and is distinct from the balanced conference graph core.
-/

namespace Book.Board
open Finset Barrier

variable {V : Type} [Fintype V]

/-- A symmetric conference matrix of order at least two. -/
structure Border (X : V → V → ℤ) : Prop where
  valid : Valid X
  diag : ∀ x, X x x = 0
  orth : ∀ x y, x ≠ y → dot X x y = 0
  length : ∀ x, 1 ≤ dot X x x

def border (P : V → V → ℤ) : Option V → Option V → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some x, some y => P x y

theorem border_ok {P : V → V → ℤ} (hp : Conference P) (hq : 0 < Fintype.card V) :
    Border (border P) := by
  constructor
  · constructor
    · intro x y
      cases x <;> cases y <;> simp only [border]
      exact hp.valid.1 _ _
    · intro x y h
      cases x <;> cases y
      · contradiction
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact hp.valid.2 _ _ (fun e => h (congrArg some e))
  · intro x
    cases x <;> simp [border, hp.diag]
  · intro x y h
    unfold dot
    rw [Fintype.sum_option]
    cases x <;> cases y
    · contradiction
    · simp only [border, zero_mul, zero_add, one_mul]
      exact hp.balanced _
    · simp only [border, mul_zero, zero_add, mul_one]
      exact hp.balanced _
    · rename_i a b
      have e := hp.corr a b (fun e => h (congrArg some e))
      change 1 * 1 + dot P a b = 0
      rw [e]
      decide
  · intro x
    unfold dot
    rw [Fintype.sum_option]
    cases x with
    | none => simp [border]; omega
    | some x =>
      simp only [border, one_mul]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => mul_self_nonneg _))

variable {T : Type} [Fintype T] {H C : T → T → ℤ} {X : V → V → ℤ}

structure Tile (C : T → T → ℤ) : Prop extends Signed C where
  rows : ∀ i, row C i = 1 + C i i
  bound : ∀ i j, i ≠ j → dot C i j ≤ 0

variable [DecidableEq V]

def mat (H C : T → T → ℤ) (X : V → V → ℤ) (u v : T × V × Bool) : ℤ :=
  H u.1 v.1 * (if u.2.2 = v.2.2 then 1 else -1) * X u.2.1 v.2.1 +
  if u.2.1 = v.2.1 then C u.1 v.1 else 0

theorem valid (hH : Hadamard H) (hC : Tile C) (hX : Border X) :
    Valid (mat H C X) := by
  constructor
  · rintro ⟨i,x,b⟩ ⟨j,y,d⟩
    simp only [mat, hH.symm i j, hC.symm i j, hX.valid.1 x y,
      eq_comm (a:=b) (b:=d), eq_comm (a:=x) (b:=y)]
  · rintro ⟨i,x,b⟩ ⟨j,y,d⟩ _
    by_cases e : x = y
    · subst y
      simpa [mat, hX.diag] using hC.sign i j
    · simp only [mat, e, ↓reduceIte, add_zero]
      rcases hH.sign i j with hh | hh <;>
        rcases hX.valid.2 x y e with hx | hx <;>
        rw [hh, hx] <;> split <;> norm_num [Sign]

theorem rows (H : T → T → ℤ) (hC : Tile C) (hX : Border X) (u : T × V × Bool) :
    row (mat H C X) u = 2 + 2 * mat H C X u u := by
  rcases u with ⟨i,x,b⟩
  have entry (k : T) (z : V) :
      (∑ e, mat H C X (i,x,b) (k,z,e)) = if x = z then 2*C i k else 0 := by
    cases b <;> simp only [Fintype.sum_bool, mat, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] <;> split <;> ring
  unfold row
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := V), entry]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, mat, hX.diag, mul_zero, zero_add]
  change 2 * row C i = 2 + 2 * C i i
  rw [hC.rows]
  ring

set_option maxHeartbeats 600000 in
private theorem dot_formula (H C : T → T → ℤ) (X : V → V → ℤ)
    (i j : T) (x y : V) (b d : Bool) :
    dot (mat H C X) (i,x,b) (j,y,d) =
      (if b = d then 2 else -2) * dot H i j * dot X x y +
      (if x = y then 2 * dot C i j else 0) := by
  have done_bit (k : T) (z : V) :
      (∑ e, mat H C X (i,x,b) (k,z,e) * mat H C X (j,y,d) (k,z,e)) =
      (if b = d then 2 else -2) * (H i k * H j k) * (X x z * X y z) +
      (if x = z then (if y = z then 2 * (C i k * C j k) else 0) else 0) := by
    cases b <;> cases d <;>
      simp only [Fintype.sum_bool, mat, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      split_ifs <;> ring
  unfold dot
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := V), done_bit]
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte,
    ← sum_mul, eq_comm (a:=y) (b:=x)]
  by_cases e : x = y <;> simp [e, ← mul_sum]

private theorem norm_sign {A : T → T → ℤ} (ha : Signed A) (i : T) :
    dot A i i = (Fintype.card T : ℤ) := by
  have p (j : T) : A i j * A i j = 1 := by
    rcases ha.sign i j with e|e <;> norm_num [e]
  simp [dot,p]

theorem nonpos (hH : Hadamard H) (hC : Tile C) (hX : Border X)
    (u v : T × V × Bool) (hne : u ≠ v) : dot (mat H C X) u v ≤ 0 := by
  rcases u with ⟨i,x,b⟩
  rcases v with ⟨j,y,d⟩
  rw [dot_formula]
  by_cases e : i = j
  · subst j
    by_cases ex : x = y
    · subst y
      have hd : b ≠ d := fun he => hne (by rw [he])
      rw [ite_eq_right hd, ite_eq_left rfl, norm_sign hH.toSigned, norm_sign hC.toSigned]
      have hx := mul_le_mul_of_nonneg_left (hX.length x)
        (show 0 ≤ (Fintype.card T : ℤ) by positivity)
      nlinarith
    · rw [hX.orth x y ex, ite_eq_right ex, mul_zero, add_zero]
  · rw [hH.orth i j e, mul_zero, zero_mul, zero_add]
    have := hC.bound i j e
    split <;> omega

omit [DecidableEq V] in
theorem exact_value (hH : Hadamard H) (hC : Tile C) (hX : Border X)
    {n : ℕ} (hn : Fintype.card T * Fintype.card V + 2 = 2*n)
    (h3 : 3 ≤ n) (hne : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have card : Fintype.card (T × V × Bool) + 4 = 4*n := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ← mul_assoc]
    omega
  refine ⟨gap_two_upper n h3 hne, fun m hm => ?_⟩
  apply witness (valid hH hC hX) _ _ (by omega)
  · intro u v huv h
    have eq := four_pages (valid hH hC hX) huv h
    rw [rows H hC hX, rows H hC hX] at eq
    have := nonpos hH hC hX u v huv
    omega
  · intro u v huv h
    have eq := four_pages (valid hH hC hX) huv h
    rw [rows H hC hX, rows H hC hX] at eq
    have := nonpos hH hC hX u v huv
    omega

end Book.Board

/-!
# Small tiles and prime-power applications

Rows of the small matrices are concatenated, least significant bit first.
In this file 1 means -1, as in the two-layer certificates. The sign
conditions, row sums, symmetry and every inner product are proved below.
For the 12 and 16 vertex tiles see the companion verification of
Theorem 5 in github.com/nihilist-narwhal/book-ramsey-diag.
-/

namespace Book.Board
open Barrier

def bits (m w : ℕ) (i j : Fin m) := EvenPair.word w (i.val * m + j.val)

private theorem signed (m w : ℕ)
    (hs : ∀ i j, bits m w i j = bits m w j i) : Signed (bits m w) where
  symm := hs
  sign := by
    intro i j
    unfold bits EvenPair.word Sign
    split <;> simp

def Available (m : ℕ) : Prop :=
  ∃ H C : Fin m → Fin m → ℤ, Hadamard H ∧ Tile C

private theorem from_bits (m u v : ℕ)
    (check : (∀ i j, bits m u i j = bits m u j i) ∧
      (∀ i j, bits m v i j = bits m v j i) ∧
      (∀ i j, i ≠ j → dot (bits m u) i j = 0) ∧
      (∀ i, row (bits m v) i = 1 + bits m v i i) ∧
      (∀ i j, i ≠ j → dot (bits m v) i j ≤ 0)) : Available m := by
  obtain ⟨hu,hv,ho,hr,hb⟩ := check
  exact ⟨_,_,⟨signed _ _ hu,ho⟩,⟨signed _ _ hv,hr,hb⟩⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem available2 : Available 2 :=
  from_bits 2
    0x8
    0x9
    (by decide +kernel)

theorem available4 : Available 4 :=
  from_bits 4
    0x6ca0
    0x4812
    (by decide +kernel)

theorem available8 : Available 8 :=
  from_bits 8
    0x963c5af066ccaa00
    0xe8d4b2718e4d2b17
    (by decide +kernel)

theorem available12 : Available 12 :=
  from_bits 12
    0xfe0e56f0bb959daccd8005862c355169834c
    0xbb05d8accd46e83761875c3a61d32e1970eb
    (by decide +kernel)

theorem available16 : Available 16 :=
  from_bits 16
    0x6996c33ca55a0ff0996633cc55aaff0096963c3c5a5af0f06666ccccaaaa0000
    0xe3a4f152f8297c943e4a1f258f92c74992e349f1a4f8527c293e941f4a8f25c7
    (by decide +kernel)

theorem apply_available {m n : ℕ} (h : Available m)
    {V : Type} [Fintype V] {X : V → V → ℤ} (hx : Border X)
    (hw : m * Fintype.card V + 2 = 2*n) (hl : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  obtain ⟨H,C,hH,hC⟩ := h
  exact exact_value hH hC hx (by rwa [Fintype.card_fin]) hl he

theorem from_conference {m n : ℕ} (h : Available m)
    {V : Type} [Fintype V] {P : V → V → ℤ} (hp : Conference P)
    (hv : 0 < Fintype.card V)
    (hw : m * (Fintype.card V + 1) + 2 = 2*n) (hl : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) :=
  apply_available h (border_ok hp hv) (by rwa [Fintype.card_option]) hl he

theorem tile_prime_power {m : ℕ} (hm : Available m) (p e : ℕ)
    (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 1)
    {n : ℕ} (hw : m * (p ^ e + 1) + 2 = 2*n) (hl : 3 ≤ n) (hn : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, fF, X, hc, hX⟩ := has_conference_of_prime_power p e he hq
  exact from_conference hm hX (by rw [hc]; exact pow_pos hp.pos _)
    (by rwa [hc]) hl hn

theorem trivial_core {m : ℕ} (hm : Available m) (h2 : 2 ≤ m) (hne : m ≠ 5) :
    IsBookRamsey (m-1) (m+1) (4*m+1) := by
  have hx : Conference (fun _ _ : Fin 1 => (0 : ℤ)) := by
    constructor
    · exact ⟨by intros; rfl, by intro i j h; exact (h (Subsingleton.elim _ _)).elim⟩
    · intros; rfl
    · intro i; simp [row]
    · intro i j h; exact (h (Subsingleton.elim _ _)).elim
  have ha := from_conference (n := m + 1) hm hx (by simp)
    (by rw [Fintype.card_fin]; omega) (by omega) (by omega)
  rwa [show m+1-2=m-1 by omega, show 4*(m+1)-3=4*m+1 by omega] at ha

end Book.Board

/-!
# Szekeres pairs and exact gap-two values

The gap-two construction is due to David Ardila, Theorem 4(2) in
https://github.com/nihilist-narwhal/book-ramsey-offdiag .
Here the Szekeres character identity is proved directly over a finite
field, including the one-element square subgroup when the field has
order three. A four-entry sign pattern then gives the two-layer witness.
-/

namespace Book
namespace Szekeres
open Finset

section Residues

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The subgroup of nonzero squares in the field. -/
noncomputable def squares (F : Type) [Field F] [Fintype F] [DecidableEq F] : Subgroup Fˣ where
  carrier := {x | quadraticChar F (x : F) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change quadraticChar F (x : F) = 1 at hx
    change quadraticChar F (y : F) = 1 at hy
    change quadraticChar F ((x : F) * (y : F)) = 1
    rw [map_mul, hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    change quadraticChar F (x : F) = 1 at hx
    change quadraticChar F ((x⁻¹ : Fˣ) : F) = 1
    have e : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := by simp
    have h := congrArg (quadraticChar F) e
    rwa [map_mul, hx, one_mul, map_one] at h

/-- Use additive notation in the indexing group, as in the correlation criterion. -/
abbrev G (F : Type) [Field F] [Fintype F] [DecidableEq F] := Additive ↥(squares F)

private def ev (x : G F) : F := (x.toMul.val : F)

private theorem ev_zero : ev (0 : G F) = 1 := rfl
private theorem ev_add (x y : G F) : ev (x + y) = ev x * ev y := rfl
private theorem ev_square (x : G F) : quadraticChar F (ev x) = 1 := x.toMul.property
private theorem ev_ne (x : G F) : ev x ≠ 0 := x.toMul.val.ne_zero
private theorem ev_inj : Function.Injective (ev (F := F)) := by
  intro x y h
  exact Additive.toMul.injective (Subtype.ext (Units.ext h))

private theorem ev_one (x : G F) : ev x = 1 ↔ x = 0 := by
  rw [← ev_zero (F := F)]
  exact ev_inj.eq_iff

private theorem inverse (x : G F) : ev (-x) * ev x = 1 := by
  rw [← ev_add, neg_add_cancel, ev_zero]

omit [DecidableEq F] in
private theorem char_ne_two (hq : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  rw [Ne, FiniteField.even_card_iff_char_two]
  omega

private theorem odd_char (hq : Fintype.card F % 4 = 3) (x : F) :
    quadraticChar F (-x) = -quadraticChar F x := by
  have h : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr hq
  rw [← neg_one_mul x, map_mul, h, neg_one_mul]

private theorem separated (hq : Fintype.card F % 4 = 3) (x y : G F) : ev x ≠ -ev y := by
  intro eq
  have h := congrArg (quadraticChar F) eq
  rw [ev_square, odd_char hq, ev_square] at h
  omega

private def cover : Option (Bool × G F) → F
  | none => 0
  | some (false,x) => ev x
  | some (true,x) => -ev x

/-- Every nonzero field element is a square or the negative of a square,
and the two descriptions are mutually exclusive. -/
private theorem cover_bijective (hq : Fintype.card F % 4 = 3) :
    Function.Bijective (cover (F := F)) := by
  constructor
  · rintro (_ | ⟨p,x⟩) (_ | ⟨r,y⟩) e
    · rfl
    · cases r
      · exact (ev_ne y e.symm).elim
      · exact (neg_ne_zero.mpr (ev_ne y) e.symm).elim
    · cases p
      · exact (ev_ne x e).elim
      · exact (neg_ne_zero.mpr (ev_ne x) e).elim
    · cases p <;> cases r
      · rw [ev_inj (show ev x = ev y from e)]
      · exact (separated hq x y e).elim
      · exact (separated hq y x e.symm).elim
      · rw [ev_inj (neg_inj.mp (show -ev x = -ev y from e))]
  · intro z
    by_cases hz : z = 0
    · exact ⟨none, hz.symm⟩
    have rep (u : F) (hu : u ≠ 0) (hs : quadraticChar F u = 1) : ∃ x : G F, ev x = u :=
      ⟨Additive.ofMul ⟨Units.mk0 u hu, hs⟩, rfl⟩
    rcases quadraticChar_dichotomy hz with hs | hs
    · obtain ⟨x,hx⟩ := rep z hz hs
      exact ⟨some (false,x), hx⟩
    · obtain ⟨x,hx⟩ := rep (-z) (neg_ne_zero.mpr hz) (by rw [odd_char hq, hs]; decide)
      exact ⟨some (true,x), by simp [cover, hx]⟩

variable [Fintype (G F)]

private theorem split_sum (hq : Fintype.card F % 4 = 3) (f : F → ℤ) :
    (∑ x : G F, (f (ev x) + f (-ev x))) = (∑ z, f z) - f 0 := by
  have eq := Equiv.sum_comp (Equiv.ofBijective _ (cover_bijective hq)) f
  change (∑ u, f (cover u)) = ∑ z, f z at eq
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at eq
  change f 0 + ((∑ x : G F, f (-ev x)) + ∑ x : G F, f (ev x)) = _ at eq
  rw [sum_add_distrib]
  omega

private theorem group_size (hq : Fintype.card F % 4 = 3) :
    2 * Fintype.card (G F) + 1 = Fintype.card F := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (cover_bijective hq))
  rwa [Fintype.card_option, Fintype.card_prod, Fintype.card_bool] at hc

end Residues

section CharacterPair

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def X (x : G F) : ℤ := quadraticChar F (1 + ev x)
noncomputable def Z (x : G F) : ℤ := quadraticChar F (1 - ev x)
noncomputable def Y (x : G F) : ℤ := Z x + if x = 0 then 1 else 0

private theorem even_X (x : G F) : X (-x) = X x := by
  have e : (1 + ev (-x)) * ev x = 1 + ev x := by
    rw [add_mul, one_mul, inverse, add_comm]
  have h := congrArg (quadraticChar F) e
  rw [map_mul, ev_square, mul_one] at h
  exact h

private theorem odd_Z (hq : Fintype.card F % 4 = 3) (x : G F) : Z (-x) = -Z x := by
  have e : (1 - ev (-x)) * ev x = -(1 - ev x) := by
    rw [sub_mul, one_mul, inverse, neg_sub]
  have h := congrArg (quadraticChar F) e
  rw [map_mul, ev_square, mul_one, odd_char hq] at h
  exact h

private theorem sign_X (hq : Fintype.card F % 4 = 3) (x : G F) : Sign (X x) := by
  have n : 1 + ev x ≠ 0 := by
    intro e
    exact separated hq x 0 (by rw [ev_zero]; exact eq_neg_of_add_eq_zero_right e)
  exact (quadraticChar_dichotomy n).symm

private theorem sign_Y (x : G F) : Sign (Y x) := by
  by_cases e : x = 0
  · simp [e, Y, Z, ev_zero, Sign]
  have n : 1 - ev x ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (ev_one x).mp e))
  rw [Y, ite_eq_right e, add_zero]
  exact (quadraticChar_dichotomy n).symm

variable [Fintype (G F)]

private theorem sum_Z (hq : Fintype.card F % 4 = 3) : ∑ x : G F, Z x = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (G F)) Z
  change (∑ x : G F, Z (-x)) = ∑ x : G F, Z x at h
  simp_rw [odd_Z hq, sum_neg_distrib] at h
  omega

private theorem sum_Y (hq : Fintype.card F % 4 = 3) : ∑ x : G F, Y x = 1 := by
  simp [Y, sum_add_distrib, sum_Z hq]

private theorem sum_X (hq : Fintype.card F % 4 = 3) : ∑ x : G F, X x = -1 := by
  have all : (∑ z : F, quadraticChar F (1 + z)) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft 1) (quadraticChar F)).trans
      (quadraticChar_sum_zero (char_ne_two hq))
  have eq := split_sum hq (fun z => quadraticChar F (1 + z))
  simp only [sum_add_distrib, all, add_zero, map_one, ← sub_eq_add_neg] at eq
  change (∑ x : G F, X x) + (∑ x : G F, Z x) = 0 - 1 at eq
  rw [sum_Z hq] at eq
  omega

omit [Fintype (G F)] in
/-- For u ≠ 1 the substitution y ↦ u+(1−u)/(1+y) permutes F.
The missing contribution at y = −1 is χ(u) = 1. -/
private theorem field_sum (hq : Fintype.card F % 4 = 3) (u : F)
    (hu : u ≠ 1) (hs : quadraticChar F u = 1) :
    (∑ y : F, quadraticChar F (1 + y) * quadraticChar F (1 + u*y)) = -1 := by
  let e : F ≃ F := (Equiv.addLeft 1).trans ((Equiv.inv F).trans
    ((Equiv.mulLeft₀ (1-u) (sub_ne_zero.mpr hu.symm)).trans (Equiv.addLeft u)))
  have term (y : F) :
      quadraticChar F (1+y) * quadraticChar F (1+u*y) =
        quadraticChar F (e y) - (if y = -1 then (1 : ℤ) else 0) := by
    change _ = quadraticChar F (u + (1-u)*(1+y)⁻¹) - _
    by_cases hy : y = -1
    · simp [hy, hs]
    have hn : 1 + y ≠ 0 := mt eq_neg_of_add_eq_zero_right hy
    have he : (1+y)*(1+u*y) = (1+y)^2 * (u + (1-u)*(1+y)⁻¹) := by
      field_simp
      ring
    rw [← map_mul, he, map_mul, quadraticChar_sq_one' hn, one_mul, ite_eq_right hy, sub_zero]
  simp_rw [term]
  rw [sum_sub_distrib, Equiv.sum_comp e (quadraticChar F), quadraticChar_sum_zero (char_ne_two hq)]
  simp

private theorem raw_corr (hq : Fintype.card F % 4 = 3) (t : G F) (ht : t ≠ 0) :
    (∑ x, (X x * X (x+t) + Z x * Z (x+t))) = -2 := by
  let f (y : F) := quadraticChar F (1+y) * quadraticChar F (1+ev t*y)
  have fe : (∑ y, f y) = -1 := field_sum hq _ (mt (ev_one t).mp ht) (ev_square t)
  have fz : f 0 = 1 := by simp [f]
  have term (x : G F) :
      X x * X (x+t) + Z x * Z (x+t) = f (ev x) + f (-ev x) := by
    simp [f, X, Z, ev_add, mul_comm (ev t), sub_eq_add_neg]
  simp_rw [term]
  rw [split_sum hq, fe, fz]
  decide

/-- Adding one to the zero entry of Z introduces two opposite corrections. -/
theorem legendre (hq : Fintype.card F % 4 = 3) (t : G F) (ht : t ≠ 0) :
    Double.corr X Y t = -2 := by
  have term (x : G F) :
      X x * X (x+t) + Y x * Y (x+t) =
        X x * X (x+t) + Z x * Z (x+t) +
        (if x = 0 then Z t else 0) + (if x = -t then Z (-t) else 0) := by
    by_cases h : x = 0
    · subst x
      simp [Y, ht]
      ring
    by_cases e : x = -t
    · subst x
      simp [Y, ht]
      ring
    have n : x + t ≠ 0 := mt eq_neg_of_add_eq_zero_left e
    simp [Y, h, e, n]
  unfold Double.corr
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib, raw_corr hq t ht]
  simp [odd_Z hq]

end CharacterPair

section Lift

private abbrev Four := Fin 2 × Fin 2

/-- A four-entry sign pattern with sum −2 and a prescribed value at zero. -/
private def pattern (e : ℤ) (u : Four) : ℤ :=
  if u = 0 then e else if u = (1,1) then -e else -1

private theorem pattern_properties {e : ℤ} (he : Sign e) :
    pattern e 0 = e ∧ (∀ u, Sign (pattern e u)) ∧
    (∀ u, pattern e (-u) = pattern e u) ∧ (∑ u, pattern e u) = -2 ∧
    ∀ s, (∑ u, pattern e u * pattern e (u+s)) = if s = 0 then 4 else 0 := by
  rcases he with rfl | rfl <;> unfold Sign <;> decide +kernel

private theorem sign_mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> unfold Sign <;> decide

/-- A symmetric member of a complementary Legendre pair gives a witness
on eight copies of its indexing group at the gap-two upper bound. -/
theorem of_pair {T : Type} [AddCommGroup T] [Fintype T] {a b : T → ℤ}
    (ha : ∀ x, Sign (a x)) (hb : ∀ x, Sign (b x)) (hs : ∀ x, a (-x) = a x)
    (sa : ∑ x, a x = -1) (sb : ∑ x, b x = 1)
    (hc : ∀ t, t ≠ 0 → Double.corr a b t = -2)
    {n : ℕ} (hn : 2 * Fintype.card T + 1 = n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  let A (w : Four × T) := pattern (a 0) w.1 * a w.2
  let B (w : Four × T) := -pattern (a 0) w.1 * b w.2
  obtain ⟨p0,ps,pe,pt,pc⟩ := pattern_properties (ha 0)
  have corr (s : Four) (t : T) :
      Double.corr A B (s,t) = (if s = 0 then 4 else 0) * Double.corr a b t := by
    unfold Double.corr
    rw [Fintype.sum_prod_type, ← pc, sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change pattern (a 0) u * a x * (pattern (a 0) (u+s) * a (x+t)) +
      -pattern (a 0) u * b x * (-pattern (a 0) (u+s) * b (x+t)) = _
    ring
  have data : Double.GapData A B := by
    constructor
    · change pattern (a 0) 0 * a 0 = 1
      rw [p0]
      rcases ha 0 with e | e <;> norm_num [e]
    · rintro ⟨u,x⟩
      change pattern (a 0) (-u) * a (-x) = pattern (a 0) u * a x
      rw [pe, hs]
    · rintro ⟨u,x⟩
      exact sign_mul (ps u) (ha x)
    · rintro ⟨u,x⟩
      have neg : Sign (-pattern (a 0) u) := by
        rcases ps u with e | e <;> simp [e, Sign]
      exact sign_mul neg (hb x)
    · rw [Fintype.sum_prod_type]
      change (∑ u, ∑ x, pattern (a 0) u * a x) = 2
      simp only [← mul_sum, sa, ← sum_mul, pt]
      decide
    · rw [Fintype.sum_prod_type]
      change (∑ u, ∑ x, -pattern (a 0) u * b x) = 2
      simp only [← mul_sum, sb, mul_one, sum_neg_distrib, pt]
      decide
    · rintro ⟨s,t⟩ h
      rw [corr]
      by_cases e : s = 0
      · have ht : t ≠ 0 := fun ht => h (Prod.ext e ht)
        rw [ite_eq_left e, hc t ht]
        norm_num
      · simp [e]
  have pos := Fintype.card_pos (α := T)
  apply Double.gap_exact data _ (by omega) (by omega)
  simp only [Four, Fintype.card_prod, Fintype.card_fin]
  omega

theorem of_field (F : Type) [Field F] [Fintype F] (hq : Fintype.card F % 4 = 3) :
    IsBookRamsey (Fintype.card F - 2) (Fintype.card F) (4 * Fintype.card F - 3) := by
  classical
  let _ : Fintype (G F) := Fintype.ofFinite _
  exact of_pair (sign_X hq) sign_Y even_X (sum_X hq) (sum_Y hq) (legendre hq) (group_size hq)

end Lift

/-- A skew Legendre pair with the additional sum and size identities. -/
theorem skew_data (F : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype (G F)]
    (hq : Fintype.card F % 4 = 3) :
    (2 * Fintype.card (G F) + 1 = Fintype.card F) ∧
    (∀ x : G F, Sign (X x)) ∧ (∀ x : G F, Sign (Y x)) ∧
    (∑ x : G F, X x) = -1 ∧ (∑ x : G F, Y x) = 1 ∧
    (∀ x : G F, 0 ≤ Y x + Y (-x)) ∧
    (∀ t : G F, t ≠ 0 → Double.corr X Y t = -2) := by
  refine ⟨group_size hq, sign_X hq, sign_Y, sum_X hq, sum_Y hq, ?_, legendre hq⟩
  intro x
  by_cases h : x = 0
  · simp [h, Y, Z, ev_zero]
  · simp [Y, h, odd_Z hq]

end Szekeres

/-- The gap-two formula at every prime power congruent to three modulo four. -/
theorem szekeres (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 3) :
    IsBookRamsey (p^e-2) (p^e) (4*p^e-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  rw [← card]
  exact Szekeres.of_field _ (by rw [card]; exact hq)

end Book

/-!
# Additional certificates for previously known small values

For each n, the two hexadecimal words have 2n-2 positions.
Position zero is the least significant bit, a set bit means -1.
These words are the only search output used in the formal proof.
-/

namespace Book
open EvenPair

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem value_2_4 : IsBookRamsey 2 4 13 :=
  of_words 4 6 0x22 0x3
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_6_8 : IsBookRamsey 6 8 29 :=
  of_words 8 14 0x2362 0x9e4
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_8_10 : IsBookRamsey 8 10 37 :=
  of_words 10 18 0x27072 0x1ba42
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_10_12 : IsBookRamsey 10 12 45 :=
  of_words 12 22 0x12e3a4 0x2f0159
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_12_14 : IsBookRamsey 12 14 53 :=
  of_words 14 26 0x69dcb0 0x25714d8
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_14_16 : IsBookRamsey 14 16 61 :=
  of_words 16 30 0x265c1d32 0x13c01d6d
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_16_18 : IsBookRamsey 16 18 69 :=
  of_words 18 34 0x2dd0505da 0x1306b0ccf
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_18_20 : IsBookRamsey 18 20 77 :=
  of_words 20 38 0x393c411e4e 0x30427552db
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_20_22 : IsBookRamsey 20 22 85 :=
  of_words 22 42 0x24cf1547992 0x381cd2afd8
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_22_24 : IsBookRamsey 22 24 93 :=
  of_words 24 46 0x3560e6338356 0x258a0dc9fba0
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_24_26 : IsBookRamsey 24 26 101 :=
  of_words 26 50 0x3b05a38e2d06e 0x1a85113de46e9
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_26_28 : IsBookRamsey 26 28 109 :=
  of_words 28 54 0xb3d19634c5e68 0x818a6ea578be5
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_28_30 : IsBookRamsey 28 30 117 :=
  of_words 30 58 0x21947f4897f14c2 0x50f4d3b3b91a25
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_31_33 : IsBookRamsey 31 33 129 :=
  of_words 33 64 0x12a63f5935f8ca90 0x6e7300e1eab25b83
    (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-!
# The exceptional gap-two order

At n = 6 the upper bound 4n−3 is false. The red Kneser graph KG(7,2)
on 21 vertices is a witness. At order 22 summing the two page bounds
instead gives a strict contradiction.
-/

namespace Book
namespace Six
open Finset

/-- The two endpoints of chord i in a regular heptagon. Lengths 1, 2,
and 3 together enumerate the 21 unordered pairs of distinct vertices. -/
def first (i : Fin 21) : ℕ := i.val % 7
def second (i : Fin 21) : ℕ := (first i + i.val / 7 + 1) % 7

/-- Disjoint chords are red. The geometry of crossings is immaterial. -/
def kneser (i j : Fin 21) : ℤ :=
  if i = j then 0 else
  if first i = first j ∨ first i = second j ∨ second i = first j ∨ second i = second j
  then 1 else -1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem checked : Valid kneser ∧ (∀ i, kneser i i = 0) ∧ (∀ i, row kneser i = 0) ∧
    (∀ i j, i ≠ j → dot kneser i j = 4 * kneser i j - 1) := by
  unfold Valid Sign
  decide +kernel

theorem lower (m : ℕ) (hm : m < 22) : ¬ Forces m 4 6 := by
  obtain ⟨hv, hz, hr, hd⟩ := checked
  apply witness hv _ _ (by rw [Fintype.card_fin]; omega)
  · intro i j hij e
    have p := four_pages hv hij e
    rw [Fintype.card_fin, hr, hr, hz, hz, hd i j hij, e] at p
    omega
  · intro i j hij e
    have p := four_pages hv hij e
    rw [Fintype.card_fin, hr, hr, hz, hz, hd i j hij, e] at p
    omega

variable {S : Fin 22 → Fin 22 → ℤ}

private def correction (S : Fin 22 → Fin 22 → ℤ) (i j : Fin 22) : ℤ :=
  dot S i j + S i j * row S i + S i j * row S j - 4 * S i j

/-- Each of the three quadratic terms sums to the squared norm of
the row-sum vector. Each integer r satisfies 3r²−4r ≥ −1. -/
private theorem total (hv : Valid S) :
    -22 ≤ ∑ i, ∑ j, correction S i j := by
  have left : (∑ i, ∑ j, S i j * row S i) = ∑ i, row S i * row S i := by
    simp only [← sum_mul, row]
  have right : (∑ i, ∑ j, S i j * row S j) = ∑ i, row S i * row S i := by
    rw [sum_comm, ← left]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl (fun i _ => by rw [hv.1 i j])
  have gram : (∑ i, ∑ j, dot S i j) = ∑ i, row S i * row S i := by
    rw [← right]
    apply sum_congr rfl
    intro i _
    unfold dot row
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by rw [hv.1 j r])
  have last : (∑ i, ∑ j, 4 * S i j) = ∑ i, 4 * row S i := by
    simp only [row, ← mul_sum]
  have bound (r : ℤ) : -1 ≤ r*r + r*r + r*r - 4*r := by
    rcases le_or_gt r 0 with e | e
    · nlinarith
    · have : 1 ≤ r := by omega
      nlinarith
  have neg : ∑ _i : Fin 22, (-1 : ℤ) = -22 := by simp
  simp only [correction, sum_sub_distrib, sum_add_distrib]
  rw [gram, left, right, last, ← neg, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum (fun i _ => bound (row S i))

private theorem diagonal (hv : Valid S) (hz : ∀ i, S i i = 0) (i : Fin 22) :
    correction S i i = 21 := by
  have term (j : Fin 22) : S i j * S i j = 1 - if i = j then 1 else 0 := by
    by_cases e : i = j
    · simp [e, hz]
    · rcases hv.2 i j e with a | a <;> norm_num [a,e]
  simp [correction, hz, dot, term, sum_sub_distrib]

theorem upper : Forces 22 4 6 := by
  intro c hc
  by_contra hn
  let M := fun i j => if i = j then (0 : ℤ) else val (c i j)
  have hz (i) : M i i = 0 := by simp [M]
  have rep (i j) (h : i ≠ j) : M i j = val (c i j) := by simp [M, h]
  have hv : Valid M := by
    constructor
    · intro i j
      simp only [M, hc i j, eq_comm (a := i) (b := j)]
    · intro i j h
      rw [rep i j h]
      cases c i j <;> simp [Sign, val]
  have bound (i j) : correction M i j ≤ (if i = j then 23 else 0) - 2 := by
    by_cases e : i = j
    · subst j
      rw [diagonal hv hz]
      norm_num
    rw [ite_eq_right e, correction]
    rcases hv.2 i j e with t | t
    · have h : (pages M (-1) i j).card < 4 := by
        by_contra! bad
        exact hn (Or.inl ((contains_iff rep false 4).mpr ⟨i,j,e,t,bad⟩))
      have p := four_pages hv e t
      rw [Fintype.card_fin, hz, hz] at p
      rw [t]
      omega
    · have h : (pages M 1 i j).card < 6 := by
        by_contra! bad
        exact hn (Or.inr ((contains_iff rep true 6).mpr ⟨i,j,e,t,bad⟩))
      have p := four_pages hv e t
      rw [Fintype.card_fin, hz, hz] at p
      rw [t]
      omega
  have top : (∑ i, ∑ j, correction M i j) ≤ -462 := by
    calc
      _ ≤ ∑ i : Fin 22, ∑ j : Fin 22, ((if i = j then 23 else 0) - 2 : ℤ) :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => bound i j))
      _ = _ := by norm_num [sum_sub_distrib]
  have bot := total hv
  omega

end Six

theorem value_4_6 : IsBookRamsey 4 6 22 := ⟨Six.upper, Six.lower⟩

end Book

/-!
# A continuous interval of exact Ramsey numbers

The exception at n = 6 has value 22. All other values in this interval
attain the gap-two upper bound. Each branch uses an unconditional result.
-/

namespace Book


theorem gap_two_through_63 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 63) :
    IsBookRamsey (n-2) n (if n = 6 then 22 else 4*n-3) := by
  interval_cases n
  · exact szekeres 3 1 (by decide) (by decide) (by decide)
  · exact value_2_4
  · exact Board.trivial_core Board.available4 (by decide) (by decide)
  · exact value_4_6
  · exact szekeres 7 1 (by decide) (by decide) (by decide)
  · exact value_6_8
  · exact Board.trivial_core Board.available8 (by decide) (by decide)
  · exact value_8_10
  · exact szekeres 11 1 (by decide) (by decide) (by decide)
  · exact value_10_12
  · exact Board.trivial_core Board.available12 (by decide) (by decide)
  · exact value_12_14
  · exact Board.tile_prime_power Board.available2 13 1 (by decide) (by decide) (by decide) (n := 15) (by decide) (by decide) (by decide)
  · exact value_14_16
  · exact Board.trivial_core Board.available16 (by decide) (by decide)
  · exact value_16_18
  · exact szekeres 19 1 (by decide) (by decide) (by decide)
  · exact value_18_20
  · exact Board.tile_prime_power Board.available4 3 2 (by decide) (by decide) (by decide) (n := 21) (by decide) (by decide) (by decide)
  · exact value_20_22
  · exact szekeres 23 1 (by decide) (by decide) (by decide)
  · exact value_22_24
  · exact Board.tile_prime_power Board.available8 5 1 (by decide) (by decide) (by decide) (n := 25) (by decide) (by decide) (by decide)
  · exact value_24_26
  · exact value_25_27
  · exact value_26_28
  · exact Board.tile_prime_power Board.available4 13 1 (by decide) (by decide) (by decide) (n := 29) (by decide) (by decide) (by decide)
  · exact value_28_30
  · exact szekeres 31 1 (by decide) (by decide) (by decide)
  · exact value_30_32
  · exact value_31_33
  · exact value_32_34
  · exact value_33_35
  · exact value_34_36
  · exact Board.tile_prime_power Board.available4 17 1 (by decide) (by decide) (by decide) (n := 37) (by decide) (by decide) (by decide)
  · exact value_36_38
  · exact Board.tile_prime_power Board.available2 37 1 (by decide) (by decide) (by decide) (n := 39) (by decide) (by decide) (by decide)
  · exact value_38_40
  · exact Board.tile_prime_power Board.available8 3 2 (by decide) (by decide) (by decide) (n := 41) (by decide) (by decide) (by decide)
  · exact value_40_42
  · exact szekeres 43 1 (by decide) (by decide) (by decide)
  · exact value_42_44
  · exact value_43_45
  · exact value_44_46
  · exact szekeres 47 1 (by decide) (by decide) (by decide)
  · exact value_46_48
  · exact Board.tile_prime_power Board.available16 5 1 (by decide) (by decide) (by decide) (n := 49) (by decide) (by decide) (by decide)
  · exact value_48_50
  · exact value_49_51
  · exact value_50_52
  · exact Board.tile_prime_power Board.available4 5 2 (by decide) (by decide) (by decide) (n := 53) (by decide) (by decide) (by decide)
  · exact value_52_54
  · exact Board.tile_prime_power Board.available2 53 1 (by decide) (by decide) (by decide) (n := 55) (by decide) (by decide) (by decide)
  · exact value_54_56
  · exact Board.tile_prime_power Board.available8 13 1 (by decide) (by decide) (by decide) (n := 57) (by decide) (by decide) (by decide)
  · exact value_56_58
  · exact value_57_59
  · exact value_58_60
  · exact Board.tile_prime_power Board.available4 29 1 (by decide) (by decide) (by decide) (n := 61) (by decide) (by decide) (by decide)
  · exact value_60_62
  · exact Board.tile_prime_power Board.available2 61 1 (by decide) (by decide) (by decide) (n := 63) (by decide) (by decide) (by decide)

theorem gap_two_interval (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 63) (hne : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  simpa only [hne, ↓reduceIte] using gap_two_through_63 n lo hi

end Book

/-!
# Sixteen layers

The 16 by 16 pair below yields exact values for every positive order q of
a conference graph, with n = 4q+1. The second sign matrix has nonpositive
off-diagonal inner products. Unlike the first one, it is not Hadamard.
All identities of the pair are checked by the kernel.
-/

namespace Book
namespace Anticommuting
open Barrier

variable {T V : Type} [Fintype T] [Fintype V]
    {H C : T → T → ℤ} {P : V → V → ℤ}

/-- This sufficient condition permits nonzero off-diagonal products in C. -/
structure Pair (H C : T → T → ℤ) : Prop where
  had : Hadamard H
  valid : Valid C
  rows : ∀ i, row C i = 2 + 2 * C i i
  anti : ∀ i j, cross H C i j = 0
  products : ∀ i j, i ≠ j → dot C i j ≤ 0

theorem exact_value (h : Pair H C) (hp : Conference P)
    {n : ℕ} (size : Fintype.card T * Fintype.card V + 4 = 4*n)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have hv := tensor_valid h.had.toSigned h.valid hp
  have card : Fintype.card (T × V) + 4 = 4*n := by rwa [Fintype.card_prod]
  have rows (z : T × V) :
      row (tensor H C P) z = 2 + 2 * tensor H C P z z := by
    rcases z with ⟨i,x⟩
    rw [tensor_row H C hp, h.rows]
    simp [tensor, hp.diag]
  have prod (z w : T × V) (hne : z ≠ w) : dot (tensor H C P) z w ≤ 0 := by
    rcases z with ⟨i,x⟩
    rcases w with ⟨j,y⟩
    rw [tensor_dot H C hp, h.anti, zero_mul, add_zero]
    by_cases e : i = j
    · subst j
      have hxy : x ≠ y := fun eh => hne (by rw [eh])
      have pos : 0 ≤ dot H i i := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
      rw [hp.corr x y hxy, ite_eq_right hxy]
      omega
    · rw [h.had.orth _ _ e, zero_mul, zero_add]
      split
      · exact h.products _ _ e
      · exact le_rfl
  refine ⟨gap_two_upper n hn he, fun m hm => ?_⟩
  apply witness hv _ _ (by omega)
  · intro x y hxy hcol
    have k := four_pages hv hxy hcol
    rw [rows x, rows y] at k
    have := prod x y hxy
    omega
  · intro x y hxy hcol
    have k := four_pages hv hxy hcol
    rw [rows x, rows y] at k
    have := prod x y hxy
    omega

end Anticommuting

namespace Sixteen
open Barrier Anticommuting

/-- The two words are row-major, low bit first, with red encoded by 1. -/
def H := Board.bits 16 0x3e0d685bc70b9e52dcefb98ab37f26ea0d3e5b680bc7529eefdc8ab97fb3ea26
def C := Board.bits 16 0xac6309c6a09f053aca36906c0af950a363acc6099fa03a0536ca6c90f90aa350

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem H_had : Hadamard H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

theorem C_signed : Signed C := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel

theorem C_rows : ∀ i, row C i = 2 + 2 * C i i := by decide +kernel

/-- Two different rows have inner product -8 for a matched pair, 0 otherwise. -/
theorem C_dot : ∀ i j : Fin 16, dot C i j =
    if i = j then 16 else if (i.val + 8) % 16 = j.val then -8 else 0 := by
  decide +kernel

theorem anti : ∀ i j, cross H C i j = 0 := by decide +kernel

theorem checked : Pair H C where
  had := H_had
  valid := ⟨C_signed.symm, fun i j _ => C_signed.sign i j⟩
  rows := C_rows
  anti := anti
  products := by
    intro i j hij
    rw [C_dot, ite_eq_right hij]
    split <;> decide

end Sixteen

/-- Exact value at 4q+1 for every conference graph of positive order q. -/
theorem sixteen_conference {V : Type} [Fintype V] {P : V → V → ℤ}
    (hp : Conference P) (hq : 0 < Fintype.card V) :
    IsBookRamsey (4 * Fintype.card V - 1) (4 * Fintype.card V + 1)
      (16 * Fintype.card V + 1) := by
  have hr := Anticommuting.exact_value (n := 4 * Fintype.card V + 1)
    Sixteen.checked hp (by rw [Fintype.card_fin]; omega) (by omega) (by omega)
  rwa [show 4 * Fintype.card V + 1 - 2 = 4 * Fintype.card V - 1 by omega,
       show 4 * (4 * Fintype.card V + 1) - 3 = 16 * Fintype.card V + 1 by omega] at hr

theorem sixteen_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 1) :
    IsBookRamsey (4 * p ^ e - 1) (4 * p ^ e + 1) (16 * p ^ e + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, fF, X, hc, hX⟩ := has_conference_of_prime_power p e he hq
  rw [← hc]
  exact sixteen_conference hX (by rw [hc]; exact pow_pos hp.pos _)

theorem sixteen_powers_of_seventeen (k : ℕ) :
    IsBookRamsey (4 * 17 ^ (k+1) - 1) (4 * 17 ^ (k+1) + 1) (16 * 17 ^ (k+1) + 1) := by
  apply sixteen_prime_power 17 (k + 1) (by decide) (by omega)
  rw [Nat.pow_mod, show 17 % 4 = 1 by rfl, one_pow]
  rfl

theorem value_67_69 : IsBookRamsey 67 69 273 :=
  sixteen_prime_power 17 1 (by decide) (by decide) (by decide)

end Book

/-!
# A second pair, with thirty-two layers

The proof of exactness reuses the abstract criterion for sixteen layers.
The paired dot products of C have changed from -8 to -24.
-/

namespace Book
namespace ThirtyTwo
open Barrier Anticommuting

/-- The two words are row-major, low bit first, with red encoded by 1. -/
def H := Board.bits 32 0xc839c8c69e639e9c38fa38056ea06e5ff4aff4505d0a5df5526c529304c9043639c8c6c8639e9c9efa380538a06e5f6eaff450f40a5df55d6c529352c9043604c8c6c8399e9c9e63380538fa6e5f6ea0f450f4af5df55d0a5293526c043604c9c6c839c89c9e639e0538fa385f6ea06e50f4aff4f55d0a5d93526c523604c904
def C := Board.bits 32 0xacfa630509a0c65fa0c69f39059c3a63ca93366c90366cc90aaff950500aa3f5faac0563a0095fc6c6a0399f9c05633a93ca6c363690c96caf0a50f90a50f5a36305acfac65f09a09f39a0c63a63059c366cca936cc99036f9500aafa3f5500a0563faac5fc6a009399fc6a0633a9c056c3693cac96c369050f9af0af5a30a50

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

theorem H_had : Hadamard H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

theorem C_signed : Signed C := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel

theorem C_rows : ∀ i, row C i = 2 + 2 * C i i := by decide +kernel

/-- Two different rows have inner product -24 for a matched pair, 0 otherwise. -/
theorem C_dot : ∀ i j : Fin 32, dot C i j =
    if i = j then 32 else if (i.val + 16) % 32 = j.val then -24 else 0 := by
  decide +kernel

theorem anti : ∀ i j, cross H C i j = 0 := by decide +kernel

theorem checked : Pair H C where
  had := H_had
  valid := ⟨C_signed.symm, fun i j _ => C_signed.sign i j⟩
  rows := C_rows
  anti := anti
  products := by
    intro i j hij
    rw [C_dot, ite_eq_right hij]
    split <;> decide

end ThirtyTwo

/-- Exact value at 8q+1 for every conference graph of positive order q. -/
theorem thirtytwo_conference {V : Type} [Fintype V] {P : V → V → ℤ}
    (hp : Conference P) (hq : 0 < Fintype.card V) :
    IsBookRamsey (8 * Fintype.card V - 1) (8 * Fintype.card V + 1)
      (32 * Fintype.card V + 1) := by
  have hr := Anticommuting.exact_value (n := 8 * Fintype.card V + 1)
    ThirtyTwo.checked hp (by rw [Fintype.card_fin]; omega) (by omega) (by omega)
  rwa [show 8 * Fintype.card V + 1 - 2 = 8 * Fintype.card V - 1 by omega,
       show 4 * (8 * Fintype.card V + 1) - 3 = 32 * Fintype.card V + 1 by omega] at hr

theorem thirtytwo_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 1) :
    IsBookRamsey (8 * p ^ e - 1) (8 * p ^ e + 1) (32 * p ^ e + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, fF, X, hc, hX⟩ := has_conference_of_prime_power p e he hq
  rw [← hc]
  exact thirtytwo_conference hX (by rw [hc]; exact pow_pos hp.pos _)

theorem value_135_137 : IsBookRamsey 135 137 545 :=
  thirtytwo_prime_power 17 1 (by decide) (by decide) (by decide)

theorem value_231_233 : IsBookRamsey 231 233 929 :=
  thirtytwo_prime_power 29 1 (by decide) (by decide) (by decide)

end Book

/-!
# An elementary modulo-three obstruction

A symmetric integral matrix of order 4m+2 cannot have square d I when
d has 3-adic valuation exactly one. This uses the integer-valued function
taking values (2,-1,-1) on the three residues. We evaluate its sum over
a quadratic form two different ways. This proof avoids a general
sum-of-two-squares obstruction for conference matrices.
-/

namespace Book.Ternary
open Finset

abbrev F := ZMod 3

private def phase (t : F) : ℤ := if t = 0 then 2 else -1

private theorem drop_two : ∀ t : F, (∑ a : F, ∑ b : F, phase (t+a*a+b*b)) =
    -3 * phase t := by decide +kernel

private theorem vanish : ∀ t u : F, u ≠ 0 → (∑ a : F, phase (t+2*u*a)) = 0 := by
  decide +kernel

variable {V : Type} [Fintype V]

private def sq (x : V → F) : F := ∑ i, x i * x i

private theorem drop_one (m : ℕ) (t : F) :
    (∑ x : Fin (m+1) → F, phase (t + sq x)) =
    ∑ a : F, ∑ x : Fin m → F, phase ((t+a*a) + sq x) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => F)
  rw [← e.sum_comp (fun x => phase (t + sq x)), Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun x _ => ?_))
  have h : sq (e (a,x)) = a*a + sq x := by
    unfold sq
    rw [Fin.sum_univ_succ]
    change (Fin.cons (α := fun _ : Fin (m+1) => F) a x 0) *
        (Fin.cons (α := fun _ : Fin (m+1) => F) a x 0) +
        (∑ i : Fin m, Fin.cons (α := fun _ : Fin (m+1) => F) a x i.succ *
          Fin.cons (α := fun _ : Fin (m+1) => F) a x i.succ) = _
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [h, add_assoc]

private theorem gauss (m : ℕ) (t : F) :
    (∑ x : Fin (2*m) → F, phase (t + sq x)) = (-3 : ℤ)^m * phase t := by
  induction m generalizing t with
  | zero => simp [sq]
  | succ m ih =>
    rw [Nat.mul_succ, drop_one]
    simp_rw [drop_one, ih, ← mul_sum]
    rw [drop_two, pow_succ, mul_assoc]

private theorem gauss_neg [DecidableEq V] (ho : Fintype.card V % 4 = 2) :
    (∑ x : V → F, phase (sq x)) < 0 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, Fintype.card V = 2*(2*m+1) := ⟨Fintype.card V/4, by omega⟩
  let e := Fintype.equivFinOfCardEq hm
  let p := e.arrowCongr (Equiv.refl F)
  have h (x : V → F) : phase (sq x) = phase (0 + sq (p x)) := by
    rw [zero_add]
    congr 1
    exact (e.symm.sum_comp (fun i => x i * x i)).symm
  simp_rw [h]
  rw [p.sum_comp (fun x => phase (0 + sq x)), gauss]
  have hu : Odd (2*m+1) := ⟨m,rfl⟩
  rw [hu.neg_pow, show phase 0 = 2 by rfl]
  have hp : 0 < (3:ℤ)^(2*m+1) := by positivity
  omega

private def act (A : V → V → ℤ) (x : V → F) (i : V) : F := ∑ j, A i j * x j
private def mul (A : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ := ∑ j, A i j * x j
private def rep (x : V → F) (i : V) : ℤ := (x i).val

private theorem cast_mul (A : V → V → ℤ) (x : V → F) (i : V) :
    ((mul A (rep x) i : ℤ) : F) = act A x i := by
  simp [mul, rep, act, F]

private theorem cast_sq (x : V → F) : ((∑ i, rep x i * rep x i : ℤ) : F) = sq x := by
  simp [rep, sq, F]

variable {A : V → V → ℤ} {d : ℤ}

private theorem transpose (hs : ∀ i j, A i j = A j i) (x y : V → F) :
    ∑ i, x i * act A y i = ∑ i, act A x i * y i := by
  simp only [act, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [hs j i]
  ring

private theorem square [DecidableEq V] (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, dot A i j = if i = j then d else 0) (u : V → ℤ) :
    (∑ i, mul A u i * mul A u i) = d * ∑ i, u i * u i := by
  have h (i : V) : (∑ j, A i j * mul A u j) = d*u i := by
    simp only [mul, mul_sum]
    rw [sum_comm]
    have t (k : V) : (∑ j, A i j * (A j k * u k)) = dot A i k * u k := by
      rw [dot, sum_mul]
      refine sum_congr rfl (fun j _ => ?_)
      rw [hs j k, mul_assoc]
    simp_rw [t, ha]
    simp
  calc
    _ = ∑ i, ∑ j, (A i j * u j) * mul A u i := by
      simp only [← sum_mul]
      rfl
    _ = ∑ j, u j * ∑ i, A j i * mul A u i := by
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [hs i j]
      ring
    _ = _ := by
      simp_rw [h]
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by ring)

private theorem mod_nine (k x : ℤ) (hk : k%9 = 3 ∨ k%9 = 6)
    (hd : 9 ∣ k*x) : (x : F) = 0 := by
  have a := Int.emod_eq_zero_of_dvd hd
  rw [Int.mul_emod] at a
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr
  rcases hk with hk | hk <;> rw [hk] at a <;> norm_num <;> omega

private theorem null_norm [DecidableEq V] (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, dot A i j = if i = j then d else 0) (hd : d%9 = 3 ∨ d%9 = 6)
    (x : V → F) (h : ∀ i, act A x i = 0) : sq x = 0 := by
  rw [← cast_sq]
  apply mod_nine d _ hd
  rw [← square hs ha]
  apply dvd_sum
  intro i _
  have h₀ : ((mul A (rep x) i : ℤ) : F) = 0 := (cast_mul A x i).trans (h i)
  have h₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h₀
  exact mul_dvd_mul h₃ h₃

private theorem image_norm [DecidableEq V] (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, dot A i j = if i = j then d else 0) (hd : d%9 = 3 ∨ d%9 = 6)
    (y : V → F) : sq (act A y) = 0 := by
  have d0 : (d : F) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by norm_num; omega)
  have h := congrArg (fun n : ℤ => (n : F)) (square hs ha (rep y))
  simp only [Int.cast_sum, Int.cast_mul, cast_mul, d0, zero_mul] at h
  exact h

private theorem expand [DecidableEq V] (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, dot A i j = if i = j then d else 0) (hd : d%9 = 3 ∨ d%9 = 6)
    (x y : V → F) :
    sq (x + act A y) = sq x + 2 * ∑ i, act A x i * y i := by
  rw [← transpose hs, ← add_zero (sq x + _), ← image_norm hs ha hd y]
  simp only [sq, Pi.add_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

private theorem inner [DecidableEq V] (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, dot A i j = if i = j then d else 0) (hd : d%9 = 3 ∨ d%9 = 6)
    (x : V → F) : 0 ≤ ∑ y : V → F, phase (sq (x + act A y)) := by
  simp_rw [expand hs ha hd]
  by_cases h : ∀ i, act A x i = 0
  · simp [null_norm hs ha hd x h, h, phase]
  push Not at h
  obtain ⟨j,hj⟩ := h
  let f := fun y : V → F => phase (sq x + 2 * ∑ i, act A x i * y i)
  let shift := fun a : F => fun i : V => if j = i then a else 0
  have pv (y : V → F) : ∑ a : F, f (y + shift a) = 0 := by
    have at_a (a : F) : f (y + shift a) =
        phase (sq x + 2 * (∑ i, act A x i * y i) + 2 * act A x j * a) := by
      simp only [f, shift, Pi.add_apply, mul_add, sum_add_distrib, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, ↓reduceIte]
      congr 1
      ring
    simp_rw [at_a]
    exact vanish _ _ hj
  have s : ∑ a : F, ∑ y : V → F, f (y + shift a) = 0 := by
    rw [sum_comm]
    simp [pv]
  have rep_sum (a : F) : ∑ y : V → F, f (y + shift a) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addRight (shift a)) f
  simp only [rep_sum, sum_const, card_univ, show Fintype.card F = 3 from ZMod.card 3,
    nsmul_eq_mul, Nat.cast_ofNat] at s
  change 0 ≤ ∑ y, f y
  omega

/-- A ternary obstruction to symmetric integral orthogonal rows of a given norm. -/
theorem obstruction [DecidableEq V] (ho : Fintype.card V % 4 = 2)
    (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i j, dot A i j = if i = j then d else 0)
    (hd : d%9 = 3 ∨ d%9 = 6) : False := by
  have hb : 0 ≤ ∑ x : V → F, ∑ y : V → F, phase (sq (x + act A y)) :=
    sum_nonneg (fun x _ => inner hs ha hd x)
  rw [sum_comm] at hb
  have h (y : V → F) : (∑ x : V → F, phase (sq (x + act A y))) =
      ∑ x : V → F, phase (sq x) := Equiv.sum_comp (Equiv.addRight (act A y)) (fun x => phase (sq x))
  simp only [h, sum_const, card_univ, nsmul_eq_mul] at hb
  exact (not_lt_of_ge hb) (mul_neg_of_pos_of_neg (by exact_mod_cast Fintype.card_pos)
    (gauss_neg ho))

end Book.Ternary

/-!
# An infinite subfamily distinguished by congruences

We compare exact parameter values, not discovery dates. The theorems
below rule out particular numerical conditions: the square condition,
the base case n = 2q+1 of an odd-order core, and the bordered construction
with a symmetric conference matrix and the displayed tile orders.
They do not rule out competing constructions with other inputs.
-/

namespace Book
open Finset

namespace Board

private theorem four {a b c : ℤ} (ha : Sign a) (hb : Sign b) (hc : Sign c) :
    4 ∣ a*b + b*c + c*a + 1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> decide

variable {V : Type} [Fintype V] {D : V → V → ℤ}

/-- The order of a nonempty symmetric conference matrix is 2 mod 4. -/
theorem Border.order (h : Border D) (hp : 0 < Fintype.card V) : Fintype.card V % 4 = 2 := by
  classical
  let e := Fintype.equivFin V
  let i := e.symm ⟨0,hp⟩
  have gt : 1 < Fintype.card V := by
    by_contra! hl
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hl
    have z : ∀ x, D i x = 0 := fun x => by rw [Subsingleton.elim x i, h.diag]
    have bad := h.length i
    simp [dot,z] at bad
  by_cases small : Fintype.card V = 2
  · omega
  let j := e.symm ⟨1,gt⟩
  let k := e.symm ⟨2,by omega⟩
  have ij : i ≠ j := fun q => by have bad := congrArg Fin.val (e.symm.injective q); simp at bad
  have jk : j ≠ k := fun q => by have bad := congrArg Fin.val (e.symm.injective q); simp at bad
  have ki : k ≠ i := fun q => by have bad := congrArg Fin.val (e.symm.injective q); simp at bad
  let a := D i j
  let b := D j k
  let c := D k i
  have tri : 4 ∣ a*b + b*c + c*a + 1 :=
    four (h.valid.2 _ _ ij) (h.valid.2 _ _ jk) (h.valid.2 _ _ ki)
  have point (x : V) : 4 ∣ D i x*D j x + D j x*D k x + D k x*D i x + 1 -
      (if i=x then c*a+1 else 0) - (if j=x then a*b+1 else 0) - (if k=x then b*c+1 else 0) := by
    by_cases hi : i=x
    · subst x
      simp only [a,c,h.diag,ij.symm,ki,h.valid.1 j i,↓reduceIte]
      ring_nf
      exact dvd_zero _
    by_cases hj : j=x
    · subst x
      simp only [a,b,h.diag,ij,jk.symm,h.valid.1 k j,↓reduceIte]
      ring_nf
      exact dvd_zero _
    by_cases hk : k=x
    · subst x
      simp only [b,c,h.diag,ki.symm,jk,h.valid.1 i k,↓reduceIte]
      ring_nf
      exact dvd_zero _
    simp only [hi,hj,hk,↓reduceIte,sub_zero]
    exact four (h.valid.2 _ _ hi) (h.valid.2 _ _ hj) (h.valid.2 _ _ hk)
  have div := dvd_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
    sum_const, card_univ, nsmul_eq_mul, mul_one] at div
  change 4 ∣ dot D i j + dot D j k + dot D k i + (Fintype.card V : ℤ)
      - (c*a+1) - (a*b+1) - (b*c+1) at div
  rw [h.orth _ _ ij, h.orth _ _ jk, h.orth _ _ ki] at div
  omega

/-- A second restriction. The symmetric conference matrix of order 34
needed by the tile of order 4 at n=69 cannot exist. -/
theorem Border.mod_three (h : Border D) (hp : 0 < Fintype.card V) :
    Fintype.card V % 9 ≠ 4 ∧ Fintype.card V % 9 ≠ 7 := by
  classical
  have norm (i : V) : dot D i i = Fintype.card V - (1 : ℤ) := by
    have p (j : V) : D i j * D i j = 1 - if i = j then 1 else 0 := by
      by_cases e : i=j
      · simp [e,h.diag]
      · rcases h.valid.2 i j e with t|t <;> norm_num [t,e]
    simp [dot,p,sum_sub_distrib]
  have eq (i j : V) : dot D i j =
      if i=j then Fintype.card V - (1 : ℤ) else 0 := by
    by_cases e : i=j
    · simp [e,norm]
    · simp [e,h.orth i j e]
  by_contra bad
  exact Ternary.obstruction (h.order hp) h.valid.1 eq (by omega)

end Board

abbrev seventeenIndex (r : ℕ) := 4 * 17^(2*r+1) + 1

theorem seventeen_mod (r : ℕ) : seventeenIndex r % 144 = 69 := by
  have h : (17:ℕ)^(2*r+1) % 36 = 17 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show (17:ℕ)^2 % 36 = 1 by rfl, one_pow]
    rfl
  unfold seventeenIndex
  omega

theorem seventeen_exact (r : ℕ) :
    IsBookRamsey (seventeenIndex r - 2) (seventeenIndex r) (4 * seventeenIndex r - 3) := by
  have k := sixteen_powers_of_seventeen (2*r)
  unfold seventeenIndex
  rw [show 4*17^(2*r+1)+1-2 = 4*17^(2*r+1)-1 by omega,
      show 4*(4*17^(2*r+1)+1)-3 = 16*17^(2*r+1)+1 by omega]
  exact k

theorem seventeen_not_square (r : ℕ) : ¬IsSquare (2*seventeenIndex r-2) := by
  rintro ⟨a,ha⟩
  have h := seventeen_mod r
  have v : (a*a)%16 = 8 := by omega
  rw [Nat.mul_mod] at v
  have u : ∀ x : Fin 16, (x.val*x.val)%16 ≠ 8 := by decide +kernel
  exact u ⟨a%16, Nat.mod_lt _ (by decide)⟩ v

/-- The five explicit tile orders and all multiples of eight cannot realize
the same numerical parameters via a bordered symmetric conference matrix.
This does not exclude other orders of the tile. -/
theorem seventeen_no_board (r m : ℕ) (hm : m=2 ∨ m=4 ∨ m=12 ∨ 8 ∣ m)
    {V : Type} [Fintype V] {D : V → V → ℤ} (h : Board.Border D) :
    m * Fintype.card V + 2 ≠ 2 * seventeenIndex r := by
  intro e
  have n := seventeen_mod r
  have pos : 0 < Fintype.card V := by
    by_contra! ht
    rw [show Fintype.card V = 0 by omega, mul_zero] at e
    omega
  have ord := h.order pos
  have mod := h.mod_three pos
  rcases hm with rfl|rfl|rfl|⟨k,hk⟩
  · omega
  · omega
  · omega
  · rw [hk, mul_assoc] at e
    have xx : (k * Fintype.card V) % 2 = 0 :=
      (Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (show 2 ∣ Fintype.card V by omega) k))
    omega

end Book

/-!
# A Hadamard construction for books two pages apart

A Hadamard matrix of order h = 4u supplies h − 1 pairwise orthogonal
balanced sign vectors vᵢ of length h. The vertices are h − 1 groups of
size h. Block (i,j) is the negative outer product of vⱼ with vᵢ.
The sign matrix is symmetric, has diagonal −1 and has every row sum 0.
Its row inner products for distinct vertices equal −h within one group
and 0 between groups. This produces a regular graph of degree h(h−1)/2.
It is the divisible design graph in Kabanov's Construction 1 with q = 2,
r = u and all-ones incidence matrix (https://arxiv.org/pdf/2502.12503#page=3).

The upper bound is the Dai–Lin theorem proved in Book.Gap. The finite
field specialization uses Paley's classical type I Hadamard construction.
-/

namespace Book
namespace Design

open Finset
variable {I X : Type} [Fintype I] [Fintype X]

/-- The sign matrix uses +1 for blue, with the diagonal retained in sums. -/
def block (v : I → X → ℤ) (a b : I × X) : ℤ := -(v a.1 b.2 * v b.1 a.2)

/-- After normalizing and removing a single row of a Hadamard matrix. -/
structure Frame (v : I → X → ℤ) : Prop where
  sign : ∀ i x, Sign (v i x)
  balanced : ∀ i, (∑ x, v i x) = 0
  ortho : ∀ i j, i ≠ j → (∑ x, v i x * v j x) = 0
  dual : ∀ x y, x ≠ y → (∑ i, v i x * v i y) = -1

variable {v : I → X → ℤ}

private theorem square {z : ℤ} (hz : Sign z) : z*z = 1 := by
  rcases hz with rfl | rfl <;> decide

theorem valid (h : Frame v) : Valid (block v) := by
  constructor
  · intro a b
    exact congrArg Neg.neg (mul_comm _ _)
  · intro a b _
    unfold block
    rcases h.sign a.1 b.2 with ha | ha <;> rcases h.sign b.1 a.2 with hb | hb <;>
      simp [ha, hb, Sign]

theorem diag (h : Frame v) (a : I × X) : block v a a = -1 := by
  rw [block, square (h.sign _ _)]

theorem rows (h : Frame v) (a : I × X) : row (block v) a = 0 := by
  unfold row
  rw [Fintype.sum_prod_type]
  simp [block, sum_neg_distrib, ← sum_mul, h.balanced]

/-- The inner product factors into two independent sums. -/
theorem product (a b : I × X) :
    dot (block v) a b =
      (∑ x, v a.1 x * v b.1 x) * ∑ i, v i a.2 * v i b.2 := by
  unfold dot
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  simp only [block]
  ring

theorem nonpos (h : Frame v) (a b : I × X) (hne : a ≠ b) :
    dot (block v) a b ≤ 0 := by
  rw [product]
  by_cases e : a.1 = b.1
  · have ne : a.2 ≠ b.2 := fun h => hne (Prod.ext e h)
    rw [e, h.dual _ _ ne]
    simp [square (h.sign _ _)]
  · rw [h.ortho _ _ e, zero_mul]

theorem exact_of_frame (h : Frame v) {n : ℕ} (hn : 3 ≤ n) (he : n ≠ 6)
    (hc : Fintype.card I * Fintype.card X = 4 * (n - 1)) :
    IsBookRamsey (n - 2) n (4*n - 3) := by
  classical
  refine ⟨gap_two_upper n hn he, ?_⟩
  intro m hm
  have card : Fintype.card (I × X) = 4 * (n - 1) := by rw [Fintype.card_prod, hc]
  apply witness (valid h) _ _ (by omega)
  · intro x y hxy ht
    have e := four_pages (valid h) hxy ht
    rw [rows h, rows h, diag h, diag h, card] at e
    have d := nonpos h x y hxy
    omega
  · intro x y hxy ht
    have e := four_pages (valid h) hxy ht
    rw [rows h, rows h, diag h, diag h, card] at e
    have d := nonpos h x y hxy
    omega

/-- The only hypotheses on a square Hadamard matrix are its signs and
pairwise orthogonal rows. Symmetry and normalization are unnecessary. -/
structure Hadamard (H : X → X → ℤ) : Prop where
  sign : ∀ i j, Sign (H i j)
  ortho : ∀ i j, i ≠ j → dot H i j = 0

variable {H : X → X → ℤ}

open Matrix in
theorem columns (h : Hadamard H) (x y : X) (hne : x ≠ y) :
    (∑ i, H i x * H i y) = 0 := by
  classical
  let N : ℚ := Fintype.card X
  let A : Matrix X X ℚ := Matrix.of fun i j => (H i j : ℚ)
  have hn : N ≠ 0 := by
    unfold N
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)).ne'
  have hA : A * Aᵀ = N • 1 := by
    ext i j
    have row_prod : (A * Aᵀ) i j = (dot H i j : ℚ) := by
      simp [Matrix.mul_apply, A, dot]
    rw [row_prod]
    by_cases e : i = j
    · subst j
      simp [dot, square (h.sign _ _), N]
    · simp [h.ortho _ _ e, e]
  have left_inv : (N⁻¹ • Aᵀ) * A = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hB : Aᵀ * A = N • 1 := by
    rw [← left_inv, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have eq := congrArg (fun M : Matrix X X ℚ => M x y) hB
  simp [Matrix.mul_apply, A, hne, Function.swap] at eq
  exact_mod_cast eq

section Normalize

variable [DecidableEq X]

/-- Normalize each column by the sign in row p and omit that row. -/
def normalize (H : X → X → ℤ) (p : X) (i : (univ : Finset X).erase p) (x : X) : ℤ :=
  H i x * H p x

theorem frame (h : Hadamard H) (p : X) : Frame (normalize H p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    unfold normalize
    rcases h.sign i x with a | a <;> rcases h.sign p x with b | b <;>
      simp [a, b, Sign]
  · intro i
    exact h.ortho i p (mem_erase.mp i.property).1
  · intro i j ne
    have hij : (i : X) ≠ (j : X) := fun e => ne (Subtype.ext e)
    refine Eq.trans ?_ (h.ortho _ _ hij)
    unfold dot
    apply sum_congr rfl
    intro x _
    unfold normalize
    rw [mul_mul_mul_comm, square (h.sign p x), mul_one]
  · intro x y ne
    have aux : (∑ i ∈ univ.erase p, H i x * H i y) + H p x * H p y = 0 :=
      (sum_erase_add _ (fun i => H i x * H i y) (mem_univ p)).trans (columns h x y ne)
    calc
      _ = (∑ i ∈ univ.erase p, H i x * H i y) * (H p x * H p y) := by
        rw [sum_mul, ← sum_attach (univ.erase p) (fun i => H i x * H i y * (H p x * H p y))]
        apply sum_congr rfl
        intro i _
        exact mul_mul_mul_comm _ _ _ _
      _ = -1 := by
        rw [eq_neg_of_add_eq_zero_left aux, neg_mul, mul_mul_mul_comm,
          square (h.sign p x), square (h.sign p y), mul_one]

end Normalize
end Design

/-- Every Hadamard order 4u yields an exact gap-two value. -/
theorem of_hadamard {X : Type} [Fintype X] {H : X → X → ℤ}
    (h : Design.Hadamard H) {u : ℕ} (hu : 0 < u) (hc : Fintype.card X = 4*u) :
    IsBookRamsey (u * (4*u-1) - 1) (u * (4*u-1) + 1) (4 * (u * (4*u-1)) + 1) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have bound : u * (4*u-1) = 3 ∨ 14 ≤ u * (4*u-1) := by
    by_cases e : u = 1
    · left
      simp [e]
    · exact Or.inr (Nat.mul_le_mul (by omega : 2 ≤ u) (by omega : 7 ≤ 4*u-1))
  have he := Design.exact_of_frame (Design.frame h p) (n := u * (4*u-1) + 1)
    (by omega) (by omega) (by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hc]
      simp only [Nat.add_sub_cancel]
      ring)
  rwa [show u * (4*u-1) + 1 - 2 = u * (4*u-1) - 1 by omega,
    show 4 * (u * (4*u-1) + 1) - 3 = 4 * (u * (4*u-1)) + 1 by omega] at he

namespace Design

open Finset

section Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A normalized Paley matrix of type I. The extra index is `none`. -/
noncomputable def paleyH : Option F → Option F → ℤ
  | none, _ => 1
  | some _, none => 1
  | some i, some x => paley i x - if i = x then 1 else 0

theorem paley_hadamard (hq : Fintype.card F % 4 = 3) :
    Hadamard (paleyH (F := F)) := by
  have hc : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr hq
  have anti (i j : F) : paley j i = -paley i j := by
    unfold paley
    rw [show j - i = (-1 : F) * (i - j) by ring, map_mul, hneg, neg_one_mul]
  have rowsum (i : F) : (∑ x, paley i x) = 0 :=
    ((Equiv.subLeft i).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  constructor
  · rintro (_ | i) (_ | x)
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · by_cases e : i = x
      · simp [paleyH, e, paley, Sign]
      · simp only [paleyH, e, ↓reduceIte, sub_zero]
        exact (quadraticChar_dichotomy (sub_ne_zero.mpr e)).symm
  · rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · simp [dot, Fintype.sum_option, paleyH, sum_sub_distrib, rowsum]
    · simp [dot, Fintype.sum_option, paleyH, sum_sub_distrib, rowsum]
    · have ne : i ≠ j := fun e => h (congrArg some e)
      have eq (x : F) :
          paleyH (some i) (some x) * paleyH (some j) (some x) =
          paley i x * paley j x - (if i = x then paley j x else 0) -
          (if j = x then paley i x else 0) := by
        by_cases hi : i = x <;> by_cases hj : j = x
        · exact (ne (hi.trans hj.symm)).elim
        · simp [paleyH, hi, hj, sub_mul]
        · simp [paleyH, hi, hj, mul_sub]
        · simp [paleyH, hi, hj]
      unfold dot
      rw [Fintype.sum_option]
      simp only [eq, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
      have hd : (∑ x, paley i x * paley j x) = -1 := paley_dot hc i j ne
      rw [hd, anti i j]
      simp [paleyH]

end Paley

end Design

/-- Type I Paley matrices produce the order q(q+1)+1 for each prime
power q ≡ 3 mod 4. The larger book has q(q+1)/4 + 1 pages. -/
theorem design_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 3) :
    IsBookRamsey ((p^e+1)/4 * p^e - 1) ((p^e+1)/4 * p^e + 1) (p^e * (p^e+1) + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have eq : 4 * ((p^e+1)/4) = p^e + 1 := by omega
  have h := of_hadamard
    (Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq))
    (u := (p^e+1)/4) (by omega) (by rw [Fintype.card_option, card, eq])
  rw [eq, Nat.add_sub_cancel, ← mul_assoc, eq, mul_comm (p^e+1) (p^e)] at h
  exact h

/-- Odd powers of a prime p ≡ 3 mod 8 give even book sizes.
The inequality makes the unboundedness of each such family explicit. -/
theorem design_odd_powers (p k : ℕ) (hp : p.Prime) (h8 : p % 8 = 3) :
    let q := p^(2*k+1)
    let n := (q+1)/4 * q + 1
    k < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) := by
  let q := p^(2*k+1)
  have mod8 : q % 8 = 3 := by
    have sq : p^2 % 8 = 1 := by rw [Nat.pow_mod, h8]
    unfold q
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod (p^2), sq, one_pow, h8]
    decide
  have large : k < q := lt_of_le_of_lt (by omega : k ≤ 2*k+1) (Nat.lt_pow_self hp.one_lt)
  have hu : 1 ≤ (q+1)/4 := by omega
  have hmul : q ≤ (q+1)/4 * q := by simpa using Nat.mul_le_mul_right q hu
  change k < (q+1)/4 * q + 1 ∧ Even ((q+1)/4 * q + 1) ∧
    IsBookRamsey ((q+1)/4 * q + 1 - 2) ((q+1)/4 * q + 1) (4 * ((q+1)/4 * q + 1) - 3)
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show (q+1)/4 % 2 = 1 by omega,
      show q % 2 = 1 by omega]
  · have eq : 4 * ((q+1)/4) = q+1 := by omega
    have size : 4 * ((q+1)/4 * q + 1) - 3 = q * (q+1) + 1 := by
      rw [mul_add, ← mul_assoc, eq, mul_comm (q+1) q]
      omega
    rw [size, show (q+1)/4 * q + 1 - 2 = (q+1)/4 * q - 1 by omega]
    exact design_prime_power p (2*k+1) hp (by omega) (by change q % 4 = 3; omega)

theorem design_powers_of_three (k : ℕ) :
    let q := 3^(2*k+1)
    let n := (q+1)/4 * q + 1
    k < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) :=
  design_odd_powers 3 k (by decide) (by decide)

theorem design_powers_of_nineteen (k : ℕ) :
    let q := 19^(2*k+1)
    let n := (q+1)/4 * q + 1
    k < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) :=
  design_odd_powers 19 k (by decide) (by decide)

/-- The gap-two upper bound is sharp for arbitrarily large even n. -/
theorem design_even_unbounded (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) :=
  ⟨_, design_powers_of_three B⟩

theorem design_32_34 : IsBookRamsey 32 34 133 :=
  design_prime_power 11 1 (by decide) (by decide) (by decide)

theorem value_94_96 : IsBookRamsey 94 96 381 :=
  design_prime_power 19 1 (by decide) (by decide) (by decide)

theorem value_188_190 : IsBookRamsey 188 190 757 :=
  design_prime_power 3 3 (by decide) (by decide) (by decide)

theorem value_472_474 : IsBookRamsey 472 474 1893 :=
  design_prime_power 43 1 (by decide) (by decide) (by decide)

end Book

/-!
# A skew conference construction for book Ramsey numbers two pages apart

For q ≡ 3 modulo 4, let F be the skew Paley conference matrix of order q+1.
Its columns are permuted by negation, with a sign change at infinity.
The resulting matrix D is symmetric and anticommutes with that signed
permutation J. The construction below also works for any such pair D,J.

The large matrix is assembled from a sparse positive component and a
complementary negative component. On vectors of the form (x,x) and (x,-x)
it acts by twice the respective component. The row products of the large
matrix vanish except on the diagonal and between matched vertices.
-/

namespace Book
namespace Skew
open Finset

/-! ## Four by four blocks -/

private def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private abbrev Block := Fin 4 → Fin 4 → ℤ

private def R : Block :=
  four (four (-1) 1 1 (-1)) (four 1 1 1 1)
    (four 1 1 (-1) (-1)) (four (-1) 1 (-1) 1)

private def W : Block :=
  four (four 1 0 0 1) (four 0 1 1 0)
    (four 0 1 (-1) 0) (four 1 0 0 (-1))

private def fixedPos : Block :=
  four (four 0 1 1 0) (four 1 0 0 1)
    (four 1 0 0 (-1)) (four 0 1 (-1) 0)

private def fixedNeg : Block :=
  four (four 0 (-1) 1 0) (four (-1) 0 0 1)
    (four 1 0 0 1) (four 0 1 1 0)

private def moving : Block :=
  four (four 0 (-1) 1 0) (four 1 0 0 1)
    (four 1 0 0 (-1)) (four 0 1 1 0)

private def tile : Fin 4 → Block :=
  four fixedPos fixedNeg moving (fun i j => moving j i)

private def flip : Fin 4 → Fin 4 := four 0 1 3 2

private def mixed (i j : Fin 4) : ℤ := ∑ k, R i k * W j k

private theorem symmR : ∀ i j, R i j = R j i := by decide +kernel
private theorem symmW : ∀ i j, W i j = W j i := by decide +kernel
private theorem mix_symm : ∀ i j, mixed i j = mixed j i := by decide +kernel
private theorem symmTile : ∀ t i j, tile t i j = tile (flip t) j i := by decide +kernel
private theorem diagTile : ∀ t i, tile t i i = 0 := by decide +kernel

private theorem dotR : ∀ i j, dot R i j = if i = j then 4 else 0 := by decide +kernel
private theorem dotW : ∀ i j, dot W i j = if i = j then 2 else 0 := by decide +kernel

private theorem dotTile : ∀ t i j, dot (tile t) i j = if i = j then 2 else 0 := by
  decide +kernel

private theorem signR : ∀ i j, Sign (R i j) := by
  unfold Sign
  decide +kernel

private theorem signTile : ∀ t i j,
    Sign (tile t i j + W i j) ∧ Sign (tile t i j - W i j) := by
  unfold Sign
  decide +kernel

private def pick (t d : ℤ) : Fin 4 :=
  if d = 0 then (if t = 1 then 0 else 1) else if 0 < d then 2 else 3

private theorem pick_neg (t d : ℤ) : pick t (-d) = flip (pick t d) := by
  unfold pick
  split_ifs <;> first | rfl | omega

private theorem fixed_row {t : ℤ} (h : Sign t) :
    ∀ i, row (tile (pick t 0)) i = 1 + t * W i i := by
  rcases h with rfl | rfl <;> decide +kernel

private theorem moving_row (t : ℤ) {d : ℤ} (h : Sign d) :
    ∀ i, row (tile (pick t d)) i = 1 + d * R i i := by
  rcases h with rfl | rfl
  · rw [show pick t (-1) = 3 by rfl]
    decide +kernel
  · rw [show pick t 1 = 2 by rfl]
    decide +kernel

private theorem block_dot (a b c d : ℤ) (i j : Fin 4) :
    (∑ k, (a * R i k + b * W i k) * (c * R j k + d * W j k)) =
      a * c * dot R i j + b * d * dot W i j + (a * d + b * c) * mixed i j := by
  have hm : b * c * mixed i j = b * c * mixed j i := by rw [mix_symm i j]
  rw [add_mul (a * d), hm]
  unfold dot mixed
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

/-! ## A symmetric weighing matrix and its missing signed permutation -/

/-- D and J have disjoint complementary support. The cross condition
expresses the off-diagonal and diagonal cancellation in DJ + JD. -/
structure Pattern (V : Type) [Fintype V] where
  rev : V → V
  s : V → ℤ
  D : V → V → ℤ
  inv : Function.Involutive rev
  sign : ∀ x, Sign (s x)
  same : ∀ x, s (rev x) = s x
  symm : ∀ x y, D x y = D y x
  zero : ∀ x, D x (rev x) = 0
  full : ∀ x y, rev x ≠ y → Sign (D x y)
  orth : ∀ x y, x ≠ y → dot D x y = 0
  cross : ∀ x y, D x (rev y) * s y + D y (rev x) * s x = 0

namespace Pattern

variable {V : Type} [Fintype V] (p : Pattern V)

private def mode (x : V) : Fin 4 := pick (p.s x) (p.D x x)

private theorem rev_mode (x : V) : p.mode (p.rev x) = flip (p.mode x) := by
  have hc := p.cross x (p.rev x)
  rw [p.inv x, p.same] at hc
  have hd : p.D (p.rev x) (p.rev x) = -p.D x x := by
    rcases p.sign x with hs | hs <;> rw [hs] at hc <;> omega
  rw [mode, p.same, hd, pick_neg, mode]

variable [DecidableEq V]

private def J (x y : V) : ℤ := if p.rev x = y then p.s x else 0

private def pos (u v : V × Fin 4) : ℤ :=
  if p.rev u.1 = v.1 then tile (p.mode u.1) u.2 v.2 else 0

private def neg (u v : V × Fin 4) : ℤ :=
  p.D u.1 v.1 * R u.2 v.2 + p.J u.1 v.1 * W u.2 v.2

omit [DecidableEq V] in
private theorem rev_eq (x y : V) : p.rev x = y ↔ p.rev y = x := by
  constructor
  · rintro rfl
    exact p.inv x
  · rintro rfl
    exact p.inv y

private theorem symmJ (x y : V) : p.J x y = p.J y x := by
  by_cases h : p.rev x = y
  · subst y
    simp only [J, p.inv x, p.same, ↓reduceIte]
  · simp [J, h, mt (p.rev_eq x y).mpr h]

private theorem pos_symm (u v : V × Fin 4) : p.pos u v = p.pos v u := by
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  by_cases h : p.rev x = y
  · subst y
    simp only [pos, p.inv x, p.rev_mode, ↓reduceIte]
    exact symmTile _ _ _
  · simp [pos, h, mt (p.rev_eq x y).mpr h]

private theorem neg_symm (u v : V × Fin 4) : p.neg u v = p.neg v u := by
  unfold neg
  rw [p.symm u.1 v.1, p.symmJ u.1 v.1, symmR u.2 v.2, symmW u.2 v.2]

private theorem signs (u v : V × Fin 4) :
    Sign (p.pos u v + p.neg u v) ∧ Sign (p.pos u v - p.neg u v) := by
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  by_cases h : p.rev x = y
  · subst y
    have ht := signTile (p.mode x) i j
    rcases p.sign x with e | e
    · simpa [pos, neg, J, p.zero, e, sub_eq_add_neg] using ht.symm
    · simpa [pos, neg, J, p.zero, e] using ht
  · rcases p.full x y h with hd | hd <;> rcases signR i j with hr | hr <;>
      norm_num [pos, neg, J, h, hd, hr, Sign]

private theorem pos_rows (x : V) (i : Fin 4) :
    row p.pos (x,i) = 1 + p.pos (x,i) (x,i) + p.neg (x,i) (x,i) := by
  have e : row p.pos (x,i) = row (tile (p.mode x)) i := by
    unfold row
    rw [Fintype.sum_prod_type, sum_comm]
    simp [pos]
  rw [e]
  by_cases h : p.rev x = x
  · have hz : p.D x x = 0 := by simpa only [h] using p.zero x
    simp only [pos, neg, mode, J, h, hz, diagTile, ↓reduceIte,
      zero_mul, zero_add, add_zero, fixed_row (p.sign x)]
  · simp only [pos, neg, mode, J, h, ↓reduceIte, zero_mul, add_zero,
      moving_row (p.s x) (p.full x x h)]

private theorem pos_dot (x y : V) (i j : Fin 4) :
    dot p.pos (x,i) (y,j) = if x = y then dot W i j else 0 := by
  unfold dot
  rw [Fintype.sum_prod_type, sum_comm]
  by_cases h : x = y
  · subst y
    simp only [pos, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    exact (dotTile _ _ _).trans (dotW _ _).symm
  · have e : p.rev x ≠ p.rev y := p.inv.injective.ne h
    simp [pos, ite_mul, h, e]

private theorem dotJ (x y : V) : dot p.J x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    rcases p.sign x with e | e <;> simp [dot, J, e]
  · have e : p.rev x ≠ p.rev y := p.inv.injective.ne h
    simp [dot, J, ite_mul, h, e]

private theorem neg_dot (x y : V) (i j : Fin 4) :
    dot p.neg (x,i) (y,j) = dot p.D x y * dot R i j + dot p.pos (x,i) (y,j) := by
  have h₁ : (∑ z, p.D x z * p.J y z) = p.D x (p.rev y) * p.s y := by
    simp [J, mul_ite]
  have h₂ : (∑ z, p.J x z * p.D y z) = p.D y (p.rev x) * p.s x := by
    simp [J, ite_mul, mul_comm]
  have prod : dot p.neg (x,i) (y,j) =
      dot p.D x y * dot R i j + dot p.J x y * dot W i j := by
    unfold dot
    rw [Fintype.sum_prod_type]
    simp only [neg, block_dot, sum_add_distrib, ← sum_mul, h₁, h₂, p.cross,
      zero_mul, add_zero]
    rfl
  rw [prod, p.dotJ, p.pos_dot]
  split <;> simp

/-! ## Assembly and page counts -/

/-- The two components have complementary nonzero positions. -/
def mat (u v : (V × Fin 4) × Bool) : ℤ :=
  p.pos u.1 v.1 + if u.2 = v.2 then p.neg u.1 v.1 else -p.neg u.1 v.1

theorem valid : Valid p.mat := by
  constructor
  · intro u v
    unfold mat
    simp only [p.pos_symm u.1 v.1, p.neg_symm u.1 v.1, eq_comm (a := u.2) (b := v.2)]
  · intro u v _
    unfold mat
    split
    · exact (p.signs _ _).1
    · rw [← sub_eq_add_neg]
      exact (p.signs _ _).2

theorem rows (u : (V × Fin 4) × Bool) : row p.mat u = 2 + 2 * p.mat u u := by
  rcases u with ⟨⟨x,i⟩,a⟩
  have sum_bit (w : V × Fin 4) : (∑ b, p.mat ((x,i),a) (w,b)) = 2 * p.pos (x,i) w := by
    cases a <;>
      simp only [Fintype.sum_bool, mat, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      ring
  unfold row
  rw [Fintype.sum_prod_type]
  simp_rw [sum_bit]
  rw [← mul_sum]
  change 2 * row p.pos (x,i) = _
  rw [p.pos_rows]
  simp only [mat, ↓reduceIte]
  ring

private theorem mat_dot (u v : V × Fin 4) (a b : Bool) :
    dot p.mat (u,a) (v,b) =
      2 * dot p.pos u v + (if a = b then 2 else -2) * dot p.neg u v := by
  have sum_bit (w : V × Fin 4) :
      (∑ c, p.mat (u,a) (w,c) * p.mat (v,b) (w,c)) =
        2 * (p.pos u w * p.pos v w) +
          (if a = b then 2 else -2) * (p.neg u w * p.neg v w) := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, mat, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      ring
  unfold dot
  rw [Fintype.sum_prod_type]
  simp_rw [sum_bit]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

theorem nonpos (u v : (V × Fin 4) × Bool) (hne : u ≠ v) : dot p.mat u v ≤ 0 := by
  rcases u with ⟨⟨x,i⟩,a⟩
  rcases v with ⟨⟨y,j⟩,b⟩
  rw [p.mat_dot, p.neg_dot, p.pos_dot, dotR, dotW]
  by_cases ex : x = y
  · subst y
    by_cases ei : i = j
    · subst j
      have eb : a ≠ b := fun e => hne (by rw [e])
      have h : 0 ≤ dot p.D x x := sum_nonneg (fun _ _ => mul_self_nonneg _)
      rw [ite_eq_right eb, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      omega
    · simp [ei]
  · simp [ex, p.orth x y ex]

omit [DecidableEq V] in
theorem exact_value (b : Pattern V) {n : ℕ} (h : n = 2 * Fintype.card V + 1) (hn : 3 ≤ n) :
    IsBookRamsey (n - 2) n (4*n - 3) := by
  classical
  have card : Fintype.card ((V × Fin 4) × Bool) + 4 = 4*n := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  refine ⟨gap_two_upper n hn (by omega), fun m hm => ?_⟩
  apply witness b.valid _ _ (by omega)
  · intro x y hxy ht
    have e := four_pages b.valid hxy ht
    rw [b.rows, b.rows] at e
    have := b.nonpos x y hxy
    omega
  · intro x y hxy ht
    have e := four_pages b.valid hxy ht
    rw [b.rows, b.rows] at e
    have := b.nonpos x y hxy
    omega

end Pattern

/-! ## The skew Paley input -/

section Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def reflect : Option F → Option F
  | none => none
  | some x => some (-x)

private def phase : Option F → ℤ
  | none => -1
  | some _ => 1

/-- On field indices the reflected Paley matrix has entries χ(x+y). -/
private noncomputable def core : Option F → Option F → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some x, some y => paley x (-y)

noncomputable def fieldPattern (hq : Fintype.card F % 4 = 3) : Pattern (Option F) := by
  classical
  have hc : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr hq
  have anti (x y : F) : paley y x = -paley x y := by
    unfold paley
    rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, hneg, neg_one_mul]
  have rowsum (x : F) : (∑ z, paley x (-z)) = 0 := by
    calc
      _ = ∑ z, paley x z := Equiv.sum_comp (Equiv.neg F) (fun z => paley x z)
      _ = 0 := ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  refine ⟨reflect, phase, core, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [reflect]
  · rintro (_ | x) <;> simp [phase, Sign]
  · rintro (_ | x) <;> rfl
  · rintro (_ | x) (_ | y) <;> simp [core, paley, add_comm]
  · rintro (_ | x) <;> simp [reflect, core, paley]
  · rintro (_ | x) (_ | y) h
    · exact (h rfl).elim
    · exact Or.inr rfl
    · exact Or.inr rfl
    · have hne : x ≠ -y := by
        intro e
        subst x
        exact h (by simp [reflect])
      exact (quadraticChar_dichotomy (sub_ne_zero.mpr hne)).symm
  · rintro (_ | x) (_ | y) h
    · exact (h rfl).elim
    · simp [dot, Fintype.sum_option, core, rowsum]
    · simp [dot, Fintype.sum_option, core, rowsum]
    · have hne : x ≠ y := fun e => h (congrArg some e)
      have hd : (∑ z, paley x (-z) * paley y (-z)) = -1 := by
        calc
          _ = ∑ z, paley x z * paley y z :=
            Equiv.sum_comp (Equiv.neg F) (fun z => paley x z * paley y z)
          _ = -1 := paley_dot hc x y hne
      simp [dot, Fintype.sum_option, core, hd]
  · rintro (_ | x) (_ | y)
    · norm_num [core, reflect]
    · norm_num [core, reflect, phase]
    · norm_num [core, reflect, phase]
    · simp only [core, reflect, phase, neg_neg, mul_one, anti x y, add_neg_cancel]

end Paley
end Skew

/-- A skew Paley conference matrix of order q+1 supplies 8(q+1) vertices. -/
theorem skew_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 3) :
    IsBookRamsey (2*p^e + 1) (2*p^e + 3) (8*p^e + 9) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have h := (Skew.fieldPattern (F := GaloisField p e) (by rw [card]; exact hq)).exact_value
    (n := 2*p^e + 3) (by rw [Fintype.card_option, card]; omega) (by omega)
  rwa [show 2*p^e + 3 - 2 = 2*p^e + 1 by omega,
       show 4*(2*p^e + 3) - 3 = 8*p^e + 9 by omega] at h

theorem value_87_89 : IsBookRamsey 87 89 353 :=
  skew_prime_power 43 1 (by decide) (by decide) (by decide)

end Book

/-!
# Ramsey numbers of K₂,ₙ in a complete graph

This is the ordinary two-colour Ramsey problem. In contrast to a book,
the edge between the two distinguished vertices may have either colour.
Both sides are injective and the two vertex sets are disjoint.
-/

namespace Book.KTwo

open Finset
variable {V : Type} {n N : ℕ}

/-- No edge-colour condition on x,y. The other side has size k. -/
def Contains (c : V → V → Bool) (t : Bool) (k : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ ∃ f : Fin k ↪ V,
    ∀ i, f i ≠ x ∧ f i ≠ y ∧ c x (f i) = t ∧ c y (f i) = t

/-- Every symmetric two-colouring of the complete graph has a monochromatic K₂,ₖ. -/
def Forces (N n : ℕ) : Prop :=
  ∀ c : Fin N → Fin N → Bool, (∀ x y, c x y = c y x) →
    Contains c false n ∨ Contains c true n

/-- The exact Ramsey number, including failure at every smaller order. -/
def IsRamsey (n N : ℕ) : Prop :=
  Forces N n ∧ ∀ m, m < N → ¬ Forces m n

theorem Contains.map {W : Type} {c : W → W → Bool} {t : Bool}
    (e : V ↪ W) (h : Contains (fun x y => c (e x) (e y)) t n) : Contains c t n := by
  obtain ⟨x, y, hxy, f, hf⟩ := h
  refine ⟨e x, e y, e.injective.ne hxy, f.trans e, fun i => ?_⟩
  obtain ⟨hx, hy, h₁, h₂⟩ := hf i
  exact ⟨e.injective.ne hx, e.injective.ne hy, h₁, h₂⟩

variable [Fintype V] [DecidableEq V]

/-- Change representation freely on the diagonal. -/
theorem contains_iff {K : V → V → ℤ} {c : V → V → Bool}
    (hc : ∀ x y, x ≠ y → K x y = val (c x y)) (t : Bool) (k : ℕ) :
    Contains c t k ↔ ∃ x y, x ≠ y ∧ k ≤ (pages K (val t) x y).card := by
  have eqv : ∀ x y, x ≠ y → (K x y = val t ↔ c x y = t) := by
    intro x y h
    rw [hc _ _ h]
    cases t <;> cases c x y <;> decide
  constructor
  · rintro ⟨x, y, h, f, hf⟩
    refine ⟨x, y, h, ?_⟩
    have sub : Set.range f ⊆ (pages K (val t) x y : Set V) := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨ha, hb, hu, hv⟩ := hf i
      exact mem_filter.mpr ⟨mem_univ _, ha, hb, (eqv _ _ ha.symm).mpr hu,
        (eqv _ _ hb.symm).mpr hv⟩
    have hle := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin k)))
      (t := pages K (val t) x y) f (fun i _ => sub ⟨i, rfl⟩) f.injective.injOn
    simpa using hle
  · rintro ⟨x, y, h, hk⟩
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin k) (s := pages K (val t) x y) (by simpa)
    refine ⟨x, y, h, f, fun i => ?_⟩
    obtain ⟨_, ha, hb, hu, hv⟩ := mem_filter.mp (hf ⟨i, rfl⟩)
    exact ⟨ha, hb, (eqv _ _ ha.symm).mp hu, (eqv _ _ hb.symm).mp hv⟩

/-- Count common neighbours, without prescribing the colour of the pair itself. -/
theorem four_common {K : V → V → ℤ} (hK : Valid K) {x y : V} (hxy : x ≠ y)
    {t : ℤ} (hs : Sign t) :
    4 * ((pages K t x y).card : ℤ) = (Fintype.card V : ℤ) + dot K x y +
        t * (row K x + row K y) - (1 + t * K x y) * (2 + t * (K x x + K y y)) := by
  have hz (z : V) :
      (if z ≠ x ∧ z ≠ y ∧ K x z = t ∧ K y z = t then (4 : ℤ) else 0) =
      1 + t * K x z + t * K y z + K x z * K y z -
      (if z = x then (1+t*K x y)*(1+t*K x x) else 0) -
      (if z = y then (1+t*K x y)*(1+t*K y y) else 0) := by
    by_cases hx : z = x
    · subst z
      rw [hK.1 y x]
      rcases hs with rfl | rfl <;> simp [hxy] <;> ring
    by_cases hy : z = y
    · subst z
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
    (hr : ∀ x y, x ≠ y → (pages K (-1) x y).card < n)
    (hb : ∀ x y, x ≠ y → (pages K 1 x y).card < n)
    (hn : N ≤ Fintype.card V) : ¬ Forces N n := by
  let c : V → V → Bool := fun x y => decide (K x y = 1)
  have h : ∀ x y, x ≠ y → K x y = val (c x y) := by
    intro x y h
    rcases hK.2 _ _ h with he | he <;> norm_num [c, val, he]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin N) (β := V) (by simpa)
  intro hf
  rcases hf (fun x y => c (e x) (e y)) (by intro x y; simp [c, hK.1 (e x) (e y)]) with r | r
  · obtain ⟨x, y, hy, hk⟩ := (contains_iff h false n).mp (Contains.map (c := c) e r)
    exact (hr x y hy).not_ge hk
  · obtain ⟨x, y, hy, hk⟩ := (contains_iff h true n).mp (Contains.map (c := c) e r)
    exact (hb x y hy).not_ge hk

end Book.KTwo

/-!
# Equality restrictions for the ordinary K₂,ₙ Ramsey problem

At order N = 4n-3, put T = S - diag(S 1), so T has row sums zero.
For distinct i,j the lack of a monochromatic K₂,ₙ gives
  (T²)ᵢⱼ ≤ -1   and   (T²)ᵢⱼ + 2 Sᵢⱼ(rᵢ+rⱼ) ≤ 3.
The nonnegative integral defect Dᵢⱼ = -1-(T²)ᵢⱼ has row sum rᵢ².
-/

namespace Book.KTwo
open Finset

variable {V : Type} [Fintype V] {S : V → V → ℤ}

structure Bounds (S : V → V → ℤ) : Prop where
  valid : Valid S
  diag : ∀ i, S i i = 0
  even : ∀ i, row S i % 2 = 0
  opposite : ∀ i j, i ≠ j → dot S i j - S i j * (row S i + row S j) ≤ -1
  same : ∀ i j, i ≠ j → dot S i j + S i j * (row S i + row S j) ≤ 3

theorem bounded_of_failure (n : ℕ) (hn : 2 ≤ n) (hf : ¬ Forces (4*n-3) n) :
    ∃ S : Fin (4*n-3) → Fin (4*n-3) → ℤ, Bounds S := by
  unfold Forces at hf
  push Not at hf
  obtain ⟨c,hc,h₀,h₁⟩ := hf
  let K := fun i j => if i=j then (0:ℤ) else val (c i j)
  have hz (i) : K i i = 0 := by simp [K]
  have rep (i j) (h : i ≠ j) : K i j = val (c i j) := by simp [K,h]
  have hv : Valid K := by
    constructor
    · intro i j
      simp only [K, hc i j, eq_comm (a := i) (b := j)]
    · intro i j h
      rw [rep i j h]
      cases c i j <;> simp [Sign,val]
  have bound (i j) (hij : i ≠ j) :
      dot K i j - K i j * (row K i + row K j) ≤ -1 ∧
      dot K i j + K i j * (row K i + row K j) ≤ 3 := by
    have hr : (pages K (-1) i j).card < n := by
      by_contra! bad
      exact h₀ ((contains_iff rep false n).mpr ⟨i,j,hij,bad⟩)
    have hb : (pages K 1 i j).card < n := by
      by_contra! bad
      exact h₁ ((contains_iff rep true n).mpr ⟨i,j,hij,bad⟩)
    have er := four_common hv hij (t := -1) (Or.inl rfl)
    have eb := four_common hv hij (t := 1) (Or.inr rfl)
    rw [Fintype.card_fin, hz, hz] at er eb
    rcases hv.2 _ _ hij with e|e <;> rw [e] at er eb ⊢ <;> omega
  refine ⟨K,hv,hz,?_,fun i j e => (bound i j e).1, fun i j e => (bound i j e).2⟩
  intro i
  have t := degree_eq hv hz i
  rw [Fintype.card_fin] at t
  omega

namespace Bounds

theorem pair (h : Bounds S) (i j : V) (hne : i ≠ j) : dot S i j ≤ 1 := by
  have := h.opposite _ _ hne
  have := h.same _ _ hne
  omega

theorem diag_sq (h : Bounds S) (x : V) : dot S x x = (Fintype.card V : ℤ) - 1 :=
  by classical exact square_diag h.valid h.diag x

variable [DecidableEq V]

def shifted (S : V → V → ℤ) (i j : V) := S i j - if i=j then row S i else 0

def slack (S : V → V → ℤ) (i j : V) :=
  (if i=j then (Fintype.card V : ℤ) + row S i * row S i else 0) - 1 -
    dot (shifted S) i j

theorem symm (h : Bounds S) (i j : V) : shifted S i j = shifted S j i := by
  by_cases e : i=j
  · rw [e]
  · simp [shifted,e,Ne.symm e,h.valid.1 i j]

theorem zero_row (S : V → V → ℤ) (i : V) : row (shifted S) i = 0 := by
  simp [row,shifted,sum_sub_distrib]

theorem shifted_dot (h : Bounds S) (i j : V) :
    dot (shifted S) i j = dot S i j - S i j * (row S i + row S j) +
      if i=j then row S i * row S i else 0 := by
  have p (x : V) :
      shifted S i x * shifted S j x =
      S i x * S j x -
      (if i=x then row S i * S j x else 0) -
      (if j=x then S i x * row S j else 0) +
      (if i=x then (if j=x then row S i * row S j else 0) else 0) := by
    unfold shifted
    split_ifs <;> ring
  unfold dot
  simp_rw [p]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,h.valid.1 j i]
  by_cases e : i=j
  · simp only [e,↓reduceIte]
    ring
  · simp only [e,Ne.symm e,↓reduceIte]
    ring

theorem slack_diag (h : Bounds S) (i : V) : slack S i i = 0 := by
  simp [slack,h.shifted_dot,h.diag_sq,h.diag]
  ring

theorem nonneg (h : Bounds S) (i j : V) : 0 ≤ slack S i j := by
  by_cases e : i=j
  · rw [e,h.slack_diag]
  simp only [slack,e,h.shifted_dot,↓reduceIte]
  have := h.opposite i j e
  omega

theorem sum_slack (h : Bounds S) (i : V) :
    ∑ j, slack S i j = row S i * row S i := by
  have m : ∑ j, dot (shifted S) i j = 0 := by
    unfold dot
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← mul_sum]
    have s : (∑ j, shifted S j x) = row (shifted S) x :=
      sum_congr rfl (fun j _ => h.symm j x)
    rw [s,zero_row,mul_zero]
  simp [slack,sum_sub_distrib,m]

end Bounds
end Book.KTwo

/-!
# A sharp enough bound on each sign class

For P the vertices whose row sum has sign e, set p = |P| and v = -e T 1_P.
For i ∈ P we show that ∑_{j∈P} (T²)ᵢⱼ ≤ N - p² + vᵢ² + vᵢ.
Summing and using that z²+z ≥ 0 for integers yields p² ≤ N.
-/

namespace Book.KTwo.Bounds
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {S : V → V → ℤ}

def group (S : V → V → ℤ) (e : ℤ) : Finset V :=
  univ.filter (fun i => 2 ≤ e * row S i)

private theorem inside (h : Bounds S) {e : ℤ} (he : Sign e) {i j : V}
    (hi : i ∈ group S e) (hj : j ∈ group S e) :
    e * row S i * (e * shifted S i j + 1) ≤
      slack S i j + (if i=j then e * row S i - row S i * row S i else 0) := by
  have p := (mem_filter.mp hi).2
  have q := (mem_filter.mp hj).2
  by_cases eq : i=j
  · subst j
    rw [h.slack_diag, shifted, h.diag, ite_eq_left rfl, ite_eq_left rfl]
    rcases he with rfl|rfl <;> exact le_of_eq (by ring)
  have a := h.same i j eq
  have b := h.nonneg i j
  simp only [slack,h.shifted_dot,eq,↓reduceIte,shifted] at b ⊢
  rcases h.valid.2 i j eq with v|v <;> rcases he with rfl|rfl <;> rw [v] at a b ⊢ <;>
    norm_num at p q a b ⊢ <;> omega

theorem row_bound (h : Bounds S) {e : ℤ} (he : Sign e) {i : V}
    (hi : i ∈ group S e) :
    e * (∑ j ∈ group S e, shifted S i j) ≤ 1 - (group S e).card := by
  have hi' : 2 ≤ e * row S i := (mem_filter.mp hi).2
  have a := sum_le_sum (fun j hj => h.inside he hi hj)
  have b : (∑ j ∈ group S e, slack S i j) ≤ row S i * row S i := by
    rw [← h.sum_slack i]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.nonneg i j)
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq,hi,↓reduceIte,sum_const,
    nsmul_eq_mul,mul_one] at a
  have c : e * row S i * (e * (∑ j ∈ group S e, shifted S i j) +
      (group S e).card) ≤ e * row S i * 1 := by
    rw [mul_one]
    omega
  have := le_of_mul_le_mul_left c (show 0 < e * row S i by omega)
  omega


private theorem mass_row (h : Bounds S) {e : ℤ} (he : Sign e) {i : V}
    (hi : i ∈ group S e) :
    let P := group S e
    let v := -(e * (∑ j ∈ P, shifted S i j))
    (∑ j ∈ P, dot (shifted S) i j) ≤ (Fintype.card V : ℤ) - (P.card:ℤ)^2 + (v*v+v) := by
  let P := group S e
  let p : ℤ := P.card
  let v := -(e * (∑ j ∈ P, shifted S i j))
  have ge : p - 1 ≤ v := by
    have t : e * (∑ j ∈ P, shifted S i j) ≤ 1 - p := h.row_bound he hi
    unfold v
    omega
  have other (j : V) : e * shifted S i j ≤
      1 - (if i=j then (1 + e * row S i) else 0) := by
    by_cases a : i=j
    · subst j
      simp [shifted,h.diag]
    rcases h.valid.2 _ _ a with b|b <;> rcases he with rfl|rfl <;>
      norm_num [shifted,a,b]
  have c := sum_le_sum (s := P) (fun j _ => other j)
  have hi' : i ∈ P := hi
  simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_ite_eq,hi',↓reduceIte] at c
  have le : e * row S i ≤ v + p - 1 := by unfold v p; omega
  have a := sum_le_sum (fun j hj => h.inside he hi hj)
  unfold slack at a
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_ite_eq,hi,↓reduceIte,
    sum_const,nsmul_eq_mul,mul_one] at a
  have hv : (e * (∑ j ∈ group S e, shifted S i j)) = -v := by simp [v,P]
  rw [hv] at a
  change e * row S i * (-v + p) ≤
    (Fintype.card V : ℤ) + row S i * row S i - p - (∑ j ∈ P, dot (shifted S) i j) +
      (e * row S i - row S i * row S i) at a
  change (∑ j ∈ P, dot (shifted S) i j) ≤ (Fintype.card V : ℤ) - p^2 + (v*v+v)
  have t := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr ge)
  linarith only [a,ge,t]

theorem group_sq (h : Bounds S) {e : ℤ} (he : Sign e) :
    ((group S e).card : ℤ)^2 ≤ (Fintype.card V : ℤ) := by
  let P := group S e
  let t (i : V) := ∑ j ∈ P, shifted S j i
  let v (i : V) := -(e * t i)
  by_cases hp : P.card = 0
  · change (P.card : ℤ)^2 ≤ _
    rw [hp,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have sum0 : ∑ i, v i = 0 := by
    simp only [v,t,sum_neg_distrib,← mul_sum]
    rw [sum_comm]
    have z := sum_eq_zero (s := P) (fun j _ => zero_row S j)
    unfold row at z
    rw [z,mul_zero,neg_zero]
  have mass : ∑ i, (v i * v i + v i) =
      ∑ j ∈ P, ∑ k ∈ P, dot (shifted S) j k := by
    rw [sum_add_distrib,sum0,add_zero]
    have vv (i : V) : v i * v i = t i * t i := by
      unfold v
      rcases he with rfl|rfl <;> ring
    simp only [vv,t,sum_mul_sum,dot]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have point (i : V) (hi : i ∈ P) : (∑ j ∈ P, dot (shifted S) i j) ≤
      (Fintype.card V:ℤ) - (P.card:ℤ)^2 + (v i * v i + v i) := by
    have ht : t i = ∑ j ∈ P, shifted S i j :=
      sum_congr rfl (fun j _ => h.symm j i)
    unfold v
    rw [ht]
    exact h.mass_row he hi
  have nonneg (i : V) (_ : i ∈ univ) (_ : i ∉ P) : 0 ≤ v i * v i + v i := by
    rcases le_or_gt 0 (v i) with a|a
    · exact add_nonneg (mul_self_nonneg _) a
    have b : v i + 1 ≤ 0 := by omega
    simpa [mul_add] using mul_nonneg_of_nonpos_of_nonpos a.le b
  have c := sum_le_sum_of_subset_of_nonneg (subset_univ P) nonneg
  rw [mass] at c
  have d := c.trans (sum_le_sum point)
  conv at d =>
    rhs
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have pos : (0:ℤ) < P.card := by omega
  change (P.card:ℤ)^2 ≤ _
  have k : (0:ℤ) ≤ (P.card:ℤ) * ((Fintype.card V:ℤ) - (P.card:ℤ)^2) := by omega
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right k pos)

theorem few (h : Bounds S) {e : ℤ} (he : Sign e) {s : ℕ}
    (size : Fintype.card V = 4*s+1) (hs : 3 ≤ s) : (group S e).card ≤ s := by
  have a := h.group_sq he
  rw [size] at a
  push_cast at a
  by_contra! bad
  have c : ((s:ℤ)+1)^2 ≤ ((group S e).card : ℤ)^2 :=
    pow_le_pow_left₀ (by omega) (by omega) 2
  have lo : (3:ℤ) ≤ s := by omega
  nlinarith

end Book.KTwo.Bounds

/-!
# Why equality entails a conference graph

A weighted edge in the defect graph forces its endpoints to agree
on every zero-sum row. There are too many such rows for this to be
possible. This gives a self-contained version of
the Exoo--Harborth--Mengersen conference graph criterion.
-/

namespace Book.KTwo
open Finset

namespace Bounds

variable {V : Type} [Fintype V] [DecidableEq V] {S : V → V → ℤ}

theorem vanish (h : Bounds S) {k : V} (hk : row S k = 0) (i : V) :
    slack S k i = 0 := by
  have b : slack S k i ≤ ∑ j, slack S k j :=
    single_le_sum (f := slack S k) (fun j _ => h.nonneg k j) (mem_univ i)
  rw [h.sum_slack, hk, zero_mul] at b
  exact le_antisymm b (h.nonneg _ _)

private theorem gram_column (h : Bounds S) (x k : V) (hk : row S k = 0) :
    (∑ j, dot (shifted S) x j * shifted S j k) =
      Fintype.card V * shifted S x k := by
  have c (z : V) : dot (shifted S) k z =
      (if k=z then (Fintype.card V : ℤ) else 0) - 1 := by
    have hv := h.vanish hk z
    simp only [slack, hk, mul_zero, add_zero] at hv
    omega
  calc
    _ = ∑ z, shifted S x z * dot (shifted S) k z := by
      simp only [dot,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro j _
      rw [h.symm j k,h.symm j z]
      ring
    _ = _ := by
      have r : ∑ z, shifted S x z = 0 := zero_row S x
      simp only [c,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,
        ↓reduceIte,r,sub_zero]
      ring

private theorem slack_column (h : Bounds S) (x k : V) (hk : row S k = 0) :
    ∑ j, slack S x j * shifted S j k = (∑ j, slack S x j) * shifted S x k := by
  have r : ∑ j, shifted S j k = 0 := by
    rw [show (∑ j, shifted S j k) = row (shifted S) k from
      sum_congr rfl (fun j _ => h.symm j k), zero_row]
  rw [h.sum_slack]
  simp only [slack,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq,mem_univ,
    ↓reduceIte,r,h.gram_column _ k hk]
  ring

theorem agree (h : Bounds S) {i j k : V} (hij : 0 < slack S i j)
    (hk : row S k = 0) : S i k = S j k := by
  have ine : i ≠ k := fun he => by
    subst k
    rw [h.vanish hk] at hij
    omega
  have v (x : V) : shifted S x k = S x k := by
    by_cases h : x=k
    · simp [shifted,h,hk]
    · simp [shifted,h]
  have bound (x : V) : -1 ≤ S x k ∧ S x k ≤ 1 := by
    by_cases e : x=k
    · simp [e,h.diag]
    rcases h.valid.2 _ _ e with he|he <;> simp [he]
  have c := h.slack_column i k hk
  simp_rw [v] at c
  rw [sum_mul] at c
  rcases h.valid.2 i k ine with ei|ei
  · have nonneg (x : V) (_ : x ∈ univ) : 0 ≤ slack S i x * S x k - slack S i x * S i k := by
      rw [← mul_sub]
      exact mul_nonneg (h.nonneg _ _) (by rw [ei]; have := bound x; omega)
    have r := single_le_sum (f := fun x => slack S i x * S x k - slack S i x * S i k)
      nonneg (mem_univ j)
    rw [sum_sub_distrib,c,sub_self,← mul_sub] at r
    have : S j k - S i k ≤ 0 := nonpos_of_mul_nonpos_right r hij
    have := bound j
    omega
  · have nonneg (x : V) (_ : x ∈ univ) : 0 ≤ slack S i x * S i k - slack S i x * S x k := by
      rw [← mul_sub]
      exact mul_nonneg (h.nonneg _ _) (by rw [ei]; have := bound x; omega)
    have r := single_le_sum (f := fun x => slack S i x * S i k - slack S i x * S x k)
      nonneg (mem_univ j)
    rw [sum_sub_distrib,c,sub_self,← mul_sub] at r
    have : S i k - S j k ≤ 0 := nonpos_of_mul_nonpos_right r hij
    have := bound j
    omega

theorem zero_slack (h : Bounds S) {s : ℕ}
    (size : Fintype.card V = 4*s+1) (hs : 3 ≤ s) (i j : V) : slack S i j = 0 := by
  by_contra ne
  have pos := lt_of_le_of_ne (h.nonneg i j) (Ne.symm ne)
  have ij : i ≠ j := fun he => ne (by subst j; exact h.slack_diag i)
  have p := h.few (e := 1) (Or.inr rfl) size hs
  have m := h.few (e := -1) (Or.inl rfl) size hs
  have pt (k : V) : 1 - (if k ∈ group S 1 then (2 : ℤ) else 0) -
        (if k ∈ group S (-1) then (2 : ℤ) else 0) ≤ S i k * S j k := by
    by_cases hk : row S k = 0
    · have eq := h.agree pos hk
      have ik : i ≠ k := fun e => ne (by subst k; exact h.vanish hk j)
      rw [← eq]
      rcases h.valid.2 i k ik with hh|hh <;> simp [group,hk,hh]
    have ev := h.even k
    have low : -1 ≤ S i k * S j k := by
      by_cases ei : i=k
      · simp [ei,h.diag]
      by_cases ej : j=k
      · simp [ej,h.diag]
      rcases h.valid.2 _ _ ei with a|a <;>
        rcases h.valid.2 _ _ ej with b|b <;> norm_num [a,b]
    simp only [group,mem_filter,mem_univ,true_and,one_mul,neg_mul]
    split_ifs <;> omega
  have a := sum_le_sum (s := univ) (fun k _ => pt k)
  have sp (g : Finset V) : (∑ k : V, if k ∈ g then (2 : ℤ) else 0) = 2 * g.card := by
    rw [← sum_filter]
    simp [mul_comm]
  simp only [sum_sub_distrib,sp,sum_const,card_univ,nsmul_eq_mul,mul_one] at a
  have b := h.same i j ij
  simp only [slack,h.shifted_dot,ij,↓reduceIte] at pos
  unfold dot at pos b
  omega

theorem conference (h : Bounds S) {s : ℕ} (size : Fintype.card V = 4*s+1)
    (hs : 3 ≤ s) : Conference S := by
  have z := h.zero_slack size hs
  have balanced (i : V) : row S i = 0 := by
    have eq := h.sum_slack i
    simp [z] at eq
    exact eq
  refine ⟨h.valid,h.diag,balanced,fun i j hij => ?_⟩
  have t := z i j
  simp only [slack,h.shifted_dot,balanced,hij,↓reduceIte,add_zero,mul_zero] at t
  omega

end Bounds

/-- In the absence of the required conference matrix the K₂,ₙ
Ramsey number is at most 4n-3. Here we use an explicit mod-9 obstruction. -/
theorem mod_three_upper (n : ℕ) (hn : 4 ≤ n)
    (hm : (4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6) : Forces (4*n-3) n := by
  by_contra hf
  obtain ⟨S,h⟩ := bounded_of_failure n (by omega) hf
  have core := h.conference (s := n-1) (by rw [Fintype.card_fin]; omega) (by omega)
  have mat := Board.border_ok core (by rw [Fintype.card_fin]; omega)
  have rem := mat.mod_three (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  rw [Fintype.card_option,Fintype.card_fin] at rem
  omega

end Book.KTwo

/-!
# A joint solution for two different Ramsey problems

The same symmetric sign matrix with row sums zero, diagonal -1 and
nonpositive off-diagonal products can avoid B_{n-2} and B_n on the one
hand, and a monochromatic K₂,ₙ on the other. The ordinary Ramsey number
is meant throughout, with a complete host graph.
-/

namespace Book.KTwo

theorem regular_lower {V : Type} [Fintype V] {K : V → V → ℤ}
    (h : Valid K) (hd : ∀ i, K i i = -1) (hr : ∀ i, row K i = 0)
    (hc : ∀ i j, i ≠ j → dot K i j ≤ 0)
    {n : ℕ} (eq : Fintype.card V + 4 = 4*n) :
    ∀ m, m < 4*n-3 → ¬ Forces m n := by
  classical
  intro m hm
  apply witness h _ _ (by omega)
  · intro i j hij
    have c := four_common h hij (t := -1) (Or.inl rfl)
    have b := hc _ _ hij
    rw [hd,hd,hr,hr] at c
    rcases h.2 i j hij with a|a <;> rw [a] at c <;> omega
  · intro i j hij
    have c := four_common h hij (t := 1) (Or.inr rfl)
    have b := hc _ _ hij
    rw [hd,hd,hr,hr] at c
    rcases h.2 i j hij with a|a <;> rw [a] at c <;> omega

theorem hadamard_lower {X : Type} [Fintype X] {H : X → X → ℤ}
    (h : Design.Hadamard H) (hx : 0 < Fintype.card X) {n : ℕ}
    (he : (Fintype.card X - 1) * Fintype.card X + 4 = 4*n) :
    ∀ m, m < 4*n-3 → ¬ Forces m n := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hx
  have f := Design.frame h p
  exact regular_lower (Design.valid f) (Design.diag f) (Design.rows f)
    (Design.nonpos f) (by
      rw [Fintype.card_prod,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ p),
          Finset.card_univ]
      exact he)

theorem prime_power_lower (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) {n : ℕ} (hn : p^e * (p^e+1) + 4 = 4*n) :
    ∀ m, m < 4*n-3 → ¬ Forces m n := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  apply hadamard_lower
    (Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq))
  · rw [Fintype.card_option]
    omega
  · rwa [Fintype.card_option,card,Nat.add_sub_cancel]

theorem prime_power_exact (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) (h3 : p^e % 3 = 1) (hl : 19 ≤ p^e) :
    IsRamsey ((p^e+1)/4 * p^e + 1) (p^e*(p^e+1)+1) := by
  let q := p^e
  let n := (q+1)/4 * q + 1
  have size : q*(q+1)+4 = 4*n := by
    have h : 4*((q+1)/4) = q+1 := by unfold q; omega
    unfold n
    rw [Nat.mul_add 4, ← mul_assoc 4, h, mul_comm (q+1)]
  have ge : 19 ≤ q := hl
  have big : 4 ≤ n := by
    have h : 19 * (19+1) ≤ q*(q+1) := Nat.mul_le_mul ge (by omega)
    omega
  have div : (q*(q+1)+1)%9 = 3 := by
    obtain ⟨w,hw⟩ : ∃ w : ℕ, q = 3*w+1 := ⟨q/3, by unfold q; omega⟩
    rw [hw,show (3*w+1)*(3*w+1+1)+1 = 9*(w*w+w)+3 by ring]
    omega
  change IsRamsey n (q*(q+1)+1)
  rw [show q*(q+1)+1 = 4*n-3 by omega]
  exact ⟨mod_three_upper n big (by omega),prime_power_lower p e hp he hq size⟩

theorem value_96 : IsRamsey 96 381 :=
  prime_power_exact 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_474 : IsRamsey 474 1893 :=
  prime_power_exact 43 1 (by decide) (by decide) (by decide) (by decide) (by decide)

end Book.KTwo

namespace Book

/-- One even n, arbitrarily large, simultaneously gives matching lower and
upper bounds for books differing by two pages and for complete bipartite graphs. -/
theorem joint_odd_powers (p j : ℕ) (hp : p.Prime) (hr : p%24 = 19) :
    let q := p^(2*j+1)
    let n := (q+1)/4 * q + 1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := p^(2*j+1)
  let n := (q+1)/4 * q + 1
  obtain ⟨gt,ev,book⟩ := design_odd_powers p j hp (by omega)
  have h : q % 12 = 7 := by
    unfold q
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show p^2 %12 = 1 by
      rw [pow_two,Nat.mul_mod,show p%12=7 by omega], one_pow, show p%12=7 by omega]
    rfl
  have ge : 19 ≤ q := by
    have a : 19 ≤ p := by omega
    unfold q
    rw [pow_succ]
    exact a.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have eq : q*(q+1)+1 = 4*n-3 := by
    have h4 : 4*((q+1)/4) = q+1 := by omega
    have sn : 4*n = q*(q+1)+4 := by
      unfold n
      rw [Nat.mul_add 4, ← mul_assoc 4, h4, mul_comm (q+1)]
    omega
  refine ⟨gt,ev,book,?_⟩
  change KTwo.IsRamsey n (4*n-3)
  rw [← eq]
  have r4 : q % 4 = 3 := by omega
  have r3 : q % 3 = 1 := by omega
  exact KTwo.prime_power_exact p (2*j+1) hp (by omega) r4 r3 ge

theorem joint_even_unbounded (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) :=
  ⟨_, joint_odd_powers 19 B (by decide) (by decide)⟩

end Book

/-!
# Four vertices per row of a symmetric weighing matrix

Suppose D is a symmetric weighing matrix of order h and weight h-1.
Each row has one zero. Symmetry pairs the positions of the zeros by
an involution, which can have fixed points. We fill a nonzero entry
with a balanced four by four block times that entry. At a zero we
duplicate both rows and columns of a two by two Hadamard matrix.
The signs on the diagonal of D determine the row and column order
in this last block. This gives the gap-two value for n = h+1.

Both types of Paley conference matrix supply the input. In the skew
case the column permutation and sign change are those of Book.Skew.
-/

namespace Book
namespace Compact
open Finset

/-- The zero in row x is in column rev x. -/
structure Frame (V : Type) [Fintype V] where
  rev : V → V
  D : V → V → ℤ
  inv : Function.Involutive rev
  symm : ∀ x y, D x y = D y x
  zero : ∀ x, D x (rev x) = 0
  full : ∀ x y, rev x ≠ y → Sign (D x y)
  orth : ∀ x y, x ≠ y → dot D x y = 0

abbrev Index := Bool × Bool

private def tile (a b : Bool) (i j : Index) : ℤ :=
  if i.1 = a ∨ j.1 = b then 1 else -1

private def base (i j : Index) : ℤ :=
  tile false false i j * (if i.2 = j.2 then 1 else -1)

private theorem tile_symm : ∀ a b i j, tile a b i j = tile b a j i := by decide +kernel
private theorem base_symm : ∀ i j, base i j = base j i := by decide +kernel
private theorem tile_sign : ∀ a b i j, Sign (tile a b i j) := by
  unfold Sign
  decide +kernel
private theorem base_sign : ∀ i j, Sign (base i j) := by
  unfold Sign
  decide +kernel

private theorem tile_rows : ∀ a b i, row (tile a b) i =
    2 + 2 * ((if a then -1 else 1) * base i i) := by decide +kernel
private theorem base_rows : ∀ i, row base i = 0 := by decide +kernel
private theorem base_diag : ∀ i, base i i = tile false false i i := by decide +kernel

private theorem tile_dot : ∀ a b i j, dot (tile a b) i j =
    if i.1 = j.1 then 4 else 0 := by decide +kernel
private theorem base_dot : ∀ i j, dot base i j =
    if i.1 = j.1 then (if i.2 = j.2 then 4 else -4) else 0 := by decide +kernel
private theorem cross : ∀ a b i j, (∑ k, tile a b i k * base j k) = 0 := by decide +kernel

namespace Frame
variable {V : Type} [Fintype V] (p : Frame V)

private def mode (x : V) : Bool := decide (p.D x x = -1)

private theorem rev_iff (x y : V) : p.rev x = y ↔ p.rev y = x := by
  constructor
  · rintro rfl
    exact p.inv x
  · rintro rfl
    exact p.inv y

variable [DecidableEq V]

def mat (u v : V × Index) : ℤ :=
  if p.rev u.1 = v.1 then tile (p.mode u.1) (p.mode v.1) u.2 v.2
  else p.D u.1 v.1 * base u.2 v.2

theorem valid : Valid p.mat := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp only [mat, p.rev_iff x y, tile_symm (p.mode x) (p.mode y) i j,
      p.symm x y, base_symm i j]
  · rintro ⟨x,i⟩ ⟨y,j⟩ _
    by_cases h : p.rev x = y
    · simpa only [mat, h, ↓reduceIte] using tile_sign (p.mode x) (p.mode y) i j
    · rcases p.full x y h with hd | hd <;> rcases base_sign i j with hb | hb <;>
        norm_num [mat, h, hd, hb, Sign]

theorem rows (u : V × Index) : row p.mat u = 2 + 2 * p.mat u u := by
  rcases u with ⟨x,i⟩
  have block (y : V) : (∑ k, p.mat (x,i) (y,k)) =
      if p.rev x = y then row (tile (p.mode x) (p.mode y)) i else 0 := by
    by_cases hy : p.rev x = y
    · simp only [mat, hy, ↓reduceIte, row]
    · simp only [mat, hy, ↓reduceIte, ← mul_sum]
      exact mul_eq_zero_of_right _ (base_rows i)
  unfold row
  rw [Fintype.sum_prod_type]
  simp only [block, sum_ite_eq, mem_univ, ↓reduceIte, tile_rows]
  by_cases hx : p.rev x = x
  · have hz : p.D x x = 0 := by simpa only [hx] using p.zero x
    simp [mat, hx, mode, hz, base_diag]
  · rcases p.full x x hx with hd | hd <;> simp [mat, hx, mode, hd]

private theorem block_dot (x y z : V) (i j : Index) :
    (∑ k, p.mat (x,i) (z,k) * p.mat (y,j) (z,k)) =
      p.D x z * p.D y z * dot base i j +
      if x = y then (if p.rev x = z then (if i.1 = j.1 then 4 else 0) else 0) else 0 := by
  by_cases hx : p.rev x = z
  · subst z
    by_cases h : x = y
    · subst y
      simp only [mat, ↓reduceIte, p.zero, zero_mul, zero_add]
      exact tile_dot _ _ _ _
    · have hy : p.rev y ≠ p.rev x := p.inv.injective.ne (Ne.symm h)
      simp only [mat, h, hy, ↓reduceIte, p.zero, zero_mul, zero_add]
      simp_rw [mul_left_comm (tile _ _ i _) (p.D y (p.rev x))]
      rw [← mul_sum, cross, mul_zero]
  by_cases hy : p.rev y = z
  · subst z
    have h : x ≠ y := fun e => hx (congrArg p.rev e)
    simp only [mat, h, hx, ↓reduceIte, p.zero, mul_zero, zero_mul, zero_add]
    simp_rw [mul_assoc, mul_comm (base i _) (tile _ _ j _)]
    rw [← mul_sum, cross, mul_zero]
  simp only [mat, hx, hy, ↓reduceIte, ite_self, add_zero, dot, mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem products (x y : V) (i j : Index) :
    dot p.mat (x,i) (y,j) = dot p.D x y * dot base i j +
      if x = y then (if i.1 = j.1 then 4 else 0) else 0 := by
  rw [dot, Fintype.sum_prod_type]
  simp only [p.block_dot, sum_add_distrib, ← sum_mul]
  by_cases h : x = y <;> simp [h, dot]

private theorem norm (x : V) : dot p.D x x = (Fintype.card V : ℤ) - 1 := by
  have sq (y : V) : p.D x y * p.D x y = 1 - (if p.rev x = y then 1 else 0) := by
    by_cases hy : p.rev x = y
    · subst y
      simp [p.zero]
    · rcases p.full x y hy with e | e <;> simp [e, hy]
  simp [dot, sq, sum_sub_distrib]

theorem nonpos (hc : 2 ≤ Fintype.card V) (u v : V × Index) (hne : u ≠ v) :
    dot p.mat u v ≤ 0 := by
  rcases u with ⟨x,i,a⟩
  rcases v with ⟨y,j,b⟩
  rw [p.products, base_dot]
  by_cases h : x = y
  · subst y
    by_cases hi : i = j
    · subst j
      have ha : a ≠ b := fun e => hne (by rw [e])
      simp only [ha, ↓reduceIte, p.norm]
      omega
    · simp [hi]
  · simp [h, p.orth x y h]

omit [DecidableEq V] in
theorem exact_value (f : Frame V) {n : ℕ} (h : n = Fintype.card V + 1)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have card : Fintype.card (V × Index) + 4 = 4*n := by
    rw [Fintype.card_prod, show Fintype.card Index = 4 by decide]
    omega
  refine ⟨gap_two_upper n hn he, fun m hm => ?_⟩
  apply witness f.valid _ _ (by omega)
  · intro x y hxy ht
    have e := four_pages f.valid hxy ht
    rw [f.rows, f.rows] at e
    have := f.nonpos (by omega) x y hxy
    omega
  · intro x y hxy ht
    have e := four_pages f.valid hxy ht
    rw [f.rows, f.rows] at e
    have := f.nonpos (by omega) x y hxy
    omega

end Frame

variable {V : Type} [Fintype V]

def of_pattern (f : Skew.Pattern V) : Frame V :=
  ⟨f.rev, f.D, f.inv, f.symm, f.zero, f.full, f.orth⟩

def of_border {X : V → V → ℤ} (h : Board.Border X) : Frame V :=
  ⟨id, X, fun _ => rfl, h.valid.1, h.diag, h.valid.2, h.orth⟩

end Compact

/-- The reflected skew Paley input gives the value at q+2 with q ≡ 3 (mod 4). -/
theorem compact_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 3) :
    IsBookRamsey (p^e) (p^e + 2) (4*p^e + 5) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  let f := Skew.fieldPattern (F := GaloisField p e) (by rw [card]; exact hq)
  have h := (Compact.of_pattern f).exact_value (n := p^e + 2)
    (by rw [Fintype.card_option, card]) (by omega) (by omega)
  rwa [show p^e + 2 - 2 = p^e by omega, show 4*(p^e + 2) - 3 = 4*p^e + 5 by omega] at h

/-- The symmetric and skew cases together cover every odd prime power. -/
theorem odd_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e)) :
    IsBookRamsey (p^e) (p^e + 2) (4*p^e + 5) := by
  by_cases hq : p^e % 4 = 3
  · exact compact_prime_power p e hp he hq
  obtain ⟨k,hk⟩ := ho
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, fF, X, hc, hX⟩ := has_conference_of_prime_power p e he (by omega)
  have hb := Board.border_ok hX (by omega)
  have h := (Compact.of_border hb).exact_value (n := p^e + 2)
    (by rw [Fintype.card_option, hc]) (by omega) (by omega)
  rwa [show p^e + 2 - 2 = p^e by omega, show 4*(p^e + 2) - 3 = 4*p^e + 5 by omega] at h

theorem compact_43_45 : IsBookRamsey 43 45 177 :=
  compact_prime_power 43 1 (by decide) (by decide) (by decide)

theorem value_139_141 : IsBookRamsey 139 141 561 :=
  compact_prime_power 139 1 (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
theorem value_331_333 : IsBookRamsey 331 333 1329 :=
  compact_prime_power 331 1 (by decide +kernel) (by decide) (by decide)

/-! ## An unbounded sequence and numerical separation from specific families -/

namespace Compact

/-- The exponent keeps the relevant residue classes fixed. -/
theorem powers (k : ℕ) :
    let n := 43^(12*k+1) + 2
    k < n ∧ n % 144 = 45 ∧ IsBookRamsey (n-2) n (4*n-3) := by
  have mod144 : (43:ℕ)^(12*k+1) % 144 = 43 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show (43:ℕ)^12 % 144 = 1 by rfl,
      one_pow]
    rfl
  have large : k < 43^(12*k+1) :=
    lt_of_le_of_lt (by omega : k ≤ 12*k+1) (Nat.lt_pow_self (by decide : 1 < 43))
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have h := compact_prime_power 43 (12*k+1) (by decide) (by omega) (by omega)
  rw [Nat.add_sub_cancel, show 4*(43^(12*k+1)+2)-3 = 4*43^(12*k+1)+5 by omega]
  exact h

theorem not_square {n : ℕ} (hr : n % 16 = 13) : ¬IsSquare (2*n-2) := by
  rintro ⟨a,ha⟩
  have v : (a*a)%16 = 8 := by omega
  rw [Nat.mul_mod] at v
  have squares : ∀ x : Fin 16, (x.val*x.val)%16 ≠ 8 := by decide +kernel
  exact squares ⟨a%16, Nat.mod_lt _ (by decide)⟩ v

/-- None of the displayed tile orders or their recursive multiples of eight
can give these parameters with a symmetric conference matrix. -/
theorem no_board {n : ℕ} (hr : n % 144 = 45 ∨ n % 144 = 141)
    {m : ℕ} (hm : m = 2 ∨ m = 4 ∨ m = 12 ∨ 8 ∣ m)
    {V : Type} [Fintype V] {D : V → V → ℤ} (h : Board.Border D) :
    m * Fintype.card V + 2 ≠ 2 * n := by
  intro e
  have pos : 0 < Fintype.card V := by
    by_contra! ht
    rw [show Fintype.card V = 0 by omega, mul_zero] at e
    omega
  have ord := h.order pos
  have mod3 := h.mod_three pos
  rcases hm with rfl|rfl|rfl|⟨k,hk⟩
  · omega
  · omega
  · omega
  · rw [hk, mul_assoc] at e
    have even : (k * Fintype.card V) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (show 2 ∣ Fintype.card V by omega) k)
    omega

/-- A conference graph order Q cannot give 2Q+1, 4Q+1 or 8Q+1 here. -/
theorem no_core {n : ℕ} (hr : n % 16 = 13)
    {V : Type} [Fintype V] {X : V → V → ℤ}
    (h : Conference X) (hv : 0 < Fintype.card V) :
    n ≠ 2 * Fintype.card V + 1 ∧ n ≠ 4 * Fintype.card V + 1 ∧
      n ≠ 8 * Fintype.card V + 1 := by
  have order := (Board.border_ok h hv).order (by rw [Fintype.card_option]; omega)
  rw [Fintype.card_option] at order
  omega

theorem no_design {n : ℕ} (hr : n % 9 = 0) (u : ℕ) :
    n ≠ u * (4*u-1) + 1 := by
  intro he
  have h : (4*(u*u)+1) % 9 = u % 9 := by
    have eq : 4*(u*u)+1 = n+u := by
      rw [he, Nat.mul_sub, Nat.mul_one]
      have hu : u ≤ u*(4*u) := by
        by_cases hz : u = 0
        · simp [hz]
        exact Nat.le_mul_of_pos_right _ (by omega)
      rw [mul_left_comm u 4 u] at hu ⊢
      omega
    rw [eq, Nat.add_mod, hr, zero_add, Nat.mod_mod]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod u u] at h
  have residues : ∀ x : Fin 9, ((4 % 9) * ((x.val*x.val)%9) % 9 + 1 % 9) % 9 ≠ x.val :=
    by decide +kernel
  exact residues ⟨u%9, Nat.mod_lt _ (by decide)⟩ h

end Compact

end Book

/-!
# Amicable Hadamard matrices for books two pages apart

An input consists of a symmetric Hadamard matrix H and a skew conference
matrix C, with HC + CH = 0. Equivalently, H and I + C are amicable.
All matrices here are integer-valued functions on finite index types.
This file proves the identities for the first two by two blocks.
-/

namespace Book.Amicable
open Finset Barrier

variable {T : Type} [Fintype T] {H C : T → T → ℤ}

/-- Inner product of a row from each of two matrices. -/
def gram (A B : T → T → ℤ) (i j : T) : ℤ := ∑ k, A i k * B j k

/-- The last identity expresses anticommutation using the symmetries. -/
structure Input (H C : T → T → ℤ) : Prop where
  had : Hadamard H
  diag : ∀ i, C i i = 0
  skew : ∀ i j, C i j = -C j i
  sign : ∀ i j, i ≠ j → Sign (C i j)
  orth : ∀ i j, i ≠ j → dot C i j = 0
  compat : ∀ i j, gram H C i j = gram C H i j

theorem prod_sign {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

theorem neg_sign {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> unfold Sign <;> decide

theorem square_sign {a : ℤ} (ha : Sign a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

theorem Input.hdot [DecidableEq T] (s : Input H C) (i j : T) :
    gram H H i j = if i = j then (Fintype.card T : ℤ) else 0 := by
  by_cases e : i = j
  · subst j
    simp [gram, square_sign (s.had.sign _ _)]
  · rw [ite_eq_right e]
    exact s.had.orth i j e

theorem Input.cdot [DecidableEq T] (s : Input H C) (i j : T) :
    gram C C i j = if i = j then (Fintype.card T : ℤ) - 1 else 0 := by
  by_cases e : i = j
  · subst j
    have prod (k : T) : C i k * C i k = 1 - if i = k then 1 else 0 := by
      by_cases h : i = k
      · simp [h, s.diag]
      · simp [h, square_sign (s.sign i k h)]
    simp [gram, prod, sum_sub_distrib]
  · rw [ite_eq_right e]
    exact s.orth i j e

/-! ## A pair of anticommuting matrices of order two -/

def F (a b : Bool) : ℤ := if a && b then -1 else 1
def G (a b : Bool) : ℤ := if a || b then 1 else -1

theorem F_sign : ∀ a b, Sign (F a b) := by unfold Sign; decide +kernel
theorem G_sign : ∀ a b, Sign (G a b) := by unfold Sign; decide +kernel
theorem F_symm : ∀ a b, F a b = F b a := by decide +kernel
theorem G_symm : ∀ a b, G a b = G b a := by decide +kernel
theorem F_dot : ∀ a b, gram F F a b = if a = b then 2 else 0 := by decide +kernel
theorem G_dot : ∀ a b, gram G G a b = if a = b then 2 else 0 := by decide +kernel
theorem FG : ∀ a b, gram F G a b + gram G F a b = 0 := by decide +kernel

/-- A simultaneous swap of rows and columns when the diagonal sign is negative. -/
def flip (d : ℤ) (a : Bool) : Bool := if d = 1 then a else !a

private theorem flip_eq (d : ℤ) (a b : Bool) : flip d a = flip d b ↔ a = b := by
  by_cases e : d = 1 <;> simp [flip, e]

private theorem flip_sum (d : ℤ) (f : Bool → ℤ) : (∑ b, f (flip d b)) = ∑ b, f b := by
  by_cases e : d = 1
  · simp [flip, e]
  · simp [flip, e, add_comm]

private theorem flip_row {d : ℤ} (hd : Sign d) :
    ∀ a, (∑ b, F (flip d a) (flip d b)) = 1 + d * F a a := by
  rcases hd with rfl | rfl <;> decide +kernel

/-- Tensor by a two by two block, followed by a within-pair permutation. -/
def expand (A : T → T → ℤ) (B : Bool → Bool → ℤ) (d : T → ℤ)
    (u v : T × Bool) : ℤ :=
  A u.1 v.1 * B (flip (d u.1) u.2) (flip (d v.1) v.2)

private theorem expand_gram (A A' : T → T → ℤ) (B B' : Bool → Bool → ℤ) (d : T → ℤ)
    (u v : T × Bool) :
    gram (expand A B d) (expand A' B' d) u v =
      gram A A' u.1 v.1 * gram B B' (flip (d u.1) u.2) (flip (d v.1) v.2) := by
  unfold gram
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [← flip_sum (d k), mul_sum]
  apply sum_congr rfl
  intro b _
  have inv : flip (d k) (flip (d k) b) = b := by
    by_cases e : d k = 1 <;> simp [flip, e]
  simp only [expand, inv]
  ring

theorem expand_dot [DecidableEq T] {A : T → T → ℤ} {B : Bool → Bool → ℤ} (d : T → ℤ)
    {w : ℤ} (hA : ∀ i j, gram A A i j = if i = j then w else 0)
    (hB : ∀ a b, gram B B a b = if a = b then 2 else 0)
    (u v : T × Bool) :
    gram (expand A B d) (expand A B d) u v = if u = v then 2*w else 0 := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  rw [expand_gram, hA, hB]
  by_cases e : i = j
  · subst j
    simp [flip_eq, mul_comm]
  · simp [e]

/-! ## The four matrices used in the second stage -/

/-- H ⊗ F with the index swaps prescribed by H's diagonal. -/
def twisted (A : T → T → ℤ) := expand A F (fun i => A i i)

def plain (A : T → T → ℤ) := expand A F (fun _ => 1)

def side (A : T → T → ℤ) := expand A G (fun _ => 1)

theorem Input.twisted_sign (s : Input H C) (u v : T × Bool) : Sign (twisted H u v) :=
  prod_sign (s.had.sign _ _) (F_sign _ _)

theorem Input.plain_sign (s : Input H C) (u v : T × Bool) : Sign (plain H u v) :=
  prod_sign (s.had.sign _ _) (F_sign _ _)

theorem Input.side_sign (s : Input H C) (u v : T × Bool) : Sign (side H u v) :=
  prod_sign (s.had.sign _ _) (G_sign _ _)

theorem Input.plain_skew (s : Input H C) (u v : T × Bool) :
    plain C u v = -plain C v u := by
  unfold plain expand
  rw [s.skew u.1 v.1, F_symm (flip 1 u.2) (flip 1 v.2), neg_mul]

theorem Input.plain_symm (s : Input H C) (u v : T × Bool) :
    plain H u v = plain H v u := by
  unfold plain expand
  rw [s.had.symm u.1 v.1, F_symm (flip 1 u.2) (flip 1 v.2)]

theorem Input.side_symm (s : Input H C) (u v : T × Bool) :
    side H u v = side H v u := by
  unfold side expand
  rw [s.had.symm u.1 v.1, G_symm (flip 1 u.2) (flip 1 v.2)]

theorem Input.twisted_symm (s : Input H C) (u v : T × Bool) :
    twisted H u v = twisted H v u := by
  unfold twisted expand
  rw [s.had.symm u.1 v.1, F_symm (flip (H u.1 u.1) u.2) (flip (H v.1 v.1) v.2)]

theorem Input.plain_compat (s : Input H C) (u v : T × Bool) :
    gram (plain H) (plain C) u v = gram (plain C) (plain H) u v := by
  rw [plain, plain, expand_gram, expand_gram, s.compat]

theorem side_anti {A B : T → T → ℤ} (he : ∀ i j, gram A B i j = gram B A i j)
    (u v : T × Bool) :
    gram (plain A) (side B) u v + gram (side B) (plain A) u v = 0 := by
  rw [plain, side, expand_gram, expand_gram, he, ← mul_add, FG, mul_zero]

theorem Input.twisted_dot [DecidableEq T] (s : Input H C) (u v : T × Bool) :
    gram (twisted H) (twisted H) u v = if u = v then 2*(Fintype.card T : ℤ) else 0 :=
  expand_dot _ s.hdot F_dot u v

theorem Input.side_dot [DecidableEq T] (s : Input H C) (u v : T × Bool) :
    gram (side H) (side H) u v = if u = v then 2*(Fintype.card T : ℤ) else 0 :=
  expand_dot _ s.hdot G_dot u v

theorem Input.head_dot [DecidableEq T] (s : Input H C) (u v : T × Bool) :
    gram (plain H) (plain H) u v = if u = v then 2*(Fintype.card T : ℤ) else 0 :=
  expand_dot _ s.hdot F_dot u v

theorem Input.skew_dot [DecidableEq T] (s : Input H C) (u v : T × Bool) :
    gram (plain C) (plain C) u v = if u = v then 2*((Fintype.card T : ℤ)-1) else 0 :=
  expand_dot _ s.cdot F_dot u v

variable [DecidableEq T]

private def delta (i j : T) : ℤ := if i = j then 1 else 0

/-- The diagonal blocks are F with the same permutation as in twisted. -/
def pin (A : T → T → ℤ) := expand delta F (fun i => A i i)

omit [Fintype T] in
theorem pin_symm (A : T → T → ℤ) (u v : T × Bool) : pin A u v = pin A v u := by
  simp only [pin, expand, delta, eq_comm (a := u.1) (b := v.1),
    F_symm (flip (A u.1 u.1) u.2) (flip (A v.1 v.1) v.2)]

theorem pin_dot (A : T → T → ℤ) (u v : T × Bool) :
    gram (pin A) (pin A) u v = if u = v then 2 else 0 := by
  have d (i j : T) : gram delta delta i j = if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      simp [gram, delta]
    · simp [gram, delta, e]
  simpa only [pin, mul_one] using expand_dot (fun i => A i i) d F_dot u v

theorem Input.pin_rows (s : Input H C) (u : T × Bool) :
    row (pin H) u = 1 + plain H u u := by
  rcases u with ⟨i,a⟩
  unfold row
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [pin, expand, delta, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [flip_row (s.had.sign i i)]
  rfl

theorem Input.pin_compat (s : Input H C) (u v : T × Bool) :
    gram (twisted H) (pin H) u v = gram (pin H) (twisted H) u v := by
  have hl (i j : T) : gram H delta i j = H i j := by simp [gram, delta, mul_ite]
  have hr (i j : T) : gram delta H i j = H j i := by simp [gram, delta, ite_mul]
  rw [twisted, pin, expand_gram, expand_gram, hl, hr, s.had.symm]

theorem Input.pin_support (s : Input H C) (u v : T × Bool) :
    (Sign (pin H u v) ∧ plain C u v = 0) ∨ (pin H u v = 0 ∧ Sign (plain C u v)) := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  by_cases e : i = j
  · subst j
    left
    simp only [pin, plain, expand, delta, s.diag, ↓reduceIte, one_mul, zero_mul]
    exact ⟨F_sign _ _, trivial⟩
  · right
    simp only [pin, plain, expand, delta, e, ↓reduceIte, zero_mul]
    exact ⟨trivial, prod_sign (s.sign _ _ e) (F_sign _ _)⟩

end Book.Amicable

/-!
# An eightfold construction from amicable Hadamard matrices

Given an amicable pair of order h, the construction produces symmetric
sign matrices of order 8h meeting the hypotheses of the conference graph
lift. The construction first makes two pairs of sparse matrices on 4h
indices. Their supports are complementary within each pair.
-/

namespace Book
namespace Amicable
open Finset Barrier Anticommuting

variable {T : Type} [Fintype T]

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

/-- The two anticommutators can be checked independently on half the indices. -/
theorem of_layers (hu : Layer U V w w) (hp : Layer P N 2 (2*w-2)) (hw : 2 ≤ w)
    (rows : ∀ i, row P i = 1 + P i i + N i i)
    (up : ∀ i j, gram U P i j + gram P U i j = 0)
    (vn : ∀ i j, gram V N i j + gram N V i j = 0) :
    Pair (combine U V) (combine P N) := by
  refine ⟨⟨hu.signed, ?_⟩, ⟨hp.signed.symm, fun i j _ => hp.signed.sign i j⟩, ?_, ?_, ?_⟩
  · intro i j h
    rw [hu.products i j h]
    simp
  · intro i
    rw [combine_row, rows]
    simp only [combine, ↓reduceIte]
    ring
  · intro i j
    change gram (combine U V) (combine P N) i j + gram (combine P N) (combine U V) i j = 0
    rw [combine_gram, combine_gram]
    calc
      _ = 2 * (gram U P i.1 j.1 + gram P U i.1 j.1) +
          (if i.2 = j.2 then 2 else -2) * (gram V N i.1 j.1 + gram N V i.1 j.1) := by ring
      _ = 0 := by rw [up, vn]; ring
  · intro i j h
    rw [hp.products i j h]
    split <;> omega

end Layers

/-! ## Second stage, in two by two block form -/

/-- The first row of blocks is A,B and the second row is C,D. -/
def blocks (A B C D : T → T → ℤ) (u v : T × Bool) : ℤ :=
  if v.2 then (if u.2 then D else B) u.1 v.1
  else (if u.2 then C else A) u.1 v.1

theorem blocks_gram (A B C D A' B' C' D' : T → T → ℤ) (x y : T) (a b : Bool) :
    gram (blocks A B C D) (blocks A' B' C' D') (x,a) (y,b) =
      gram (if a then D else B) (if b then D' else B') x y +
      gram (if a then C else A) (if b then C' else A') x y := by
  unfold gram
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, blocks, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]

theorem blocks_row (A B C D : T → T → ℤ) (x : T) (a : Bool) :
    row (blocks A B C D) (x,a) = row (if a then D else B) x + row (if a then C else A) x := by
  unfold row
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, blocks, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]

theorem gram_neg_left (A B : T → T → ℤ) (x y : T) :
    gram (-A) B x y = -gram A B x y := by simp [gram, sum_neg_distrib]

theorem gram_neg_right (A B : T → T → ℤ) (x y : T) :
    gram A (-B) x y = -gram A B x y := by simp [gram, sum_neg_distrib]

theorem gram_zero_left (A : T → T → ℤ) (x y : T) :
    gram 0 A x y = 0 := by simp [gram]

theorem gram_zero_right (A : T → T → ℤ) (x y : T) :
    gram A 0 x y = 0 := by simp [gram]

theorem sign_neg_iff (x : ℤ) : Sign (-x) ↔ Sign x := by
  exact ⟨fun h => by simpa using neg_sign h, neg_sign⟩

attribute [local simp] blocks_gram blocks_row gram_neg_left gram_neg_right
  gram_zero_left gram_zero_right sign_neg_iff

def U (A : T → T → ℤ) := blocks (twisted A) 0 0 (-(twisted A))
def V (A : T → T → ℤ) := blocks 0 (side A) (side A) 0
def P [DecidableEq T] (A : T → T → ℤ) := blocks 0 (pin A) (pin A) 0
def N (A B : T → T → ℤ) := blocks (plain A) (plain B) (-(plain B)) (plain A)

variable {H C : T → T → ℤ}

theorem Input.upper [DecidableEq T] (s : Input H C) :
    Layer (U H) (V H) (2 * (Fintype.card T : ℤ)) (2 * (Fintype.card T : ℤ)) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [U, blocks, s.twisted_symm x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [V, blocks, s.side_symm x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [U, V, blocks, Separate, s.twisted_sign, s.side_sign]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [U, s.twisted_dot]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [V, s.side_dot]

theorem Input.lower [DecidableEq T] (s : Input H C) :
    Layer (P H) (N H C) 2 (2 * (2 * (Fintype.card T : ℤ)) - 2) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [P, blocks, pin_symm H x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [N, blocks, s.plain_symm x y, s.plain_skew x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [P, N, blocks, Separate, s.plain_sign]
    all_goals exact s.pin_support _ _
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [P, pin_dot]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [N, s.plain_compat, s.head_dot, s.skew_dot]
    all_goals split <;> ring

theorem Input.lower_rows [DecidableEq T] (s : Input H C) (i : (T × Bool) × Bool) :
    row (P H) i = 1 + P H i i + N H C i i := by
  rcases i with ⟨x,a⟩
  have rz : row (0 : (T × Bool) → (T × Bool) → ℤ) x = 0 := by simp [row]
  cases a <;> simp [P, N, blocks, s.pin_rows, rz]

theorem Input.up [DecidableEq T] (s : Input H C) (i j : (T × Bool) × Bool) :
    gram (U H) (P H) i j + gram (P H) (U H) i j = 0 := by
  rcases i with ⟨x,a⟩
  rcases j with ⟨y,b⟩
  cases a <;> cases b <;> simp [U, P, s.pin_compat]

theorem Input.vn (s : Input H C) (i j : (T × Bool) × Bool) :
    gram (V H) (N H C) i j + gram (N H C) (V H) i j = 0 := by
  rcases i with ⟨x,a⟩
  rcases j with ⟨y,b⟩
  have e₁ := side_anti (A := H) (B := H) (fun _ _ => rfl) x y
  have e₂ := side_anti (A := C) (B := H) (fun i j => (s.compat i j).symm) x y
  cases a <;> cases b <;> simp [V, N] <;> omega

/-- The resulting two sign matrices have order eight times the input order. -/
theorem Input.pair [DecidableEq T] (s : Input H C) (ht : 0 < Fintype.card T) :
    Pair (combine (U H) (V H)) (combine (P H) (N H C)) :=
  of_layers s.upper s.lower (by omega) s.lower_rows s.up s.vn

end Amicable

/-- An amicable pair of order h and any conference graph of order q yield
the exact Ramsey number of the books with 2hq-1 and 2hq+1 pages. -/
theorem amicable_conference {T X : Type} [Fintype T] [Fintype X]
    {H C : T → T → ℤ} {Q : X → X → ℤ}
    (s : Amicable.Input H C) (ht : 0 < Fintype.card T)
    (hQ : Conference Q) (hx : 0 < Fintype.card X) :
    IsBookRamsey (2 * Fintype.card T * Fintype.card X - 1)
      (2 * Fintype.card T * Fintype.card X + 1) (8 * Fintype.card T * Fintype.card X + 1) := by
  classical
  let z := Fintype.card T * Fintype.card X
  have hz : 0 < z := Nat.mul_pos ht hx
  have h := Anticommuting.exact_value (n := 2*z + 1) (s.pair ht) hQ
    (by simp only [Fintype.card_prod, Fintype.card_bool, z]; ring) (by omega) (by omega)
  rw [mul_assoc 2, mul_assoc 8]
  rwa [show 2*z + 1 - 2 = 2*z - 1 by omega,
       show 4*(2*z + 1) - 3 = 8*z + 1 by omega] at h

end Book

/-!
# Inputs for the amicable construction

A signed involution exchanging a skew conference matrix with its negative
yields an amicable pair. This applies in particular to the skew Paley
matrices. A second construction doubles any input. Starting with the
singleton gives all powers of two.
-/

namespace Book
namespace Amicable
open Finset Barrier

variable {T : Type} [Fintype T] {H C : T → T → ℤ}

theorem gram_symm (A B : T → T → ℤ) (x y : T) : gram A B x y = gram B A y x := by
  unfold gram
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

section Permutations

variable [DecidableEq T]

/-- Add one signed entry in each row, at the position determined by r. -/
def addPerm (A : T → T → ℤ) (r : T → T) (s : T → ℤ) (i j : T) :=
  A i j + if r i = j then s i else 0

theorem gram_addPerm (A B : T → T → ℤ) (r : T → T) (s : T → ℤ) (i j : T) :
    gram A (addPerm B r s) i j = gram A B i j + A i (r j) * s j := by
  simp [gram, addPerm, mul_add, mul_ite, sum_add_distrib]

theorem addPerm_orth {A : T → T → ℤ} {r : T → T} {s : T → ℤ}
    (inj : Function.Injective r) (i j : T) (e : i ≠ j) (orth : gram A A i j = 0)
    (cross : A i (r j) * s j + A j (r i) * s i = 0) :
    dot (addPerm A r s) i j = 0 := by
  change gram (addPerm A r s) (addPerm A r s) i j = 0
  rw [gram_addPerm, gram_symm, gram_addPerm, gram_symm A A j i, orth]
  have h : addPerm A r s i (r j) = A i (r j) := by simp [addPerm, inj.ne e]
  rw [h]
  omega

end Permutations

/-! ## A signed reflection of a skew conference matrix -/

section Reflection

variable (r : Skew.Pattern T)

def reflectedC (i j : T) : ℤ := -(r.s i * r.D (r.rev i) j)

private theorem reflectedC_skew (i j : T) :
    reflectedC r i j = -reflectedC r j i := by
  have e := r.cross i j
  rw [r.symm i (r.rev j), r.symm j (r.rev i)] at e
  unfold reflectedC
  linear_combination -e

private theorem reflectedC_orth (i j : T) (e : i ≠ j) :
    dot (reflectedC r) i j = 0 := by
  calc
    _ = (r.s i * r.s j) * dot r.D (r.rev i) (r.rev j) := by
      unfold dot
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      unfold reflectedC
      ring
    _ = 0 := by rw [r.orth _ _ (r.inv.injective.ne e), mul_zero]

private theorem reflected_norm (i : T) : dot r.D i i = (Fintype.card T : ℤ) - 1 := by
  classical
  have prod (k : T) : r.D i k * r.D i k = 1 - if r.rev i = k then 1 else 0 := by
    by_cases e : r.rev i = k
    · subst k
      simp [r.zero]
    · simp [e, square_sign (r.full i k e)]
  simp [dot, prod, sum_sub_distrib]

variable [DecidableEq T]

def reflectedH := addPerm r.D r.rev r.s

private theorem reflected_had : Hadamard (reflectedH r) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    have eq : r.rev i = j ↔ r.rev j = i :=
      ⟨fun h => by subst j; exact r.inv i, fun h => by subst i; exact r.inv j⟩
    by_cases e : r.rev i = j
    · subst j
      simp only [reflectedH, addPerm, r.inv i, r.same, r.symm i (r.rev i), ↓reduceIte]
    · simp [reflectedH, addPerm, e, mt eq.mpr e, r.symm i j]
  · intro i j
    by_cases e : r.rev i = j
    · subst j
      simpa [reflectedH, addPerm, r.zero] using r.sign i
    · simpa [reflectedH, addPerm, e] using r.full i j e
  · intro i j e
    exact addPerm_orth r.inv.injective i j e (r.orth i j e) (r.cross i j)

private theorem reflected_mixed (i j : T) :
    gram (reflectedC r) (reflectedH r) i j =
      -(r.s i * dot r.D (r.rev i) j) - r.s i * r.s j * r.D (r.rev i) (r.rev j) := by
  have e : gram (reflectedC r) r.D i j = -(r.s i * dot r.D (r.rev i) j) := by
    unfold gram dot
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    unfold reflectedC
    ring
  rw [reflectedH, gram_addPerm, e, reflectedC]
  ring

private theorem reflected_compat (i j : T) :
    gram (reflectedH r) (reflectedC r) i j = gram (reflectedC r) (reflectedH r) i j := by
  rw [gram_symm, reflected_mixed, reflected_mixed, r.symm (r.rev j) (r.rev i)]
  by_cases h : r.rev i = j
  · subst j
    rw [r.inv i, r.same, reflected_norm, reflected_norm]
  · have hh : r.rev j ≠ i := fun e => h (by subst i; exact r.inv j)
    rw [r.orth _ _ hh, r.orth _ _ h]
    ring

/-- Write J for the signed reflection. Then H = D + J and C = -JD. -/
theorem from_reflection : Input (reflectedH r) (reflectedC r) := by
  refine ⟨reflected_had r, ?_, reflectedC_skew r, ?_, reflectedC_orth r, reflected_compat r⟩
  · intro i
    simp [reflectedC, r.symm (r.rev i) i, r.zero]
  · intro i j h
    have e : r.rev (r.rev i) ≠ j := by rwa [r.inv i]
    exact neg_sign (prod_sign (r.sign i) (r.full _ _ e))

end Reflection

/-! ## Doubling -/

section Doubling

/-- The single off-diagonal position within each pair. -/
private def mate (u : T × Bool) : T × Bool := (u.1, !u.2)
private def eps (a : Bool) : ℤ := if a then -1 else 1

private theorem eps_sign : ∀ a, Sign (eps a) := by unfold Sign; decide +kernel

omit [Fintype T] in
private theorem mate_inv : Function.Involutive (mate (T := T)) := by
  rintro ⟨x,a⟩
  simp [mate]

private theorem f_eps : ∀ a b, F a (!b) * eps b = F b (!a) * eps a := by decide +kernel

omit [Fintype T] in
private theorem plain_mate (A : T → T → ℤ) (x y : T × Bool) :
    plain A x (mate y) * eps y.2 = A x.1 y.1 * (F y.2 (!x.2) * eps x.2) := by
  change A x.1 y.1 * F x.2 (!y.2) * eps y.2 = _
  rw [mul_assoc, f_eps]

variable [DecidableEq T]

/-- The new skew conference matrix is F ⊗ C + Y ⊗ I, with Y₀₁ = 1, Y₁₀ = -1.
The type of indices lists the old index first and the new bit second. -/
def twiceC (A : T → T → ℤ) : T × Bool → T × Bool → ℤ :=
  addPerm (plain A) mate (fun u => eps u.2)

private theorem twiceC_skew (s : Input H C) (u v : T × Bool) :
    twiceC C u v = -twiceC C v u := by
  have h₁ : mate u = v ↔ mate v = u :=
    ⟨fun h => by subst v; exact mate_inv u, fun h => by subst u; exact mate_inv v⟩
  by_cases e : mate u = v
  · subst v
    have h₂ : eps (mate u).2 = -eps u.2 := by
      change eps (!u.2) = -eps u.2
      cases u.2 <;> decide
    simp only [twiceC, addPerm, mate_inv u, ↓reduceIte, h₂, s.plain_skew u (mate u)]
    ring
  · simp [twiceC, addPerm, e, mt h₁.mpr e, s.plain_skew u v]

private theorem twiceC_sign (s : Input H C) (u v : T × Bool) (e : u ≠ v) :
    Sign (twiceC C u v) := by
  by_cases hi : u.1 = v.1
  · have hb : u.2 ≠ v.2 := fun h => e (Prod.ext hi h)
    have swap : ∀ a b : Bool, a ≠ b → (!a) = b := by decide +kernel
    have hm : mate u = v := Prod.ext hi (swap _ _ hb)
    simpa [twiceC, addPerm, hm, plain, expand, hi, s.diag] using eps_sign u.2
  · have hm : mate u ≠ v := by
      intro h
      have he := congrArg Prod.fst h
      exact hi he
    rw [twiceC, addPerm, ite_eq_right hm, add_zero]
    exact prod_sign (s.sign _ _ hi) (F_sign _ _)

private theorem twiceC_orth (s : Input H C) (u v : T × Bool) (e : u ≠ v) :
    dot (twiceC C) u v = 0 := by
  apply addPerm_orth mate_inv.injective u v e
  · rw [s.skew_dot, ite_eq_right e]
  · simp only [plain_mate C u v, s.skew u.1 v.1]
    change -C v.1 u.1 * (F v.2 (!u.2) * eps u.2) + (C v.1 u.1 * F v.2 (!u.2)) * eps u.2 = 0
    ring

private theorem twiceC_compat (s : Input H C) (u v : T × Bool) :
    gram (plain H) (twiceC C) u v = gram (twiceC C) (plain H) u v := by
  rw [twiceC, gram_symm (addPerm (plain C) mate (fun u => eps u.2)) (plain H),
    gram_addPerm, gram_addPerm, s.plain_compat u v, gram_symm (plain C) (plain H) u v,
    plain_mate H u v, s.had.symm u.1 v.1]
  change _ = _ + (H v.1 u.1 * F v.2 (!u.2)) * eps u.2
  rw [mul_assoc]

/-- Every amicable pair yields an amicable pair of twice the order. -/
theorem Input.double (s : Input H C) : Input (plain H) (twiceC C) := by
  refine ⟨⟨⟨s.plain_symm, s.plain_sign⟩, ?_⟩, ?_, twiceC_skew s, twiceC_sign s,
    twiceC_orth s, twiceC_compat s⟩
  · intro i j e
    change gram (plain H) (plain H) i j = 0
    rw [s.head_dot, ite_eq_right e]
  · intro i
    have := twiceC_skew s i i
    omega

end Doubling

/-! ## Orders and specializations -/

def Available (h : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A B : I → I → ℤ), Fintype.card I = h ∧ Input A B

theorem available_one : Available 1 := by
  refine ⟨Fin 1, inferInstance, (fun _ _ => 1), (fun _ _ => 0), Fintype.card_fin _, ?_⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem Available.double {h : ℕ} (s : Available h) : Available (2*h) := by
  classical
  obtain ⟨I,fI,A,B,hc,g⟩ := s
  exact ⟨I × Bool, inferInstance, plain A, twiceC B,
    by rw [Fintype.card_prod, Fintype.card_bool, hc, mul_comm], g.double⟩

theorem Available.pow_two_mul {h : ℕ} (s : Available h) (k : ℕ) :
    Available (2^k * h) := by
  induction k with
  | zero => simpa using s
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.double

theorem available_dyadic (k : ℕ) : Available (2^k) := by
  simpa using available_one.pow_two_mul k

theorem available_paley (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    Available (p^e + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  let r := Skew.fieldPattern (F := GaloisField p e) (by rw [card]; exact hq)
  exact ⟨Option (GaloisField p e), inferInstance, _, _,
    by rw [Fintype.card_option, card], from_reflection r⟩

theorem Available.conference {h : ℕ} (s : Available h) (ht : 0 < h)
    {Q : T → T → ℤ} (hq : Conference Q) (hx : 0 < Fintype.card T) :
    IsBookRamsey (2*h*Fintype.card T - 1) (2*h*Fintype.card T + 1)
      (8*h*Fintype.card T + 1) := by
  obtain ⟨I,fI,A,B,hc,g⟩ := s
  subst h
  exact amicable_conference g ht hq hx

theorem Available.power {h : ℕ} (s : Available h) (ht : 0 < h)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1) :
    IsBookRamsey (2*h*p^e - 1) (2*h*p^e + 1) (8*h*p^e + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨I,fI,Q,hc,g⟩ := has_conference_of_prime_power p e he hq
  rw [← hc]
  exact s.conference ht g (by rw [hc]; exact pow_pos hp.pos _)

theorem Available.trivial {h : ℕ} (s : Available h) (ht : 0 < h) :
    IsBookRamsey (2*h - 1) (2*h + 1) (8*h + 1) := by
  have hc : Conference (fun _ _ : Fin 1 => (0 : ℤ)) := by
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
    · intros; rfl
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
    · intros; rfl
    · intro i; simp [row]
    · intro i j h
      exact (h (Subsingleton.elim i j)).elim
  simpa only [Fintype.card_fin, mul_one] using s.conference ht hc (by simp)

end Amicable

/-- Dyadic orders recover the eight-, sixteen- and thirty-two-layer families
and give an arbitrarily high power of two as the multiplier. -/
theorem amicable_dyadic (k : ℕ) {T : Type} [Fintype T] {Q : T → T → ℤ}
    (hq : Conference Q) (hx : 0 < Fintype.card T) :
    IsBookRamsey (2*2^k*Fintype.card T - 1) (2*2^k*Fintype.card T + 1)
      (8*2^k*Fintype.card T + 1) :=
  (Amicable.available_dyadic k).conference (by positivity) hq hx

/-- The two finite fields are independent. The first supplies the amicable
pair and the second supplies the balanced conference graph core. -/
theorem amicable_prime_powers (p e r f k : ℕ)
    (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3)
    (hr : r.Prime) (hf : f ≠ 0) (hs : r^f % 4 = 1) :
    let h := 2^k * (p^e+1)
    IsBookRamsey (2*h*r^f - 1) (2*h*r^f + 1) (8*h*r^f + 1) :=
  ((Amicable.available_paley p e hp he hq).pow_two_mul k).power
    (by positivity) r f hr hf hs

/-- The singleton conference graph gives the skew family as a special case. -/
theorem amicable_skew (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    let h := 2^k * (p^e+1)
    IsBookRamsey (2*h - 1) (2*h + 1) (8*h + 1) :=
  ((Amicable.available_paley p e hp he hq).pow_two_mul k).trivial (by positivity)

end Book

/-!
# A construction with a special block above zero

Let χ be the quadratic character of a finite field of order 3 modulo 4.
On nonzero field elements we use χ(x+y) H, filling the zero at y = -x
with C. We use independent blocks A, Q(1), Q(-1) for pairs involving
zero. This allows the row sums to track the signs χ(2x) on the diagonal.

The hypotheses below are tests on the small blocks only. They can be
reused for any field whose value of χ(2) is the specified sign.
-/

namespace Book.Reflected
open Finset

/-- Correlation of row i of M and row j of N. -/
def corr {I : Type} [Fintype I] (M N : I → I → ℤ) (i j : I) : ℤ := ∑ k, M i k * N j k

/-- Five small matrices. Q is used only at signs. -/
structure Kit (I : Type) [Fintype I] (e : ℤ) where
  A : I → I → ℤ
  H : I → I → ℤ
  C : I → I → ℤ
  Q : ℤ → I → I → ℤ
  symm : ∀ i j, A i j = A j i ∧ H i j = H j i ∧ C i j = C j i
  signs : ∀ i j, Sign (A i j) ∧ Sign (H i j) ∧ Sign (C i j)
  signQ : ∀ s, Sign s → ∀ i j, Sign (Q s i j)
  norm : ∀ i j, dot H i j = dot C i j
  orth : ∀ i j, i ≠ j → dot H i j = 0
  commute : ∀ i j, corr H C i j = corr C H i j
  rowA : ∀ i, row A i = 2 + 2 * A i i
  rowQ : ∀ i, row (Q 1) i + row (Q (-1)) i = 0
  rowHC : ∀ s, Sign s → ∀ i,
    (∑ k, Q s k i) - s * row H i + row C i = 2 + 2 * (e * s * H i i)
  dotA : ∀ i j, i ≠ j → dot A i j ≤ 0
  dotQ : ∀ i j, i ≠ j → dot (Q 1) i j + dot (Q (-1)) i j = 0
  mixed : ∀ s, Sign s → ∀ i j,
    (∑ k, A i k * Q s k j) - s * corr (Q s) H i j + corr (Q (-s)) C i j ≤ 0
  cols : ∀ s t, Sign s → Sign t → ∀ i j,
    (∑ k, Q s k i * Q t k j) ≤ (1 + s*t) * dot H i j

/-- A symmetric character kernel and the involution at its zeros. -/
structure Kernel (F : Type) [Zero F] [Fintype F] (e : ℤ) where
  D : F → F → ℤ
  rev : F → F
  symm : ∀ x y, D x y = D y x
  inv : Function.Involutive rev
  fixed : rev 0 = 0
  diag : ∀ x, D x x = e * D 0 x
  sign : Sign e
  zero : ∀ x, D x (rev x) = 0
  full : ∀ x y, rev x ≠ y → Sign (D x y)
  rows : ∀ x, row D x = 0
  orth : ∀ x y, x ≠ y → dot D x y = -1
  cross : ∀ x y, D x (rev y) + D y (rev x) = 0

namespace Kernel
variable {F I : Type} [Zero F] [Fintype F] [Fintype I] {e : ℤ}
  (p : Kernel F e) (b : Kit I e)

private theorem sign0 {x : F} (hx : x ≠ 0) : Sign (p.D 0 x) :=
  p.full _ _ (by rw [p.fixed]; exact Ne.symm hx)

private theorem rev_ne {x : F} (hx : x ≠ 0) : p.rev x ≠ 0 := by
  rw [← p.fixed]
  exact p.inv.injective.ne hx

private theorem rev_iff (x y : F) : p.rev x = y ↔ p.rev y = x := by
  constructor
  · rintro rfl
    exact p.inv x
  · rintro rfl
    exact p.inv y

private theorem rev_self {x : F} (hx : x ≠ 0) : p.rev x ≠ x := by
  intro he
  have hd := p.zero x
  rw [he, p.diag] at hd
  rcases p.sign with u | u <;> rcases p.sign0 hx with v | v <;> simp [u,v] at hd

private theorem anti0 (x : F) : p.D 0 (p.rev x) = -p.D 0 x := by
  have h := p.cross 0 x
  rw [p.fixed, p.symm x 0] at h
  omega

variable [DecidableEq F]

private def R (x y : F) : ℤ := if p.rev x = y then 1 else 0

private def grid (x y : F) (i j : I) : ℤ := p.D x y * b.H i j + p.R x y * b.C i j

/-- Replace the block row and column at zero by A and the two Q matrices. -/
def mat (u v : F × I) : ℤ :=
  if u.1 = 0 then
    if v.1 = 0 then b.A u.2 v.2 else b.Q (p.D 0 v.1) u.2 v.2
  else if v.1 = 0 then b.Q (p.D 0 u.1) v.2 u.2 else p.grid b u.1 v.1 u.2 v.2

theorem valid : Valid (p.mat b) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩
    obtain ⟨ha,hh,hc⟩ := b.symm i j
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp only [mat, hx, hy, ↓reduceIte, grid, R, ha, hh, hc, p.symm x y, p.rev_iff x y]
  · rintro ⟨x,i⟩ ⟨y,j⟩ _
    obtain ⟨ha,hh,hc⟩ := b.signs i j
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simpa only [mat,hx,hy,↓reduceIte] using ha
      · simpa only [mat,hx,hy,↓reduceIte] using b.signQ _ (p.sign0 hy) i j
    by_cases hy : y = 0
    · simpa only [mat,hx,hy,↓reduceIte] using b.signQ _ (p.sign0 hx) j i
    simp only [mat,hx,hy,↓reduceIte,grid,R]
    by_cases h : p.rev x = y
    · subst y
      simpa only [p.zero,↓reduceIte,zero_mul,zero_add,one_mul] using hc
    · rcases p.full _ _ h with hd | hd <;> rcases hh with hh | hh <;>
        norm_num [h,hd,hh,Sign]

/-! Split off the zero term in each field sum. -/

private theorem split_sum (f : F → ℤ) :
    ∑ x, f x = f 0 + ∑ x ∈ univ.erase 0, f x := by
  exact (add_sum_erase _ f (mem_univ (0 : F))).symm

private theorem sumD {x : F} :
    ∑ z ∈ univ.erase 0, p.D x z = -p.D 0 x := by
  have h := p.rows x
  rw [row, split_sum, p.symm x 0] at h
  omega

private theorem sum0 : ∑ z ∈ univ.erase 0, p.D 0 z = 0 := by
  have hz := p.zero 0
  rw [p.fixed] at hz
  rw [p.sumD, hz, neg_zero]

private theorem dot0 {x : F} (hx : x ≠ 0) :
    ∑ z ∈ univ.erase 0, p.D 0 z * p.D x z = -1 := by
  have h := p.orth 0 x (Ne.symm hx)
  have hz := p.zero 0
  rw [p.fixed] at hz
  rw [dot, split_sum, hz, zero_mul, zero_add] at h
  exact h

private theorem weighted (f : ℤ → ℤ) (g : F → ℤ) :
    2 * (∑ z ∈ univ.erase 0, f (p.D 0 z) * g z) =
      (f 1 + f (-1)) * (∑ z ∈ univ.erase 0, g z) +
      (f 1 - f (-1)) * (∑ z ∈ univ.erase 0, p.D 0 z * g z) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  rcases p.sign0 (mem_erase.mp hz).1 with e' | e' <;> rw [e'] <;> ring

private theorem balance (f : ℤ → ℤ) (hf : f 1 + f (-1) = 0) :
    ∑ z ∈ univ.erase 0, f (p.D 0 z) = 0 := by
  have h := p.weighted f (fun _ => 1)
  simp only [mul_one, hf, zero_mul, p.sum0, mul_zero, zero_add] at h
  omega

private theorem weightedD {x : F} (hx : x ≠ 0) (f : ℤ → ℤ) :
    (∑ z ∈ univ.erase 0, f (p.D 0 z) * p.D x z) = -p.D 0 x * f (p.D 0 x) := by
  have h := p.weighted f (p.D x)
  rw [p.sumD, p.dot0 hx] at h
  rcases p.sign0 hx with ed | ed <;> rw [ed] at h ⊢ <;> linarith

private theorem weightedR {x : F} (hx : x ≠ 0) (f : ℤ → ℤ) :
    (∑ z ∈ univ.erase 0, f (p.D 0 z) * p.R x z) = f (-p.D 0 x) := by
  simp [R, mul_ite, p.rev_ne hx, p.anti0]

theorem mat_rows (u : F × I) : row (p.mat b) u = 2 + 2 * p.mat b u u := by
  rcases u with ⟨x,i⟩
  rw [row, Fintype.sum_prod_type, split_sum]
  by_cases hx : x = 0
  · subst x
    have h : (∑ z ∈ univ.erase 0, ∑ k, p.mat b (0,i) (z,k)) = 0 := by
      refine Eq.trans ?_ (p.balance (fun s => row (b.Q s) i) (b.rowQ i))
      apply sum_congr rfl
      intro z hz
      simp only [mat,(mem_erase.mp hz).1,↓reduceIte,row]
    rw [h, add_zero]
    simpa only [mat,↓reduceIte,row] using b.rowA i
  have h : (∑ z ∈ univ.erase 0, ∑ k, p.mat b (x,i) (z,k)) =
      -p.D 0 x * row b.H i + row b.C i := by
    have he (z : F) (hz : z ∈ univ.erase 0) :
        (∑ k, p.mat b (x,i) (z,k)) = p.D x z * row b.H i + p.R x z * row b.C i := by
      simp only [mat,hx,(mem_erase.mp hz).1,↓reduceIte,grid,row,sum_add_distrib,← mul_sum]
    rw [sum_congr rfl he, sum_add_distrib, ← sum_mul, ← sum_mul, p.sumD]
    simp [R,p.rev_ne hx]
  rw [h]
  simp only [mat,hx,↓reduceIte,grid,R,p.rev_self hx,p.diag,zero_mul,add_zero]
  linarith [b.rowHC _ (p.sign0 hx) i]

/-! The three kinds of correlations. -/

private theorem corner (i j : I) (hne : i ≠ j) :
    dot (p.mat b) (0,i) (0,j) ≤ 0 := by
  have h : (∑ z ∈ univ.erase 0, ∑ k, p.mat b (0,i) (z,k) * p.mat b (0,j) (z,k)) = 0 := by
    refine Eq.trans ?_ (p.balance (fun s => dot (b.Q s) i j) (b.dotQ i j hne))
    apply sum_congr rfl
    intro z hz
    simp only [mat,(mem_erase.mp hz).1,↓reduceIte,dot]
  rw [dot, Fintype.sum_prod_type, split_sum, h, add_zero]
  simpa only [mat,↓reduceIte,dot] using b.dotA i j hne

private theorem mixed {y : F} (hy : y ≠ 0) (i j : I) :
    dot (p.mat b) (0,i) (y,j) ≤ 0 := by
  have he (z : F) (hz : z ∈ univ.erase 0) :
      (∑ k, p.mat b (0,i) (z,k) * p.mat b (y,j) (z,k)) =
        corr (b.Q (p.D 0 z)) b.H i j * p.D y z +
        corr (b.Q (p.D 0 z)) b.C i j * p.R y z := by
    simp only [mat,hy,(mem_erase.mp hz).1,↓reduceIte,grid,corr,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have hd := p.weightedD hy (fun s => corr (b.Q s) b.H i j)
  have hr := p.weightedR hy (fun s => corr (b.Q s) b.C i j)
  rw [dot, Fintype.sum_prod_type, split_sum, sum_congr rfl he, sum_add_distrib, hd, hr]
  simp only [mat,hy,↓reduceIte]
  linarith [b.mixed _ (p.sign0 hy) i j]

private theorem block_dot (x y z : F) (i j : I) :
    (∑ k, p.grid b x z i k * p.grid b y z j k) =
      (p.D x z * p.D y z + p.R x z * p.R y z) * dot b.H i j +
      p.D x z * p.R y z * corr b.H b.C i j + p.R x z * p.D y z * corr b.H b.C i j := by
  rw [add_mul]
  rw [show p.R x z * p.R y z * dot b.H i j = p.R x z * p.R y z * dot b.C i j
        by rw [b.norm i j],
    show p.R x z * p.D y z * corr b.H b.C i j = p.R x z * p.D y z * corr b.C b.H i j
        by rw [b.commute i j]]
  simp only [grid,dot,corr,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

private theorem full_dot (x y : F) (i j : I) :
    (∑ z, ∑ k, p.grid b x z i k * p.grid b y z j k) =
      (dot p.D x y + dot p.R x y) * dot b.H i j := by
  have h₁ : (∑ z, p.D x z * p.R y z) = p.D x (p.rev y) := by simp [R,mul_ite]
  have h₂ : (∑ z, p.R x z * p.D y z) = p.D y (p.rev x) := by simp [R,ite_mul]
  simp only [p.block_dot b, sum_add_distrib, ← sum_mul, h₁, h₂]
  change _ + _ * corr _ _ _ _ + _ * corr _ _ _ _ = _
  rw [add_assoc, ← add_mul, p.cross, zero_mul, add_zero]
  rfl

private theorem bulk {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (i j : I)
    (hne : (x,i) ≠ (y,j)) : dot (p.mat b) (x,i) (y,j) ≤ 0 := by
  have h : (∑ z, ∑ k, p.grid b x z i k * p.grid b y z j k) = -dot b.H i j := by
    rw [p.full_dot]
    by_cases hxy : x = y
    · subst y
      have hij : i ≠ j := fun e' => hne (by rw [e'])
      rw [b.orth i j hij, mul_zero, neg_zero]
    · have hn := p.inv.injective.ne hxy
      have hR : dot p.R x y = 0 := by simp [dot,R,hn]
      rw [p.orth x y hxy, hR, add_zero, neg_one_mul]
  have h0 : (∑ k, p.grid b x 0 i k * p.grid b y 0 j k) =
      p.D 0 x * p.D 0 y * dot b.H i j := by
    rw [p.block_dot]
    simp only [R,p.rev_ne hx,p.rev_ne hy,↓reduceIte,p.symm x 0,p.symm y 0]
    ring
  have he (z : F) (hz : z ∈ univ.erase 0) :
      (∑ k, p.mat b (x,i) (z,k) * p.mat b (y,j) (z,k)) =
      (∑ k, p.grid b x z i k * p.grid b y z j k) := by
    simp only [mat,hx,hy,(mem_erase.mp hz).1,↓reduceIte]
  rw [split_sum,h0] at h
  rw [dot, Fintype.sum_prod_type, split_sum, sum_congr rfl he]
  simp only [mat,hx,hy,↓reduceIte]
  linarith [b.cols _ _ (p.sign0 hx) (p.sign0 hy) i j]

theorem nonpos (u v : F × I) (hne : u ≠ v) : dot (p.mat b) u v ≤ 0 := by
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      exact p.corner b i j (fun e' => hne (by rw [e']))
    · exact p.mixed b hy i j
  by_cases hy : y = 0
  · subst y
    have h : dot (p.mat b) (x,i) (0,j) = dot (p.mat b) (0,j) (x,i) := by
      unfold dot
      apply sum_congr rfl
      intro z _
      exact mul_comm _ _
    rw [h]
    exact p.mixed b hx j i
  exact p.bulk b hx hy i j hne

omit [DecidableEq F] in
theorem exact_value (P : Kernel F e) (B : Kit I e) {n : ℕ}
    (h : Fintype.card F * Fintype.card I + 4 = 4*n)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have card : Fintype.card (F × I) + 4 = 4*n := by rw [Fintype.card_prod,h]
  refine ⟨gap_two_upper n hn he, fun m hm => ?_⟩
  apply witness (P.valid B) _ _ (by omega)
  · intro x y hxy ht
    have hv := four_pages (P.valid B) hxy ht
    rw [P.mat_rows, P.mat_rows] at hv
    have := P.nonpos B x y hxy
    omega
  · intro x y hxy ht
    have hv := four_pages (P.valid B) hxy ht
    rw [P.mat_rows, P.mat_rows] at hv
    have := P.nonpos B x y hxy
    omega

end Kernel

section Paley
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The unbordered reflected Paley array. The sign parameter is χ(2). -/
noncomputable def paleyKernel (hq : Fintype.card F % 4 = 3) :
    Kernel F (quadraticChar F (2 : F)) := by
  have hc : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    exact not_not.mpr hq
  have h2 : (2 : F) ≠ 0 := by
    intro he
    have he' : (1 : F) = -1 := eq_neg_of_add_eq_zero_left (by rwa [one_add_one_eq_two])
    have ht : quadraticChar F 1 = -1 := by rw [he',hneg]
    simp at ht
  refine ⟨fun x y => paley x (-y), fun x => -x, ?_, ?_, neg_zero, ?_,
    (quadraticChar_dichotomy h2).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [paley,add_comm]
  · intro x
    exact neg_neg x
  · intro x
    simp only [paley,sub_neg_eq_add,zero_add,← two_mul,map_mul]
  · intro x
    simp [paley]
  · intro x y h
    have hn : x ≠ -y := by
      intro he
      subst x
      exact h (neg_neg _)
    exact (quadraticChar_dichotomy (sub_ne_zero.mpr hn)).symm
  · intro x
    calc
      _ = ∑ z, paley x z := Equiv.sum_comp (Equiv.neg F) (fun z => paley x z)
      _ = 0 := ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  · intro x y h
    calc
      _ = ∑ z, paley x z * paley y z :=
        Equiv.sum_comp (Equiv.neg F) (fun z => paley x z * paley y z)
      _ = -1 := paley_dot hc x y h
  · intro x y
    simp only [neg_neg,paley]
    rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, hneg, neg_one_mul, add_neg_cancel]

end Paley

/-- Convert a pair of templates into a prime-power family. -/
theorem of_kits {I : Type} [Fintype I] (kits : ∀ e, Sign e → Kit I e)
    (p a : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hq : p^a % 4 = 3)
    {n : ℕ} (h : p^a * Fintype.card I + 4 = 4*n)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p a)
  have card : Fintype.card (GaloisField p a) = p^a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a ha]
  let P := paleyKernel (F := GaloisField p a) (by rw [card]; exact hq)
  exact P.exact_value (kits _ P.sign) (by rw [card]; exact h) hn he

end Book.Reflected

/-!
# Eight vertices per field element

The two sets of five matrices are indexed by χ(2) = -1 and +1.
Each hexadecimal word lists the entries row by row with bit zero at
the upper left. A set bit gives +1. Lean checks only these eight by
eight blocks. No large graph or field computation is needed.
-/

namespace Book
namespace Reflected.Eight
open Finset
open Book.Eight (entry)

private abbrev I := Fin 8

private def A (e : ℤ) := entry (if e = 1 then 0x55961BE427D869AA else 0x69F3FC66A53F55CF)
private def H (e : ℤ) := entry (if e = 1 then 0x7ED4B2E78EDBBD17 else 0x63C9AF056C39A0F5)
private def C (e : ℤ) := entry (if e = 1 then 0x7ED48EDBB2E7BD17 else 0x5FF56CC6AFFA9CC9)
private def Q (e s : ℤ) := entry
  (if e = 1 then (if s = 1 then 0xBD2BD94FE573E87E else 0x422B1970254CE881)
   else (if s = 1 then 0x35A335A38D1BE472 else 0xCAA3355C1B72721B))

private theorem entry_sign (w : ℕ) (i j : I) : Sign (entry w i j) := by
  unfold entry Sign
  split <;> simp

variable {e : ℤ} (he : Sign e)

set_option maxRecDepth 8000
set_option maxHeartbeats 3200000

include he in
private theorem symm : ∀ i j, A e i j = A e j i ∧ H e i j = H e j i ∧ C e i j = C e j i := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem norm : ∀ i j, dot (H e) i j = dot (C e) i j := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem orth : ∀ i j, i ≠ j → dot (H e) i j = 0 := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem commute : ∀ i j, corr (H e) (C e) i j = corr (C e) (H e) i j := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem rowA : ∀ i, row (A e) i = 2 + 2 * A e i i := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem rowQ : ∀ i, row (Q e 1) i + row (Q e (-1)) i = 0 := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem rowHC (s : ℤ) (hs : Sign s) : ∀ i,
    (∑ k, Q e s k i) - s * row (H e) i + row (C e) i = 2 + 2 * (e * s * H e i i) := by
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> decide +kernel

include he in
private theorem dotA : ∀ i j, i ≠ j → dot (A e) i j ≤ 0 := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem dotQ : ∀ i j, i ≠ j → dot (Q e 1) i j + dot (Q e (-1)) i j = 0 := by
  rcases he with rfl | rfl <;> decide +kernel

include he in
private theorem mixed (s : ℤ) (hs : Sign s) : ∀ i j,
    (∑ k, A e i k * Q e s k j) - s * corr (Q e s) (H e) i j +
      corr (Q e (-s)) (C e) i j ≤ 0 := by
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> decide +kernel

include he in
private theorem cols (s t : ℤ) (hs : Sign s) (ht : Sign t) : ∀ i j,
    (∑ k, Q e s k i * Q e t k j) ≤ (1 + s*t) * dot (H e) i j := by
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    decide +kernel

def kits (e : ℤ) (he : Sign e) : Kit (Fin 8) e where
  A := A e
  H := H e
  C := C e
  Q := Q e
  symm := symm he
  signs i j := ⟨entry_sign _ i j, entry_sign _ i j, entry_sign _ i j⟩
  signQ _ _ := entry_sign _
  norm := norm he
  orth := orth he
  commute := commute he
  rowA := rowA he
  rowQ := rowQ he
  rowHC := rowHC he
  dotA := dotA he
  dotQ := dotQ he
  mixed := mixed he
  cols := cols he

end Reflected.Eight

/-- The reflected construction covers the fields of order 3 modulo 4. -/
theorem reflected_eight_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) :
    IsBookRamsey (2*p^e - 1) (2*p^e + 1) (8*p^e + 1) := by
  have h := Reflected.of_kits Reflected.Eight.kits p e hp he hq
    (n := 2*p^e + 1) (by rw [Fintype.card_fin]; omega) (by omega) (by omega)
  rwa [show 2*p^e + 1 - 2 = 2*p^e - 1 by omega,
       show 4*(2*p^e + 1) - 3 = 8*p^e + 1 by omega] at h

/-- Combining the two character constructions gives every odd prime power. -/
theorem double_odd_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (ho : Odd (p^e)) :
    IsBookRamsey (2*p^e - 1) (2*p^e + 1) (8*p^e + 1) := by
  obtain ⟨k,hk⟩ := ho
  by_cases h : p^e % 4 = 1
  · exact prime_power p e hp he h
  · exact reflected_eight_prime_power p e hp he (by omega)

theorem value_93_95 : IsBookRamsey 93 95 377 :=
  reflected_eight_prime_power 47 1 (by decide) (by decide) (by decide)

theorem value_117_119 : IsBookRamsey 117 119 473 :=
  reflected_eight_prime_power 59 1 (by decide) (by decide) (by decide)

theorem value_141_143 : IsBookRamsey 141 143 569 :=
  reflected_eight_prime_power 71 1 (by decide) (by decide) (by decide)

theorem value_157_159 : IsBookRamsey 157 159 633 :=
  reflected_eight_prime_power 79 1 (by decide) (by decide) (by decide)

end Book

/-!
# A signed reflection of the symmetric Paley conference matrix

For a field of order 1 modulo 4, fix a nonsquare a. The involution x ↦ a/x
of the projective line exchanges zero and infinity. A choice of signs gives
a skew signed permutation J for which D = JB is symmetric, where B is the
bordered Paley matrix. The small blocks used in the next stage only require
the identities in Mirror.
-/

namespace Book.Amicable
open Finset

variable {T : Type} [Fintype T] {B : T → T → ℤ}

/-- A signed reflection on a symmetric conference matrix. -/
structure Mirror (B : T → T → ℤ) where
  rev : T → T
  s : T → ℤ
  border : Board.Border B
  inv : Function.Involutive rev
  sign : ∀ x, Sign (s x)
  opposite : ∀ x, s (rev x) = -s x
  symm : ∀ x y, s x * B (rev x) y = s y * B (rev y) x

namespace Mirror

variable (r : Mirror B)

def D (x y : T) := r.s x * B (r.rev x) y

theorem D_symm (x y : T) : r.D x y = r.D y x := r.symm _ _

variable [DecidableEq T]

def J (x y : T) : ℤ := if r.rev x = y then r.s x else 0

theorem J_skew (x y : T) : r.J x y = -r.J y x := by
  by_cases h : r.rev x = y
  · subst y
    simp [J, r.opposite, r.inv x]
  · have hh : r.rev y ≠ x := fun e => h (by subst x; exact r.inv y)
    simp [J, h, hh]

theorem support (x y : T) : Separate (r.J x y) (r.D x y) := by
  by_cases h : r.rev x = y
  · subst y
    left
    simp [J, D, r.sign x, r.border.diag]
  · right
    refine ⟨ite_eq_right h, ?_⟩
    exact prod_sign (r.sign _) (r.border.valid.2 _ _ h)

theorem border_dot (r : Mirror B) (x y : T) :
    gram B B x y = if x = y then (Fintype.card T : ℤ) - 1 else 0 := by
  by_cases e : x = y
  · subst y
    have prod (k : T) : B x k * B x k = 1 - if x = k then 1 else 0 := by
      by_cases h : x = k
      · simp [h, r.border.diag]
      · simp [h, square_sign (r.border.valid.2 _ _ h)]
    simp [gram, prod, sum_sub_distrib]
  · rw [ite_eq_right e]
    exact r.border.orth _ _ e

theorem J_dot (x y : T) : gram r.J r.J x y = if x = y then 1 else 0 := by
  by_cases e : x = y
  · subst y
    rcases r.sign x with h | h <;> simp [gram, J, h]
  · simp [gram, J, ite_mul, e, r.inv.injective.ne e]

theorem D_dot (x y : T) :
    gram r.D r.D x y = if x = y then (Fintype.card T : ℤ)-1 else 0 := by
  have h : gram r.D r.D x y =
      (r.s x * r.s y) * gram B B (r.rev x) (r.rev y) := by
    unfold gram
    rw [mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    unfold D
    ring
  rw [h, r.border_dot]
  by_cases e : x = y
  · subst y
    simp [square_sign (r.sign x)]
  · simp [e, r.inv.injective.ne e]

theorem JD (x y : T) : gram r.J r.D x y = gram r.D r.J x y := by
  simp only [gram, J, D, ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [r.border.valid.1 (r.rev y) (r.rev x)]
  ring

end Mirror

section Paley

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem nonsquare (hq : Fintype.card K % 4 = 1) :
    ∃ a : K, quadraticChar K a = -1 := by
  have hc : ringChar K ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  by_contra! h
  have pos (x : K) : quadraticChar K x = 1 - if x = 0 then 1 else 0 := by
    by_cases e : x = 0
    · simp [e]
    · simp [e, (quadraticChar_dichotomy e).resolve_right (h x)]
  have total := quadraticChar_sum_zero hc
  simp only [pos, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, ↓reduceIte] at total
  have sz : 1 < Fintype.card K := Fintype.one_lt_card
  omega

private def invert (a : K) : Option K → Option K
  | none => some 0
  | some x => if x = 0 then none else some (a / x)

private noncomputable def phase : Option K → ℤ
  | none => 1
  | some x => if x = 0 then -1 else quadraticChar K x

omit [Fintype K] in
private theorem invert_inv {a : K} (ha : a ≠ 0) : Function.Involutive (invert a) := by
  rintro (_ | x)
  · simp [invert]
  · by_cases hx : x = 0
    · simp [invert, hx]
    · have e : a / (a / x) = x := by field_simp
      simp [invert, hx, div_ne_zero ha hx, e]

private theorem phase_sign (x : Option K) : Sign (phase x) := by
  cases x with
  | none => exact Or.inr rfl
  | some x =>
    by_cases hx : x = 0
    · simp [phase, hx, Sign]
    · simpa only [phase, hx, ↓reduceIte, Sign] using (quadraticChar_dichotomy hx).symm

private theorem opposite {a : K} (ha : quadraticChar K a = -1) (ha' : a ≠ 0)
    (x : Option K) : phase (invert a x) = -phase x := by
  cases x with
  | none => simp [invert, phase]
  | some x =>
    by_cases hx : x = 0
    · simp [invert, phase, hx]
    · have prod : quadraticChar K (a/x) * quadraticChar K x = -1 := by
        rw [← map_mul, div_mul_cancel₀ _ hx, ha]
      simp only [invert, phase, hx, div_ne_zero ha' hx, ↓reduceIte]
      rcases quadraticChar_dichotomy hx with h | h <;> rw [h] at prod ⊢ <;> omega

/-- On the affine part, the product JB has entries χ(a-xy). -/
private theorem affine {a : K} (ha : quadraticChar K a = -1) (x y : K) :
    phase (some x) * Board.border paley (invert a (some x)) (some y) =
      quadraticChar K (a - x*y) := by
  by_cases hx : x = 0
  · simp [invert, phase, Board.border, hx, ha]
  · simp only [phase, invert, hx, ↓reduceIte, Board.border, paley]
    rw [← map_mul, mul_sub, mul_comm x (a/x), div_mul_cancel₀ _ hx]

private theorem point_at_infinity (a x : K) :
    phase (some x) * Board.border paley (invert a (some x)) none = quadraticChar K x := by
  by_cases hx : x = 0 <;> simp [phase, invert, Board.border, hx]

theorem paley_mirror (hq : Fintype.card K % 4 = 1) :
    Nonempty (Mirror (Board.border (paley (F := K)))) := by
  obtain ⟨a,ha⟩ := nonsquare hq
  have ha' : a ≠ 0 := by
    intro e
    simp [e] at ha
  have hp := paley_conference hq
  have inf (x : K) :
      phase (none : Option K) * Board.border paley (invert a none) (some x) = quadraticChar K x := by
    change 1 * paley 0 x = _
    rw [one_mul, hp.valid.1 0 x]
    simp [paley]
  refine ⟨⟨invert a, phase, Board.border_ok hp Fintype.card_pos, invert_inv ha', phase_sign,
    opposite ha ha', ?_⟩⟩
  rintro (_ | x) (_ | y)
  · rfl
  · rw [inf, point_at_infinity]
  · rw [inf, point_at_infinity]
  · rw [affine ha, affine ha, mul_comm x y]

end Paley
end Book.Amicable

/-!
# Eight times the order of a symmetric Paley conference matrix

The parameter p is 1 modulo 4, so h = p+1 is 2 modulo 4. An order h
Hadamard matrix cannot exist here. The two complementary layers are
instead built from the conference matrix B and its signed reflection.
-/

namespace Book
namespace Amicable.MirrorLift
open Finset Barrier Anticommuting

variable {T : Type} [Fintype T] {B : T → T → ℤ}

/-! ## Inner products of two by two blocks -/

private theorem gram_add_left (A A' C : T → T → ℤ) (x y : T) :
    gram (A + A') C x y = gram A C x y + gram A' C x y := by
  simp [gram, add_mul, sum_add_distrib]

private theorem gram_add_right (A C C' : T → T → ℤ) (x y : T) :
    gram A (C + C') x y = gram A C x y + gram A C' x y := by
  simp [gram, mul_add, sum_add_distrib]

private theorem gram_sub_left (A A' C : T → T → ℤ) (x y : T) :
    gram (A - A') C x y = gram A C x y - gram A' C x y := by
  simp [gram, sub_mul, sum_sub_distrib]

private theorem gram_sub_right (A C C' : T → T → ℤ) (x y : T) :
    gram A (C - C') x y = gram A C x y - gram A C' x y := by
  simp [gram, mul_sub, sum_sub_distrib]

private theorem tensor_gram (A C : T → T → ℤ) (S T' : Bool → Bool → ℤ)
    (x y : T × Bool) :
    gram (expand A S (fun _ => 1)) (expand C T' (fun _ => 1)) x y =
    gram A C x.1 y.1 * gram S T' x.2 y.2 := by
  unfold gram
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [expand, flip, ↓reduceIte]
  ring

private theorem pp (A C : T → T → ℤ) (x y : T × Bool) :
    gram (plain A) (plain C) x y =
      gram A C x.1 y.1 * (if x.2 = y.2 then 2 else 0) := by
  unfold plain
  rw [tensor_gram, F_dot]

private theorem ss (A C : T → T → ℤ) (x y : T × Bool) :
    gram (side A) (side C) x y =
      gram A C x.1 y.1 * (if x.2 = y.2 then 2 else 0) := by
  unfold side
  rw [tensor_gram, G_dot]

private theorem ps (A C : T → T → ℤ) (x y : T × Bool) :
    gram (plain A) (side C) x y = gram A C x.1 y.1 * gram F G x.2 y.2 :=
  tensor_gram A C F G x y

private theorem sp (A C : T → T → ℤ) (x y : T × Bool) :
    gram (side A) (plain C) x y = -(gram A C x.1 y.1 * gram F G x.2 y.2) := by
  have h : gram G F x.2 y.2 = -gram F G x.2 y.2 := by have := FG x.2 y.2; omega
  unfold plain side
  rw [tensor_gram, h, mul_neg]

private theorem complete {a b : ℤ} (hs : Separate a b) :
    Sign (a+b) ∧ Sign (a-b) ∧ Sign (b-a) := by
  rcases hs with ⟨h,rfl⟩ | ⟨rfl,h⟩ <;> simp [h, sign_neg_iff]

omit [Fintype T] in
private theorem expand_sep {A C : T → T → ℤ} (h : ∀ i j, Separate (A i j) (C i j))
    (x y : T × Bool) : Separate (plain A x y) (side C x y) := by
  rcases h x.1 y.1 with ⟨hs,hz⟩ | ⟨hz,hs⟩
  · left
    exact ⟨prod_sign hs (F_sign _ _), by simp [side, expand, hz]⟩
  · right
    exact ⟨by simp [plain, expand, hz], prod_sign hs (G_sign _ _)⟩

omit [Fintype T] in
private theorem plain_swap {A : T → T → ℤ} (h : ∀ i j, A i j = A j i) (x y : T × Bool) :
    plain A x y = plain A y x := by
  unfold plain expand
  rw [h x.1 y.1, F_symm (flip 1 x.2) (flip 1 y.2)]

omit [Fintype T] in
private theorem side_swap {A : T → T → ℤ} (h : ∀ i j, A i j = A j i) (x y : T × Bool) :
    side A x y = side A y x := by
  unfold side expand
  rw [h x.1 y.1, G_symm (flip 1 x.2) (flip 1 y.2)]

variable [DecidableEq T]

private def unitEntry (x y : T) : ℤ := if x = y then 1 else 0

omit [Fintype T] in
private theorem unit_symm (x y : T) : unitEntry x y = unitEntry y x := by
  simp only [unitEntry, eq_comm (a := x) (b := y)]

private theorem unit_left (A : T → T → ℤ) (x y : T) :
    gram unitEntry A x y = A y x := by simp [gram, unitEntry, ite_mul]

private theorem unit_right (A : T → T → ℤ) (x y : T) :
    gram A unitEntry x y = A x y := by simp [gram, unitEntry, mul_ite]

private theorem unit_sep (r : Mirror B) (x y : T) : Separate (unitEntry x y) (B x y) := by
  by_cases e : x = y
  · subst y
    left
    exact ⟨Or.inr (ite_eq_left rfl), r.border.diag _⟩
  · exact Or.inr ⟨ite_eq_right e, r.border.valid.2 _ _ e⟩

private theorem unit_sep' (r : Mirror B) (x y : T) : Separate (B x y) (unitEntry x y) := by
  rcases unit_sep r x y with h | h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

attribute [local simp] blocks_gram blocks_row gram_neg_left gram_neg_right
  gram_zero_left gram_zero_right sign_neg_iff gram_add_left gram_add_right
  gram_sub_left gram_sub_right pp ss ps sp unit_left unit_right

/-! ## The complementary layers -/

/-- The two off-diagonal blocks are transposes of one another. -/
def U (r : Mirror B) :=
  blocks 0 (plain r.J + side r.D) (side r.D - plain r.J) 0

def V (A : T → T → ℤ) :=
  blocks (plain A + side unitEntry) 0 0 (plain A - side unitEntry)

def P (I : Type) [DecidableEq I] :=
  blocks 0 (plain (unitEntry (T := I))) (plain unitEntry) 0

def N (A : T → T → ℤ) :=
  blocks (plain unitEntry - side A) (-(side A)) (-(side A)) (plain unitEntry + side A)

private theorem upper (r : Mirror B) :
    Layer (U r) (V B) (2 * (Fintype.card T : ℤ)) (2 * (Fintype.card T : ℤ)) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩
    have js : plain r.J x y = -plain r.J y x := by
      unfold plain expand
      rw [r.J_skew x.1 y.1, F_symm (flip 1 x.2) (flip 1 y.2), neg_mul]
    cases a <;> cases b <;>
      simp [U, blocks, js, side_swap r.D_symm x y] <;> ring
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;>
      simp [V, blocks, plain_swap r.border.valid.1 x y, side_swap unit_symm x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    have su := complete (expand_sep r.support x y)
    have sv := complete (expand_sep (unit_sep' r) x y)
    cases a <;> cases b
    · exact Or.inr ⟨rfl, sv.1⟩
    · exact Or.inl ⟨su.1, rfl⟩
    · exact Or.inl ⟨su.2.2, rfl⟩
    · exact Or.inr ⟨rfl, sv.2.1⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [U, r.J_dot, r.D_dot, r.JD]
    all_goals
      by_cases hi : x.1 = y.1 <;> by_cases hb : x.2 = y.2 <;>
        simp [hi, hb, Prod.ext_iff]
      ring
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;>
      simp [V, r.border_dot, r.border.valid.1 x.1 y.1, unitEntry]
    all_goals
      by_cases hi : x.1 = y.1 <;> by_cases hb : x.2 = y.2 <;>
        simp [hi, hb, Prod.ext_iff]
      ring

private theorem lower (r : Mirror B) :
    Layer (P T) (N B) 2 (2 * (2 * (Fintype.card T : ℤ)) - 2) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [P, blocks, plain_swap unit_symm x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;>
      simp [N, blocks, plain_swap unit_symm x y, side_swap r.border.valid.1 x y]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    have s := expand_sep (unit_sep r) x y
    have ss' : Separate (plain unitEntry x y) (-(side B x y)) := by
      simpa only [Separate, neg_eq_zero, sign_neg_iff] using s
    cases a <;> cases b
    · exact Or.inr ⟨rfl, (complete s).2.1⟩
    · exact ss'
    · exact ss'
    · exact Or.inr ⟨rfl, (complete s).1⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;> simp [P, unitEntry]
    all_goals
      by_cases hi : x.1 = y.1 <;> by_cases hb : x.2 = y.2 <;>
        simp [hi, hb, Prod.ext_iff]
  · rintro ⟨x,a⟩ ⟨y,b⟩
    cases a <;> cases b <;>
      simp [N, r.border_dot, r.border.valid.1 x.1 y.1, unitEntry]
    all_goals
      by_cases hi : x.1 = y.1 <;> by_cases hb : x.2 = y.2 <;>
        simp [hi, hb, Prod.ext_iff]
      ring

private theorem rows (r : Mirror B) (u : (T × Bool) × Bool) :
    row (P T) u = 1 + P T u u + N B u u := by
  rcases u with ⟨x,a⟩
  have rz : row (0 : (T × Bool) → (T × Bool) → ℤ) x = 0 := by simp [row]
  have rb : row (plain unitEntry) x = 1 + plain unitEntry x x := by
    have hf : ∀ b, (∑ c, F b c) = 1 + F b b := by decide +kernel
    unfold row
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [plain, expand, flip, unitEntry, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ↓reduceIte, hf]
  have dz : side B x x = 0 := by simp [side, expand, r.border.diag]
  cases a <;> simp [P, N, blocks, rz, rb, dz]

private theorem up (r : Mirror B) (u v : (T × Bool) × Bool) :
    gram (U r) (P T) u v + gram (P T) (U r) u v = 0 := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  cases a <;> cases b <;>
    simp [U, P, r.J_skew x.1 y.1, r.D_symm x.1 y.1]
  all_goals split <;> ring

private theorem vn (r : Mirror B) (u v : (T × Bool) × Bool) :
    gram (V B) (N B) u v + gram (N B) (V B) u v = 0 := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  cases a <;> cases b <;> simp [V, N, r.border.valid.1 x.1 y.1] <;> ring

theorem pair (r : Mirror B) (ht : 0 < Fintype.card T) :
    Pair (combine (U r) (V B)) (combine (P T) (N B)) :=
  of_layers (upper r) (lower r) (by omega) (rows r) (up r) (vn r)

end Amicable.MirrorLift

/-- The reflection construction applies to any symmetric conference matrix
with a signed reflection as in Amicable.Mirror. -/
theorem mirror_conference {T X : Type} [Fintype T] [Fintype X]
    {B : T → T → ℤ} {Q : X → X → ℤ}
    (r : Amicable.Mirror B) (ht : 0 < Fintype.card T)
    (hQ : Conference Q) (hx : 0 < Fintype.card X) :
    IsBookRamsey (2 * Fintype.card T * Fintype.card X - 1)
      (2 * Fintype.card T * Fintype.card X + 1) (8 * Fintype.card T * Fintype.card X + 1) := by
  classical
  let z := Fintype.card T * Fintype.card X
  have hz : 0 < z := Nat.mul_pos ht hx
  have h := Anticommuting.exact_value (n := 2*z + 1)
    (Amicable.MirrorLift.pair r ht) hQ
    (by simp only [Fintype.card_prod, Fintype.card_bool, z]; ring) (by omega) (by omega)
  rw [mul_assoc 2, mul_assoc 8]
  rwa [show 2*z + 1 - 2 = 2*z - 1 by omega,
       show 4*(2*z + 1) - 3 = 8*z + 1 by omega] at h

end Book

/-!
# Two independent finite field parameters for exact book Ramsey numbers

The first field may have either odd residue modulo four. The second may
be replaced by an arbitrary conference graph of positive order. The two
constructions meet in the same parameter formula.
-/

namespace Book

/-- The first parameter is a prime power congruent to one modulo four. -/
theorem mirror_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1)
    {T : Type} [Fintype T] {Q : T → T → ℤ} (hQ : Conference Q) (ht : 0 < Fintype.card T) :
    IsBookRamsey (2 * (p^e + 1) * Fintype.card T - 1)
      (2 * (p^e + 1) * Fintype.card T + 1) (8 * (p^e + 1) * Fintype.card T + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  obtain ⟨r⟩ := Amicable.paley_mirror (K := GaloisField p e) (by rw [card]; exact hq)
  have h := mirror_conference r Fintype.card_pos hQ ht
  rwa [Fintype.card_option, card] at h

/-- Every odd prime power P and every conference graph of positive order Q
give an exact value at n = 2(P+1)Q+1. -/
theorem odd_pair_conference (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e))
    {T : Type} [Fintype T] {Q : T → T → ℤ} (hQ : Conference Q) (ht : 0 < Fintype.card T) :
    IsBookRamsey (2 * (p^e + 1) * Fintype.card T - 1)
      (2 * (p^e + 1) * Fintype.card T + 1) (8 * (p^e + 1) * Fintype.card T + 1) := by
  by_cases hq : p^e % 4 = 3
  · exact (Amicable.available_paley p e hp he hq).conference (by omega) hQ ht
  obtain ⟨k,hk⟩ := ho
  exact mirror_prime_power p e hp he (by omega) hQ ht

/-- In particular Q can be any prime power congruent to one modulo four. -/
theorem odd_pair_prime_powers (p e r f : ℕ)
    (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e))
    (hr : r.Prime) (hf : f ≠ 0) (hq : r^f % 4 = 1) :
    IsBookRamsey (2 * (p^e + 1) * r^f - 1)
      (2 * (p^e + 1) * r^f + 1) (8 * (p^e + 1) * r^f + 1) := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨T,fT,Q,hc,g⟩ := has_conference_of_prime_power r f hf hq
  rw [← hc]
  exact odd_pair_conference p e hp he ho g (by rw [hc]; exact pow_pos hr.pos _)

theorem value_475_477 : IsBookRamsey 475 477 1905 :=
  odd_pair_prime_powers 13 1 17 1 (by decide) (by decide) ⟨6,rfl⟩
    (by decide) (by decide) (by decide)

namespace OddPair
open Finset

/-- The terms are unbounded and lie in fixed residue classes. These
residues allow comparison with the hypotheses of other constructions. -/
theorem sequence (k : ℕ) :
    let n := 28 * 17^(36*k+1) + 1
    k < n ∧ n % 144 = 45 ∧ n % 95 = 2 ∧ IsBookRamsey (n-2) n (4*n-3) := by
  have residue : 17^(36*k+1) % 3420 = 17 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show (17:ℕ)^36 % 3420 = 1 by decide,
      one_pow]
    rfl
  have large : k < 17^(36*k+1) :=
    lt_of_le_of_lt (by omega : k ≤ 36*k+1) (Nat.lt_pow_self (by decide : 1 < 17))
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_⟩
  have h := odd_pair_prime_powers 13 1 17 (36*k+1) (by decide) (by decide)
    ⟨6,rfl⟩ (by decide) (by omega) (by omega)
  change IsBookRamsey (28 * 17^(36*k+1) - 1)
    (28 * 17^(36*k+1) + 1) (112 * 17^(36*k+1) + 1) at h
  rwa [show 28 * 17^(36*k+1) + 1 - 2 = 28 * 17^(36*k+1) - 1 by omega,
    show 4*(28 * 17^(36*k+1) + 1) - 3 = 112 * 17^(36*k+1) + 1 by omega]

/-- The smaller book size is divisible by two distinct primes. -/
theorem no_prime_plus_two {n : ℕ} (hr : n % 95 = 2) (p e : ℕ) (hp : p.Prime) :
    n ≠ p^e + 2 := by
  intro h
  have d5 : 5 ∣ p^e := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have d19 : 19 ∣ p^e := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have a := (show Nat.Prime 5 by decide).dvd_of_dvd_pow d5
  have b := (show Nat.Prime 19 by decide).dvd_of_dvd_pow d19
  have ha := (Nat.dvd_prime hp).mp a
  have hb := (Nat.dvd_prime hp).mp b
  omega

/-- The order of any Hadamard matrix with at least three rows is a
multiple of four. Only the inner products of three rows are needed. -/
theorem hadamard_order {I : Type} [Fintype I] {H : I → I → ℤ}
    (h : Barrier.Hadamard H) (ht : 3 ≤ Fintype.card I) : 4 ∣ Fintype.card I := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := I) (by simpa)
  have each (k : I) : (4 : ℤ) ∣
      1 + H (f 0) k * H (f 1) k + H (f 1) k * H (f 2) k + H (f 2) k * H (f 0) k := by
    rcases h.sign (f 0) k with e | e <;> rcases h.sign (f 1) k with g | g <;>
      rcases h.sign (f 2) k with l | l <;> rw [e,g,l] <;> decide
  have total := Finset.dvd_sum (s := univ) (fun k _ => each k)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  change (4 : ℤ) ∣ (Fintype.card I : ℤ) + dot H (f 0) (f 1) +
    dot H (f 1) (f 2) + dot H (f 2) (f 0) at total
  have h₀₁ : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h₁₂ : f 1 ≠ f 2 := f.injective.ne (by decide)
  have h₂₀ : f 2 ≠ f 0 := f.injective.ne (by decide)
  rw [h.orth _ _ h₀₁, h.orth _ _ h₁₂, h.orth _ _ h₂₀, add_zero, add_zero, add_zero] at total
  exact_mod_cast total

/-- This residue class lies outside the entire amicable-pair formula,
including arbitrary amicable orders and arbitrary conference graph cores. -/
theorem no_amicable {n : ℕ} (hr : n % 16 = 13)
    {I T : Type} [Fintype I] [Fintype T] {H C : I → I → ℤ} {Q : T → T → ℤ}
    (h : Amicable.Input H C) (hq : Conference Q) :
    n ≠ 2 * Fintype.card I * Fintype.card T + 1 := by
  intro he
  by_cases hi : 3 ≤ Fintype.card I
  · obtain ⟨d,hd⟩ := hadamard_order h.had hi
    have dv : 8 ∣ 2 * Fintype.card I * Fintype.card T :=
      ⟨d * Fintype.card T, by rw [hd]; ring⟩
    omega
  have ht : 0 < Fintype.card T := by
    by_contra! ht
    rw [show Fintype.card T = 0 by omega, mul_zero] at he
    omega
  obtain ⟨h₂,h₄,_⟩ := Compact.no_core hr hq ht
  rcases show Fintype.card I = 0 ∨ Fintype.card I = 1 ∨ Fintype.card I = 2 by omega with
    e | e | e
  · rw [e, mul_zero, zero_mul] at he
    omega
  · rw [e, mul_one] at he
    exact h₂ he
  · rw [e] at he
    exact h₄ he

/-- The expression u(16u-7)+1 is never zero modulo nine. -/
theorem no_four_tile {n : ℕ} (hr : n % 9 = 0) (u : ℕ) :
    n ≠ u * (16*u-7) + 1 := by
  intro he
  have h : (16*(u*u)+1)%9 = (7*u)%9 := by
    have eq : 16*(u*u)+1 = n + 7*u := by
      rw [he, Nat.mul_sub]
      have hu : u*7 ≤ u*(16*u) := by
        by_cases hz : u = 0
        · simp [hz]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [mul_left_comm u 16 u, mul_comm u 7] at hu ⊢
      omega
    rw [eq, Nat.add_mod, hr, zero_add, Nat.mod_mod]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod u u, Nat.mul_mod 7 u] at h
  have bad : ∀ x : Fin 9,
      ((16 % 9) * ((x.val*x.val)%9) % 9 + 1 % 9) % 9 ≠ (7%9 * x.val)%9 := by
    decide +kernel
  exact bad ⟨u%9, Nat.mod_lt _ (by decide)⟩ h

end OddPair
end Book

/-!
# Descent for a sum of two rational squares

Let x²+y² = d t² with positive denominator t. Round the two rational
coordinates to nearby integers c,e. If the residual vector (a,b) is
nonzero, put u=(a²+b²)/t. The second intersection of the same line
with the circle gives an integral solution with denominator u < t.
-/

namespace Book.Circle

private theorem near (x t : ℤ) (ht : 0 < t) :
    ∃ c a : ℤ, x = t*c+a ∧ -(t:ℤ) ≤ 2*a ∧ 2*a ≤ t := by
  have h := Int.emod_add_mul_ediv x t
  have l := Int.emod_nonneg x ht.ne'
  have m := Int.emod_lt_of_pos x ht
  by_cases k : 2*(x%t) ≤ t
  · exact ⟨x/t, x%t, by omega, by omega, k⟩
  · refine ⟨x/t+1,x%t-t,?_,by omega,by omega⟩
    rw [mul_add,mul_one]
    omega

private theorem shorten {d t x y : ℤ} (ht : 0 < t)
    (hn : x^2+y^2 = d*t^2) :
    (∃ c e : ℤ, c^2+e^2 = d) ∨
    ∃ u x' y' : ℤ, 0 < u ∧ u < t ∧ x'^2+y'^2 = d*u^2 := by
  obtain ⟨c,a,hx,ha,ha'⟩ := near x t ht
  obtain ⟨e,b,hy,hb,hb'⟩ := near y t ht
  let k := c^2+e^2-d
  let u := -(t*k + 2*(a*c + b*e))
  have len : a^2+b^2 = t*u := by
    unfold u k
    rw [hx,hy] at hn
    linear_combination hn
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    left
    refine ⟨c,e,mul_right_cancel₀ (pow_ne_zero 2 ht.ne') ?_⟩
    rw [hx,hy] at hn
    linear_combination hn
  right
  have pos : 0 < t*u := by
    rw [← len]
    rcases not_and_or.mp h with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hu : 0 < u := pos_of_mul_pos_right pos ht.le
  have lt : u < t := by
    have ha2 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
    have hb2 := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')
    apply lt_of_mul_lt_mul_left _ ht.le
    nlinarith only [ha2,hb2,len,sq_pos_of_pos ht]
  refine ⟨u,u*c+k*a,u*e+k*b,hu,lt,?_⟩
  have hu' : u + t*k + 2*(a*c+b*e) = 0 := by unfold u; ring
  have hk : c^2+e^2-d = k := rfl
  linear_combination u^2 * hk + k^2 * len + u*k * hu'

theorem descend (d t x y : ℤ) (ht : 0 < t) (hn : x^2+y^2 = d*t^2) :
    ∃ c e : ℤ, c^2+e^2 = d := by
  induction m : t.toNat using Nat.strong_induction_on generalizing t x y with
  | ind m ih =>
    rcases shorten ht hn with done | ⟨u,x',y',hu,hut,hu'⟩
    · exact done
    · exact ih u.toNat (by omega) u x' y' hu hu' rfl

theorem nat_result (d : ℕ) (t x y : ℤ) (ht : 0 < t)
    (hn : x^2+y^2 = (d:ℤ)*t^2) : ∃ a b : ℕ, d = a^2+b^2 := by
  obtain ⟨a,b,h⟩ := descend _ t x y ht hn
  refine ⟨a.natAbs,b.natAbs,?_⟩
  apply Int.ofNat_injective
  change (d:ℤ) = ((a.natAbs^2 + b.natAbs^2 : ℕ):ℤ)
  rw [pow_two,pow_two, Nat.cast_add,Int.natAbs_mul_self,Int.natAbs_mul_self]
  simpa only [pow_two] using h.symm

end Book.Circle

/-!
# Matching orthogonal rows by integral reflections

An integer-scaled Householder reflection preserves orthogonality. We match a
given family one row at a time, without division or square roots. Both the
ambient rows and the fixed target rows acquire the same positive scale.
-/

namespace Book.Orthogonal
open Finset
variable {V : Type} [Fintype V]

def ip (x y : V → ℤ) : ℤ := ∑ i, x i * y i

private theorem commute (x y : V → ℤ) : ip x y = ip y x :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

def times (t : ℤ) (x : V → ℤ) : V → ℤ := fun i => t * x i

theorem ip_times (t u : ℤ) (x y : V → ℤ) :
    ip (times t x) (times u y) = (t*u) * ip x y := by
  unfold ip times
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private def mirror (z x : V → ℤ) : V → ℤ :=
  fun i => ip z z * x i - 2 * ip x z * z i

private theorem zero_ip {x : V → ℤ} (h : ip x x ≤ 0) : ∀ i, x i = 0 := by
  intro i
  have a : x i * x i ≤ ip x x :=
    single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (a.trans h) (mul_self_nonneg _))

private theorem mirror_ip (z x y : V → ℤ) :
    ip (mirror z x) (mirror z y) = (ip z z)^2 * ip x y := by
  have right (w : V → ℤ) :
      ip w (mirror z y) = ip z z * ip w y - 2 * ip y z * ip w z := by
    unfold mirror
    unfold ip
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have left (w : V → ℤ) :
      ip (mirror z x) w = ip z z * ip x w - 2 * ip x z * ip z w := by
    unfold mirror
    unfold ip
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [right, left, left, commute z y]
  ring

private theorem ip_sub (x y w : V → ℤ) : ip x (y - w) = ip x y - ip x w := by
  simp [ip,mul_sub,sum_sub_distrib]

private theorem sends (x y : V → ℤ) (h : ip x x = ip y y) :
    mirror (x-y) x = times (ip (x-y) (x-y)) y := by
  have hx : ip (x-y) (x-y) = 2 * ip x (x-y) := by
    rw [ip_sub,commute (x-y) x,commute (x-y) y,ip_sub,ip_sub,commute y x,h]
    ring
  funext i
  simp only [mirror, times, hx, Pi.sub_apply]
  ring

def Orth [DecidableEq V] (A : V → V → ℤ) (d : ℤ) : Prop :=
  ∀ i j, ip (A i) (A j) = if i=j then d else 0

variable [DecidableEq V] {I : Type} [DecidableEq I]

theorem align {A : V → V → ℤ} {d t : ℤ} (h : Orth A (d*t^2)) (ht : 0 < t)
    {f : I → V} (hf : Function.Injective f)
    {T : I → V → ℤ} (hp : ∀ i j, ip (T i) (T j) = if i=j then d else 0)
    (P : Finset I) :
    ∃ (u : ℤ) (B : V → V → ℤ), 0 < u ∧ Orth B (d*u^2) ∧
      ∀ i ∈ P, B (f i) = times u (T i) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨t,A,ht,h,fun i hi => False.elim (notMem_empty i hi)⟩
  | @insert i P hi ih =>
    obtain ⟨u,B,hu,ho,hb⟩ := ih
    let x := B (f i)
    let y := times u (T i)
    let z := x - y
    have he : ip x x = ip y y := by
      simp only [x,y,ho _ _,hp,ip_times,↓reduceIte]
      ring
    by_cases hz : 0 < ip z z
    · let m := ip z z
      refine ⟨m*u,fun j => mirror z (B j),mul_pos hz hu,?_,?_⟩
      · intro j k
        rw [mirror_ip,ho]
        unfold m
        split <;> ring
      intro j hj
      rcases mem_insert.mp hj with hij|hj
      · subst j
        change mirror (x-y) x = _
        rw [sends x y he]
        funext a
        simp only [m,z,y,times]
        ring
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      have hz' : ip (B (f j)) z = 0 := by
        rw [show z = B (f i) - times u (T i) from rfl,ip_sub,ho _ _,ite_eq_right (hf.ne ne),
          hb j hj,ip_times,hp,ite_eq_right ne]
        ring
      funext a
      simp only [mirror,hz',mul_zero,zero_mul,sub_zero]
      rw [hb j hj]
      simp only [times,m]
      ring
    · have hz' := zero_ip (le_of_not_gt hz)
      refine ⟨u,B,hu,ho,?_⟩
      intro j hj
      rcases mem_insert.mp hj with hij|hj
      · subst j
        funext a
        exact sub_eq_zero.mp (hz' a)
      · exact hb j hj

end Book.Orthogonal

/-!
# Orthogonal integral matrices of order 2 modulo 4

For a square integer matrix A of order 4k+2 with AAᵀ = dI, the
nonnegative integer d is a sum of two squares. Four coordinates can
be removed at a time by matching a quaternion block. The last two
coordinates give the result after descent. No matrix symmetry is needed.
-/

namespace Book.Orthogonal
open Finset

abbrev Four := Bool × Bool

private def four (a b c d : ℤ) : Four → ℤ
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

private def quat (a b c d : ℤ) : Four → Four → ℤ
  | (false,false) => four a b c d
  | (false,true) => four (-b) a (-d) c
  | (true,false) => four (-c) d a (-b)
  | (true,true) => four (-d) (-c) b a

private theorem quat_orth (a b c d : ℤ) : Orth (quat a b c d) (a^2+b^2+c^2+d^2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [ip,Fintype.sum_prod_type,quat,four] <;> ring

private theorem quat_trivial {a b c d : ℤ} (hn : 0 < a^2+b^2+c^2+d^2)
    (x : Four → ℤ) (h : ∀ i, ip (quat a b c d i) x = 0) (j : Four) : x j = 0 := by
  have e₁ := h (false,false)
  have e₂ := h (false,true)
  have e₃ := h (true,false)
  have e₄ := h (true,true)
  simp only [ip,Fintype.sum_prod_type,Fintype.sum_bool,quat,four] at e₁ e₂ e₃ e₄
  apply (mul_eq_zero.mp (show (a^2+b^2+c^2+d^2) * x j = 0 from ?_)).resolve_left hn.ne'
  rcases j with ⟨_ | _,_ | _⟩
  · linear_combination a*e₁ - b*e₂ - c*e₃ - d*e₄
  · linear_combination b*e₁ + a*e₂ + d*e₃ - c*e₄
  · linear_combination c*e₁ - d*e₂ + a*e₃ + b*e₄
  · linear_combination d*e₁ + c*e₂ - b*e₃ + a*e₄

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem reindex {A : V → V → ℤ} {d : ℤ} (h : Orth A d) (e : W ≃ V) :
    Orth (fun i j => A (e i) (e j)) d := by
  intro i j
  exact (e.sum_comp (fun k => A (e i) k * A (e j) k)).trans
    ((h (e i) (e j)).trans (by simp))

private def pad (x : Four → ℤ) : Four ⊕ W → ℤ := Sum.elim x (fun _ => 0)

omit [DecidableEq W] in
private theorem pad_ip (x : Four → ℤ) (y : Four ⊕ W → ℤ) (t : ℤ) :
    ip (times t (pad x)) y = t * ip x (fun i => y (.inl i)) := by
  simp [ip,Fintype.sum_sum_type,times,pad,mul_sum,mul_assoc]

theorem remove_four {D : ℕ} (hD : 0 < D) {t : ℤ} (ht : 0 < t)
    {A : (Four ⊕ W) → (Four ⊕ W) → ℤ} (h : Orth A ((D:ℤ)*t^2)) :
    ∃ (u : ℤ) (C : W → W → ℤ), 0 < u ∧ Orth C ((D:ℤ)*u^2) := by
  obtain ⟨a,b,c,d,h₄⟩ := Nat.sum_four_squares D
  have eq : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = D := by exact_mod_cast h₄
  let Q := quat a b c d
  let T (i : Four) : Four ⊕ W → ℤ := pad (Q i)
  have hq : Orth Q D := by rw [← eq]; exact quat_orth _ _ _ _
  have hp (i j : Four) : ip (T i) (T j) = if i=j then (D:ℤ) else 0 := by
    simpa [ip,Fintype.sum_sum_type,T,pad] using hq i j
  obtain ⟨u,B,hu,ho,hb⟩ := align h ht (f := Sum.inl) Sum.inl_injective hp univ
  have zero (w : W) (i : Four) : B (.inr w) (.inl i) = 0 := by
    apply quat_trivial (a := (a:ℤ)) (b := b) (c := c) (d := d) (by omega)
      (fun j => B (.inr w) (.inl j)) _ i
    intro j
    have r := ho (.inl j) (.inr w)
    rw [hb j (mem_univ _),ite_eq_right (by simp)] at r
    unfold T at r
    rw [pad_ip] at r
    exact (mul_eq_zero.mp r).resolve_left hu.ne'
  refine ⟨u,fun i j => B (.inr i) (.inr j),hu,?_⟩
  intro i j
  have aij := ho (.inr i) (.inr j)
  simpa [ip,Fintype.sum_sum_type,zero] using aij

private theorem go (d : ℕ) (hd : 0 < d) (m : ℕ) {t : ℤ} (ht : 0 < t)
    {A : V → V → ℤ} (h : Orth A ((d:ℤ)*t^2)) (hm : Fintype.card V = 4*m+2) :
    ∃ a b : ℕ, d = a^2+b^2 := by
  induction m generalizing V t with
  | zero =>
    let e : Bool ≃ V := Fintype.equivOfCardEq (by simp [hm])
    have k := reindex h e false false
    simp only [ip,Fintype.sum_bool,↓reduceIte] at k
    exact Circle.nat_result d t (A (e false) (e true)) (A (e false) (e false)) ht
      (by simpa only [pow_two] using k)
  | succ m ih =>
    let e : Four ⊕ Fin (4*m+2) ≃ V := Fintype.equivOfCardEq
      (by simp [Four,hm]; omega)
    obtain ⟨u,B,hu,hb⟩ := remove_four hd ht (reindex h e)
    exact ih hu hb (Fintype.card_fin _)

theorem two_squares (d : ℕ) {A : V → V → ℤ} (h : Orth A d)
    (hm : Fintype.card V % 4 = 2) : ∃ a b : ℕ, d = a^2+b^2 := by
  by_cases z : d = 0
  · exact ⟨0,0,by simp [z]⟩
  exact go d (by omega) (Fintype.card V/4) (t := 1) (by decide)
    (A := A) (by simpa using h) (by omega)

end Book.Orthogonal

/-!
# The upper endpoint of the K₂,ₙ conjecture

On 4n-2 vertices, a hypothetical avoiding colouring forces a nonnegative
defect whose total sum is identically zero. The resulting equations on
row sums contradict their odd parity. Alongside the converse from the
conference criterion this recovers the upper endpoint characterization.
-/

namespace Book.KTwo
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

private def loss (S : V → V → ℤ) (x y : V) : ℤ :=
  row S x * S x y + row S y * S y x - 2 * dot S x y - 2 +
    (if x=y then 2 * (Fintype.card V : ℤ) else 0)

private theorem loss_sum {S : V → V → ℤ} (h : Valid S) :
    ∑ i, ∑ j, loss S i j = 0 := by
  have h₁ : (∑ x, ∑ y, row S x * S x y) = ∑ x, row S x * row S x := by
    simp only [← Finset.mul_sum, row]
  have h₂ : (∑ x, ∑ y, row S y * S y x) = ∑ x, row S x * row S x := by
    rw [sum_comm]
    exact h₁
  have h₃ : (∑ x, ∑ y, 2 * dot S x y) = 2 * ∑ x, row S x * row S x := by
    simp only [← mul_sum, sum_dot S h.1]
  unfold loss
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [h₁,h₂,h₃]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  ring

private theorem impossible {S : V → V → ℤ} (h : Valid S) (hz : ∀ i, S i i = 0)
    (hn : 6 ≤ Fintype.card V)
    (hb : ∀ i j, i ≠ j →
        dot S i j - S i j * (row S i + row S j) ≤ -2 ∧
        dot S i j + S i j * (row S i + row S j) ≤ 2) : False := by
  have nn (i j : V) : 0 ≤ loss S i j := by
    by_cases hi : i=j
    · subst j
      simp [loss,hz,square_diag h hz]
      omega
    obtain ⟨a,b⟩ := hb i j hi
    simp only [loss,hi,↓reduceIte,h.1 j i]
    linarith
  have v (i j : V) : loss S i j = 0 := by
    have l : loss S i j ≤ ∑ y, loss S i y :=
      single_le_sum (f := loss S i) (fun y _ => nn i y) (mem_univ j)
    have r : (∑ y, loss S i y) ≤ ∑ x, ∑ y, loss S x y :=
      single_le_sum (f := fun x => ∑ y, loss S x y)
        (fun x _ => sum_nonneg (fun y _ => nn x y)) (mem_univ i)
    exact le_antisymm ((l.trans r).trans_eq (loss_sum h)) (nn i j)
  have eq (i j : V) : row S i + row S j =
      2 * S i j + (if i=j then 2 * row S i else 0) := by
    by_cases he : i=j
    · subst j
      rw [hz,ite_eq_left rfl]
      ring
    have g := v i j
    obtain ⟨a,b⟩ := hb i j he
    simp only [loss,he,↓reduceIte,h.1 j i] at g ⊢
    rcases h.2 i j he with t|t <;> rw [t] at g a b ⊢ <;> linarith
  let R := ∑ i, row S i
  have rel (i : V) : (Fintype.card V:ℤ) * row S i + R = 4 * row S i := by
    have e := sum_congr (s₁ := univ) rfl (fun j _ => eq i j)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
      sum_ite_eq,mem_univ,↓reduceIte] at e
    change _ + R = 2 * row S i + 2 * row S i at e
    omega
  have all := sum_congr (s₁ := univ) rfl (fun i _ => rel i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at all
  have hr : R = 0 := by
    change (Fintype.card V:ℤ)*R + Fintype.card V*R = 4*R at all
    have z : (2*(Fintype.card V:ℤ)-4) * R = 0 := by linarith only [all]
    exact (mul_eq_zero.mp z).resolve_left (by omega)
  have van (i : V) : row S i = 0 := by
    have e := rel i
    rw [hr] at e
    have z : ((Fintype.card V:ℤ)-4) * row S i = 0 := by linarith only [e]
    exact (mul_eq_zero.mp z).resolve_left (by omega)
  let e := Fintype.equivFin V
  let i := e.symm ⟨0,by omega⟩
  let j := e.symm ⟨1,by omega⟩
  have ij : i ≠ j := by
    intro t
    have z := congrArg Fin.val (e.symm.injective t)
    simp at z
  have k := eq i j
  rw [van,van,ite_eq_right ij] at k
  rcases h.2 i j ij with b|b <;> omega

theorem upper (n : ℕ) (hn : 2 ≤ n) : Forces (4*n-2) n := by
  by_contra hf
  unfold Forces at hf
  push Not at hf
  obtain ⟨c,hc,h₀,h₁⟩ := hf
  let K := fun i j => if i=j then (0:ℤ) else val (c i j)
  have hz (i) : K i i = 0 := by simp [K]
  have rep (i j) (h : i ≠ j) : K i j = val (c i j) := by simp [K,h]
  have hv : Valid K := by
    constructor
    · intro i j
      simp only [K, hc i j, eq_comm (a := i) (b := j)]
    · intro i j h
      rw [rep i j h]
      cases c i j <;> simp [Sign,val]
  have bound (i j) (hij : i ≠ j) :
      dot K i j - K i j * (row K i + row K j) ≤ -2 ∧
      dot K i j + K i j * (row K i + row K j) ≤ 2 := by
    have hr : (pages K (-1) i j).card < n := by
      by_contra! bad
      exact h₀ ((contains_iff rep false n).mpr ⟨i,j,hij,bad⟩)
    have hb : (pages K 1 i j).card < n := by
      by_contra! bad
      exact h₁ ((contains_iff rep true n).mpr ⟨i,j,hij,bad⟩)
    have er := four_common hv hij (t := -1) (Or.inl rfl)
    have eb := four_common hv hij (t := 1) (Or.inr rfl)
    rw [Fintype.card_fin, hz, hz] at er eb
    rcases hv.2 _ _ hij with e|e <;> rw [e] at er eb ⊢ <;> omega
  exact impossible hv hz (by rw [Fintype.card_fin]; omega) bound

theorem of_conference {S : V → V → ℤ} (h : Conference S) {n : ℕ} (hn : 2 ≤ n)
    (hc : Fintype.card V = 4*n-3) : IsRamsey n (4*n-2) := by
  refine ⟨upper n hn,fun m hm => ?_⟩
  apply witness h.valid _ _ (by omega)
  · intro i j hij
    have k := four_common h.valid hij (t := -1) (Or.inl rfl)
    rw [h.diag,h.diag,h.balanced,h.balanced,h.corr i j hij,hc] at k
    rcases h.valid.2 _ _ hij with a|a <;> rw [a] at k <;> omega
  · intro i j hij
    have k := four_common h.valid hij (t := 1) (Or.inr rfl)
    rw [h.diag,h.diag,h.balanced,h.balanced,h.corr i j hij,hc] at k
    rcases h.valid.2 _ _ hij with a|a <;> rw [a] at k <;> omega

theorem conference_iff (n : ℕ) (hn : 4 ≤ n) :
    IsRamsey n (4*n-2) ↔ ∃ S : Fin (4*n-3) → Fin (4*n-3) → ℤ, Conference S := by
  constructor
  · intro h
    obtain ⟨S,b⟩ := bounded_of_failure n (by omega) (h.2 _ (by omega))
    exact ⟨S,b.conference (s := n-1) (by rw [Fintype.card_fin]; omega) (by omega)⟩
  · rintro ⟨S,h⟩
    exact of_conference h (by omega) (Fintype.card_fin _)

theorem upper_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (h : p^e = 4*n-3) : IsRamsey n (4*n-2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,hF,P,card,hP⟩ := has_conference_of_prime_power p e he (by omega)
  exact of_conference hP hn (card.trans h)

set_option maxRecDepth 10000 in
theorem value_190 : IsRamsey 190 758 :=
  upper_prime_power 757 1 (by decide) (by decide) (by decide) (by decide)

theorem diagonal_alternative (n : ℕ) (hn : 4 ≤ n)
    (h : ∀ m, m < 4*n-3 → ¬ Forces m n) :
    IsRamsey n (4*n-3) ∨ IsRamsey n (4*n-2) := by
  by_cases q : Forces (4*n-3) n
  · exact Or.inl ⟨q,h⟩
  obtain ⟨S,b⟩ := bounded_of_failure n (by omega) q
  exact Or.inr ((conference_iff n hn).mpr
    ⟨S,b.conference (s := n-1) (by rw [Fintype.card_fin]; omega) (by omega)⟩)

end Book.KTwo

/-!
# Arithmetic exclusions for the ordinary K₂,ₙ Ramsey problem

If 4n-3 is not a sum of two squares, the upper endpoint of the conjecture
is impossible. This suffices to settle additional even cases such as
n=34, and every odd power of 11 whose exponent is 1 modulo 42.
-/

namespace Book
open Finset

theorem Board.Border.two_squares {V : Type} [Fintype V] {D : V → V → ℤ}
    (h : Board.Border D) (hp : 0 < Fintype.card V) :
    ∃ a b : ℕ, Fintype.card V - 1 = a^2+b^2 := by
  classical
  apply Orthogonal.two_squares (A := D) _ _ (h.order hp)
  intro i j
  change dot D i j = _
  by_cases hij : i=j
  · subst j
    rw [square_diag h.valid h.diag,ite_eq_left rfl]
    omega
  rw [h.orth _ _ hij, ite_eq_right hij]

namespace KTwo

theorem nonsquare_upper (n : ℕ) (hn : 4 ≤ n)
    (bad : ¬∃ a b : ℕ, 4*n-3 = a^2+b^2) : Forces (4*n-3) n := by
  by_contra hf
  obtain ⟨S,h⟩ := bounded_of_failure n (by omega) hf
  have core := h.conference (s := n-1) (by rw [Fintype.card_fin]; omega) (by omega)
  have mat := Board.border_ok core (by rw [Fintype.card_fin]; omega)
  have need := mat.two_squares (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  rw [Fintype.card_option,Fintype.card_fin,Nat.add_sub_cancel] at need
  exact bad need

private theorem both_zero {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    (x y : ZMod p) (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  by_cases hy : y = 0
  · rw [hy,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,pow_two] at h
    exact ⟨mul_self_eq_zero.mp h,hy⟩
  have neg : IsSquare (-1 : ZMod p) := by
    refine ⟨x/y,?_⟩
    rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero 2 hy)]
    exact (by linear_combination -h)
  have bad := FiniteField.isSquare_neg_one_iff.mp neg
  rw [ZMod.card] at bad
  exact False.elim (bad hp)

theorem not_two_squares {d p : ℕ} (hp : p.Prime) (hr : p%4=3)
    (dv : p ∣ d) (nd : ¬p^2 ∣ d) : ¬∃ a b : ℕ, d = a^2+b^2 := by
  rintro ⟨a,b,rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at h
  obtain ⟨ha,hb⟩ := both_zero hr _ _ h
  exact nd (dvd_add (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp ha) 2)
    (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hb) 2))

theorem nonsquare_exact (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4=3) {n : ℕ} (hn : 4 ≤ n) (size : p^e*(p^e+1)+4=4*n)
    (bad : ¬∃ a b : ℕ, 4*n-3=a^2+b^2) : IsRamsey n (4*n-3) :=
  ⟨nonsquare_upper n hn bad,prime_power_lower p e hp he hq size⟩

theorem value_34 : IsRamsey 34 133 :=
  nonsquare_exact 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide))

theorem value_139 : IsRamsey 139 553 :=
  nonsquare_exact 23 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide))

theorem value_1744 : IsRamsey 1744 6973 :=
  nonsquare_exact 83 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (not_two_squares (p := 19) (by decide) (by decide) (by decide) (by decide))

end KTwo

theorem joint_powers_eleven (j : ℕ) :
    let q := 11^(42*j+1)
    let n := (q+1)/4 * q + 1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := 11^(42*j+1)
  let n := (q+1)/4 * q + 1
  have d := design_odd_powers 11 (21*j) (by decide) (by decide)
  rw [show 2*(21*j)+1=42*j+1 by omega] at d
  change 21*j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) at d
  obtain ⟨gt,ev,b⟩ := d
  change j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3)
  refine ⟨by omega,ev,b,?_⟩
  have h : q % 196 = 11 := by
    unfold q
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,show (11:ℕ)^42%196=1 by decide,one_pow]
    rfl
  have full : 4*n = q*(q+1)+4 := by
    unfold n
    rw [Nat.mul_add 4,← mul_assoc 4,show 4*((q+1)/4)=q+1 by omega,mul_comm (q+1)]
  have mm : (q*(q+1))%49 = 34 := by
    rw [Nat.mul_mod,show q%49=11 by omega,show (q+1)%49=12 by omega]
  exact KTwo.nonsquare_exact 11 (42*j+1) (by decide) (by omega)
    (show q%4=3 by omega) (by omega) full.symm
    (KTwo.not_two_squares (p := 7) (by decide) (by decide) (by omega)
      (by norm_num; omega))

end Book

/-!
# Four blocks for the ordinary Ramsey problem for K₂,ₙ

For a field of order q ≡ 3 modulo 4, use the symmetric array χ(x+y).
The zero at y = -x is filled by a balanced sign block C of order four.
The other blocks are signed copies of a symmetric Hadamard matrix H.
Commutation of H and C cancels the mixed terms in the row products.

All rows have sum zero. The diagonal signs can vary, since allowing
the two endpoints in a common-neighbour count gives an upper estimate.
-/

namespace Book
namespace KFour
open Barrier Finset Reflected

/-- Sign matrices suitable for both complete and complete bipartite hosts. -/
structure Balanced {T : Type} [Fintype T] (K : T → T → ℤ) : Prop extends Signed K where
  rows : ∀ i, row K i = 0
  nonpos : ∀ i j, i ≠ j → dot K i j ≤ 0

theorem Balanced.valid {T : Type} [Fintype T] {K : T → T → ℤ} (h : Balanced K) :
    Valid K := ⟨h.symm, fun i j _ => h.sign i j⟩

theorem Balanced.lower {T : Type} [Fintype T] {K : T → T → ℤ} (h : Balanced K)
    {n : ℕ} (hc : Fintype.card T + 4 = 4*n) :
    ∀ m, m < 4*n-3 → ¬ KTwo.Forces m n := by
  classical
  have bound (t : ℤ) (ht : Sign t) (x y : T) (hne : x ≠ y) :
      (pages K t x y).card < n := by
    have a : 0 ≤ 1 + t * K x y := by
      rcases ht with rfl | rfl <;> rcases h.sign x y with e | e <;> rw [e] <;> decide
    have b : 0 ≤ 2 + t * (K x x + K y y) := by
      rcases ht with rfl | rfl <;> rcases h.sign x x with e | e <;>
        rcases h.sign y y with f | f <;> rw [e,f] <;> decide
    have eq := KTwo.four_common h.valid hne ht
    rw [h.rows, h.rows, zero_add, mul_zero, add_zero] at eq
    have boundProd := mul_nonneg a b
    have nonposDot := h.nonpos x y hne
    omega
  intro m hm
  exact KTwo.witness h.valid (bound _ (Or.inl rfl)) (bound _ (Or.inr rfl)) (by omega)

/-! ## The two sign blocks -/

def H (i j : Fin 4) : ℤ := if i = j then 1 else -1

private def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def C : Fin 4 → Fin 4 → ℤ :=
  four (four (-1) (-1) 1 1) (four (-1) 1 (-1) 1)
    (four 1 (-1) 1 (-1)) (four 1 1 (-1) (-1))

theorem Hsymm : ∀ i j, H i j = H j i := by decide +kernel
theorem Csymm : ∀ i j, C i j = C j i := by decide +kernel
theorem Hsign : ∀ i j, Sign (H i j) := by unfold Sign; decide +kernel
theorem Csign : ∀ i j, Sign (C i j) := by unfold Sign; decide +kernel
theorem Crows : ∀ i, row C i = 0 := by decide +kernel
theorem Hdot : ∀ i j, dot H i j = if i = j then 4 else 0 := by decide +kernel
theorem Cdot : ∀ i j, i ≠ j → dot C i j ≤ 0 := by decide +kernel
theorem commute : ∀ i j, corr H C i j = corr C H i j := by decide +kernel

private theorem block_dot (a b c d : ℤ) (i j : Fin 4) :
    (∑ k, (a * H i k + b * C i k) * (c * H j k + d * C j k)) =
      a * c * dot H i j + b * d * dot C i j + (a * d + b * c) * corr H C i j := by
  have hm : b * c * corr H C i j = b * c * corr C H i j := by rw [commute]
  rw [add_mul (a * d), hm]
  unfold dot corr
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-! ## Reflection at the missing positions -/

section Kernel

variable {F : Type} [Zero F] [Fintype F] [DecidableEq F] {e : ℤ} (p : Kernel F e)

private def R (x y : F) : ℤ := if p.rev x = y then 1 else 0

def mat (u v : F × Fin 4) : ℤ :=
  p.D u.1 v.1 * H u.2 v.2 + R p u.1 v.1 * C u.2 v.2

theorem signed : Signed (mat p) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩
    have eq : p.rev x = y ↔ p.rev y = x :=
      ⟨fun h => by subst y; exact p.inv x, fun h => by subst x; exact p.inv y⟩
    simp only [mat, R, p.symm x y, Hsymm i j, Csymm i j, eq]
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases h : p.rev x = y
    · subst y
      simpa [mat, R, p.zero] using Csign i j
    · rcases p.full x y h with hd | hd <;> rcases Hsign i j with hs | hs <;>
        norm_num [mat, R, h, hd, hs, Sign]

theorem rows (u : F × Fin 4) : row (mat p) u = 0 := by
  rcases u with ⟨x,i⟩
  have bl (y : F) : (∑ j, mat p (x,i) (y,j)) = p.D x y * row H i := by
    simp only [mat, sum_add_distrib, ← mul_sum]
    change p.D x y * row H i + R p x y * row C i = _
    rw [Crows, mul_zero, add_zero]
  rw [row, Fintype.sum_prod_type]
  simp_rw [bl]
  rw [← sum_mul]
  exact (congrArg (fun a : ℤ => a * row H i) (p.rows x)).trans (zero_mul _)

private theorem Rdot (x y : F) : dot (R p) x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [dot, R]
  · simp [dot, R, h, p.inv.injective.ne h]

theorem products (x y : F) (i j : Fin 4) :
    dot (mat p) (x,i) (y,j) =
      dot p.D x y * dot H i j + (if x = y then dot C i j else 0) := by
  have a : (∑ z, p.D x z * R p y z) = p.D x (p.rev y) := by simp [R, mul_ite]
  have b : (∑ z, R p x z * p.D y z) = p.D y (p.rev x) := by simp [R, ite_mul]
  have g : dot (mat p) (x,i) (y,j) =
      dot p.D x y * dot H i j + dot (R p) x y * dot C i j := by
    unfold dot
    rw [Fintype.sum_prod_type]
    simp only [mat, block_dot, sum_add_distrib, ← sum_mul, a, b, p.cross, zero_mul, add_zero]
    rfl
  rw [g, Rdot]
  split <;> simp

theorem nonpos (u v : F × Fin 4) (hne : u ≠ v) : dot (mat p) u v ≤ 0 := by
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  rw [products, Hdot]
  by_cases h : x = y
  · subst y
    have hij : i ≠ j := fun he => hne (by rw [he])
    simpa [hij] using Cdot i j hij
  · rw [p.orth _ _ h, ite_eq_right h]
    split <;> decide

theorem checked : Balanced (mat p) := ⟨signed p, rows p, nonpos p⟩

end Kernel

/-- An explicit balanced witness exists for every field order 3 modulo 4. -/
theorem prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    ∃ (T : Type) (_ : Fintype T) (K : T → T → ℤ),
      Fintype.card T = 4 * p^e ∧ Balanced K := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  let f := paleyKernel (F := GaloisField p e) (by rw [card]; exact hq)
  exact ⟨GaloisField p e × Fin 4, inferInstance, mat f,
    by rw [Fintype.card_prod, Fintype.card_fin, card, mul_comm], checked f⟩

end KFour

namespace KTwo

/-- The lower endpoint for n-1 a prime power congruent to 3 modulo 4. -/
theorem four_prime_power_lower (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    ∀ m, m < 4*p^e+1 → ¬ Forces m (p^e+1) := by
  obtain ⟨T,fT,K,hc,h⟩ := KFour.prime_power p e hp he hq
  have b := h.lower (n := p^e+1) (by omega)
  rwa [show 4*(p^e+1)-3 = 4*p^e+1 by omega] at b

theorem four_prime_power_exact (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3)
    (bad : ¬ ∃ a b : ℕ, 4*p^e+1 = a^2 + b^2) : IsRamsey (p^e+1) (4*p^e+1) := by
  refine ⟨?_, four_prime_power_lower p e hp he hq⟩
  have eq : 4*(p^e+1)-3 = 4*p^e+1 := by omega
  rw [← eq] at bad ⊢
  exact nonsquare_upper _ (by omega) bad

theorem value_24 : IsRamsey 24 93 :=
  four_prime_power_exact 23 1 (by decide) (by decide) (by decide)
    (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

theorem value_60 : IsRamsey 60 237 :=
  four_prime_power_exact 59 1 (by decide) (by decide) (by decide)
    (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

/-- Unbounded even n where the arithmetic obstruction fixes the exact value. -/
theorem four_powers_23 (j : ℕ) :
    let q := 23^(6*j+1)
    j < q+1 ∧ Even (q+1) ∧ IsRamsey (q+1) (4*q+1) := by
  have h : 23^(6*j+1) % 36 = 23 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show (23:ℕ)^6 % 36 = 1 by decide, one_pow]
    rfl
  have large : j < 23^(6*j+1) :=
    lt_of_le_of_lt (by omega : j ≤ 6*j+1) (Nat.lt_pow_self (by decide : 1 < 23))
  dsimp only
  refine ⟨by omega, Nat.even_iff.mpr (by omega),
    four_prime_power_exact 23 _ (by decide) (by omega) (by omega) ?_⟩
  exact not_two_squares (p := 3) (by decide) (by decide) (by omega) (by norm_num; omega)

end KTwo
end Book

/-!
# Lifting a decomposition into signed regular graphs

Let each edge of a complete graph occur in precisely one signed graph,
called a tile. The signed adjacency matrix of each tile has orthogonal
rows, and each active row has squared norm r. At each vertex assign the
incident tiles distinct balanced Hadamard vectors. Use the one remaining
vector for a negative self block. The resulting matrix simultaneously
avoids books two pages apart and a monochromatic complete bipartite graph.
-/

namespace Book.Tile

open Finset

variable {T C X I : Type} [Fintype T] {r : ℕ}

/-- A symmetric weighing matrix on a subset of the vertices. -/
structure Good (r : ℕ) (A : T → T → ℤ) : Prop where
  symm : ∀ x y, A x y = A y x
  sign : ∀ x y, A x y ≠ 0 → Sign (A x y)
  diag : ∀ x, A x x = 0
  ortho : ∀ x y, x ≠ y → dot A x y = 0
  norm : ∀ x, dot A x x = 0 ∨ dot A x x = r

/-- The tiles give an edge decomposition, with exactly one sign for each edge. -/
structure Tiling (r : ℕ) (W : C → T → T → ℤ) : Prop where
  pos : 0 < r
  good : ∀ c, Good r (W c)
  cover : ∀ x y, x ≠ y → ∃! c, W c x y ≠ 0

variable {W : C → T → T → ℤ}

private theorem square {z : ℤ} (h : Sign z) : z*z = 1 := by
  rcases h with rfl | rfl <;> decide

private theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

/-- A distinguished extra tile supplies the diagonal blocks. -/
noncomputable def augmented (W : C → T → T → ℤ) : Option C → T → T → ℤ := by
  classical
  exact fun c x y => match c with
    | none => if x = y then -1 else 0
    | some d => W d x y

namespace Tiling

variable (h : Tiling r W)

include h in
theorem symm (c : Option C) (x y : T) :
    augmented W c x y = augmented W c y x := by
  cases c with
  | none => by_cases e : x = y <;> simp [augmented, e, Ne.symm]
  | some d => exact (h.good d).symm x y

include h in
theorem sign (c : Option C) (x y : T) (ne : augmented W c x y ≠ 0) :
    Sign (augmented W c x y) := by
  cases c with
  | none =>
    by_cases e : x = y
    · simp [augmented, e, Sign]
    · simp [augmented, e] at ne
  | some d => exact (h.good d).sign x y ne

include h in
theorem unique (x y : T) : ∃! c, augmented W c x y ≠ 0 := by
  by_cases e : x = y
  · subst y
    refine ⟨none, by simp [augmented], ?_⟩
    rintro (_ | c) hc
    · rfl
    · exact (hc ((h.good c).diag x)).elim
  · obtain ⟨d, hd, he⟩ := h.cover x y e
    refine ⟨some d, hd, ?_⟩
    rintro (_ | c) hc
    · simp [augmented, e] at hc
    · exact congrArg some (he c hc)

include h in
theorem ortho (c : Option C) (x y : T) (ne : x ≠ y) :
    dot (augmented W c) x y = 0 := by
  cases c with
  | none =>
    apply Finset.sum_eq_zero
    intro z _
    by_cases e : x = z
    · subst z
      simp [augmented, ne.symm]
    · simp [augmented, e]
  | some d => exact (h.good d).ortho _ _ ne

include h in
theorem incident (x : T) (c : C) (y : T) (hne : W c x y ≠ 0) :
    dot (W c) x x = r := by
  rcases (h.good c).norm x with hz | eq
  · have le : W c x y * W c x y ≤ dot (W c) x x :=
      Finset.single_le_sum (f := fun z => W c x z * W c x z)
        (fun z _ => mul_self_nonneg _) (mem_univ y)
    rw [square ((h.good c).sign x y hne), hz] at le
    omega
  · exact eq

variable [Fintype C]

include h in
theorem total (x : T) :
    (∑ c, dot (W c) x x) = (Fintype.card T : ℤ) - 1 := by
  classical
  have term (y : T) : (∑ c, W c x y * W c x y) =
      1 - (if x = y then 1 else 0) := by
    by_cases e : x = y
    · subst y
      simp [fun c => (h.good c).diag x]
    obtain ⟨c, hc, he⟩ := h.cover x y e
    rw [sum_eq_single c, square ((h.good c).sign _ _ hc)]
    · simp [e]
    · intro d _ hdc
      have hz : W d x y = 0 := by_contra fun hd => hdc (he d hd)
      rw [hz, zero_mul]
    · simp
  unfold dot
  rw [sum_comm]
  simp_rw [term]
  simp [sum_sub_distrib]

end Tiling

variable [Fintype C] [Fintype X] [Fintype I]

/-- A local label is needed only for a nonzero row of a tile. -/
noncomputable def active (W : C → T → T → ℤ) (x : T) : Finset C := by
  classical
  exact univ.filter fun c => dot (W c) x x ≠ 0

theorem active_iff (x : T) (c : C) : c ∈ active W x ↔ dot (W c) x x ≠ 0 := by
  simp [active]

theorem active_card (h : Tiling r W) (x : T) :
    (active W x).card * r + 1 = Fintype.card T := by
  classical
  have eq : (∑ c, dot (W c) x x) = ((active W x).card : ℤ) * r := by
    have term (c : C) : dot (W c) x x = if c ∈ active W x then (r : ℤ) else 0 := by
      rcases (h.good c).norm x with h0 | hr
      · simp [active_iff, h0]
      · simp [active_iff, hr]
    simp_rw [term]
    rw [← sum_filter, show (univ.filter fun c => c ∈ active W x) = active W x by ext; simp]
    simp
  rw [h.total x] at eq
  have hn : ((active W x).card : ℤ) * r + 1 = Fintype.card T := by omega
  exact_mod_cast hn

/-- Vectors for unused slots are zero. The active vectors and the
distinguished vector together give a full normalized Hadamard frame. -/
structure Labels (W : C → T → T → ℤ) (v : T → Option C → X → ℤ) : Prop where
  balanced : ∀ x c, (∑ z, v x c z) = 0
  sign : ∀ x c y, augmented W c x y ≠ 0 → ∀ u, Sign (v x c u)
  zero : ∀ x c, dot (W c) x x = 0 → ∀ u, v x (some c) u = 0
  ortho : ∀ x c d, c ≠ d → (∑ z, v x c z * v x d z) = 0
  dual : ∀ x u w, u ≠ w → (∑ c, v x c u * v x c w) = -1

theorem labels_exist (h : Tiling r W) {f : I → X → ℤ} (hf : Design.Frame f)
    (hs : ∀ x, (active W x).card + 1 = Fintype.card I) :
    ∃ v : T → Option C → X → ℤ, Labels W v := by
  classical
  let e (x : T) : Option ↥(active W x) ≃ I :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_coe, hs])
  let v (x : T) (c : Option C) (z : X) : ℤ :=
    match c with
    | none => f (e x none) z
    | some d => if hd : d ∈ active W x then f (e x (some ⟨d,hd⟩)) z else 0
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (_ | c)
    · exact hf.balanced _
    · by_cases hc : c ∈ active W x <;> simp [v, hc, hf.balanced]
  · rintro x (_ | c) y hne z
    · exact hf.sign _ _
    · have hc : c ∈ active W x := (active_iff x c).mpr (by
        rw [h.incident x c y hne]
        exact_mod_cast h.pos.ne')
      simp only [v, hc, ↓reduceDIte]
      exact hf.sign _ _
  · intro x c h0 z
    have hc : c ∉ active W x := mt (active_iff x c).mp (not_not.mpr h0)
    simp [v, hc]
  · rintro x (_ | c) (_ | d) hne
    · exact (hne rfl).elim
    · by_cases hd : d ∈ active W x
      · simp only [v, hd, ↓reduceDIte]
        exact hf.ortho _ _ ((e x).injective.ne (by simp))
      · simp [v, hd]
    · by_cases hc : c ∈ active W x
      · simp only [v, hc, ↓reduceDIte]
        exact hf.ortho _ _ ((e x).injective.ne (by simp))
      · simp [v, hc]
    · by_cases hc : c ∈ active W x
      · by_cases hd : d ∈ active W x
        · simp only [v, hc, hd, ↓reduceDIte]
          exact hf.ortho _ _ ((e x).injective.ne (by simpa using hne))
        · simp [v, hd]
      · simp [v, hc]
  · intro x u w ne
    have eq := (e x).sum_comp (fun i => f i u * f i w)
    rw [hf.dual u w ne] at eq
    refine Eq.trans ?_ eq
    rw [Fintype.sum_option, Fintype.sum_option]
    apply congrArg (v x none u * v x none w + ·)
    have zero (c : C) (_ : c ∈ univ) (hc : c ∉ active W x) :
        v x (some c) u * v x (some c) w = 0 := by simp [v, hc]
    rw [← sum_subset (subset_univ (active W x)) zero,
      sum_subtype (active W x) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro c _
    simp [v, c.property]

/-- The signed matrix of the new graph, ordered by groups. -/
noncomputable def lift (W : C → T → T → ℤ) (v : T → Option C → X → ℤ)
    (a b : T × X) : ℤ :=
  ∑ c, augmented W c a.1 b.1 * (v a.1 c a.2 * v b.1 c b.2)

variable {v : T → Option C → X → ℤ}
variable (h : Tiling r W) (l : Labels W v)

omit [Fintype X] in
include h in
theorem entry (x y : T) (u w : X) (c : Option C) (ne : augmented W c x y ≠ 0) :
    lift W v (x,u) (y,w) = augmented W c x y * (v x c u * v y c w) := by
  classical
  apply sum_eq_single c
  · intro d _ hdc
    have z : augmented W d x y = 0 := by_contra fun hd => hdc ((h.unique x y).unique hd ne)
    exact (congrArg (· * (v x d u * v y d w)) z).trans (zero_mul _)
  · simp

include h l in
theorem valid : Valid (lift W v) := by
  constructor
  · intro a b
    unfold lift
    apply sum_congr rfl
    intro c _
    rw [h.symm, mul_comm (v a.1 c a.2)]
  · rintro ⟨x,u⟩ ⟨y,w⟩ _
    obtain ⟨c,ne,_⟩ := h.unique x y
    rw [entry h x y u w c ne]
    exact sign_mul (h.sign _ _ _ ne)
      (sign_mul (l.sign x c y ne u) (l.sign y c x (by rw [h.symm]; exact ne) w))

include h l in
theorem diag (a : T × X) : lift W v a a = -1 := by
  rcases a with ⟨x,u⟩
  have ne : augmented W none x x ≠ 0 := by simp [augmented]
  rw [entry h x x u u none ne, square (l.sign x none x ne u)]
  simp [augmented]

include l in
theorem rows (a : T × X) : row (lift W v) a = 0 := by
  unfold row
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro y _
  unfold lift
  rw [sum_comm]
  simp [← mul_sum, l.balanced]

include h l in
private theorem group_dot (x y z : T) (u w : X) :
    (∑ t, lift W v (x,u) (z,t) * lift W v (y,w) (z,t)) =
      (Fintype.card X : ℤ) * ∑ c, (augmented W c x z * augmented W c y z) *
        (v x c u * v y c w) := by
  classical
  obtain ⟨c,hc,huc⟩ := h.unique x z
  obtain ⟨d,hd,hud⟩ := h.unique y z
  simp_rw [fun t => entry h x z u t c hc (v := v), fun t => entry h y z w t d hd (v := v)]
  have eq (t : X) : augmented W c x z * (v x c u * v z c t) *
      (augmented W d y z * (v y d w * v z d t)) =
      (augmented W c x z * augmented W d y z * (v x c u * v y d w)) *
        (v z c t * v z d t) := by ring
  simp_rw [eq]
  rw [← mul_sum, sum_eq_single c (s := univ) (f := fun e =>
     (augmented W e x z * augmented W e y z) * (v x e u * v y e w))]
  · by_cases e : c = d
    · subst d
      have hi : augmented W c z x ≠ 0 := by rw [h.symm]; exact hc
      simp_rw [fun t => square (l.sign z c x hi t)]
      simp [mul_comm]
    · have zero : augmented W c y z = 0 := by_contra fun hy => e (hud c hy)
      rw [l.ortho z c d e, zero]
      ring
  · intro a _ ha
    have hz : augmented W a x z = 0 := by_contra fun hz => ha (huc a hz)
    rw [hz, zero_mul, zero_mul]
  · simp

include h l in
/-- Row products of the lift reduce to separate products in the tiles. -/
theorem gram (x y : T) (u w : X) :
    dot (lift W v) (x,u) (y,w) = (Fintype.card X : ℤ) *
      ∑ c, dot (augmented W c) x y * (v x c u * v y c w) := by
  unfold dot
  rw [Fintype.sum_prod_type]
  simp_rw [fun z => group_dot h l x y z u w]
  rw [← mul_sum, sum_comm]
  simp only [← sum_mul]

include h l in
theorem nonpos (a b : T × X) (ne : a ≠ b) : dot (lift W v) a b ≤ 0 := by
  rcases a with ⟨x,u⟩
  rcases b with ⟨y,w⟩
  rw [gram h l]
  by_cases e : x = y
  · subst y
    have huw : u ≠ w := fun e => ne (by rw [e])
    have loop : dot (augmented W none) x x = 1 := by
      classical
      simp [dot, augmented]
    have coeff (c : C) :
        dot (augmented W (some c)) x x * (v x (some c) u * v x (some c) w) =
        (r : ℤ) * (v x (some c) u * v x (some c) w) := by
      rcases (h.good c).norm x with z | i
      · simp [l.zero x c z]
      · rw [show dot (augmented W (some c)) x x = r from i]
    rw [Fintype.sum_option, loop, one_mul]
    simp_rw [coeff]
    rw [← mul_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have g := l.dual x u w huw
    rw [Fintype.sum_option] at g
    have z : augmented W none x x ≠ 0 := by simp [augmented]
    have hr := h.pos
    rcases l.sign x none x z u with hu | hu <;> rcases l.sign x none x z w with hw | hw <;>
      rw [hu, hw] at g ⊢ <;> norm_num at g ⊢ <;> nlinarith
  · simp [h.ortho _ x y e]

include h l in
/-- The pointwise estimates apply to both Ramsey problems. -/
theorem joint_lower {n : ℕ} (hc : Fintype.card T * Fintype.card X + 4 = 4*n) :
    (∀ m, m < 4*n-3 → ¬ Forces m (n-2) n) ∧
    (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) := by
  classical
  have card : Fintype.card (T × X) + 4 = 4*n := by rw [Fintype.card_prod, hc]
  refine ⟨?_, KTwo.regular_lower (valid h l) (diag h l) (rows l) (nonpos h l) card⟩
  intro m hm
  apply witness (valid h l) _ _ (by omega)
  · intro a b hab ht
    have e := four_pages (valid h l) hab ht
    rw [rows l, rows l, diag h l, diag h l] at e
    have d := nonpos h l a b hab
    omega
  · intro a b hab ht
    have e := four_pages (valid h l) hab ht
    rw [rows l, rows l, diag h l, diag h l] at e
    have d := nonpos h l a b hab
    omega

include h in
theorem of_hadamard {H : X → X → ℤ} (g : Design.Hadamard H)
    (hx : 2 ≤ Fintype.card X)
    (hs : Fintype.card T = (Fintype.card X - 2) * r + 1)
    {n : ℕ} (hc : Fintype.card T * Fintype.card X + 4 = 4*n) :
    (∀ m, m < 4*n-3 → ¬ Forces m (n-2) n) ∧
    (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have frame := Design.frame g p
  obtain ⟨v, hv⟩ := labels_exist h frame (by
    intro x
    have eq := active_card h x
    rw [hs, Nat.add_right_cancel_iff, Nat.mul_left_inj h.pos.ne'] at eq
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ p), card_univ]
    omega)
  exact joint_lower h hv hc

end Book.Tile

/-!
# Transporting and joining signed edge decompositions

We can join complete graph decompositions at one common vertex. A
decomposition of a complete bipartite graph supplies the remaining edges.
-/

namespace Book.Tile

open Finset

section Transport

variable {U T C : Type} {r : ℕ}

/-- Extend a signed graph by introducing isolated vertices. -/
noncomputable def push (e : U ↪ T) (A : U → U → ℤ) (x y : T) : ℤ :=
  Function.extend e (fun i => Function.extend e (A i) 0) 0 x y

theorem push_apply (e : U ↪ T) (A : U → U → ℤ) (i j : U) :
    push e A (e i) (e j) = A i j := by
  simp [push, e.injective.extend_apply]

theorem push_zero_left {e : U ↪ T} (A : U → U → ℤ) {x : T} (y : T)
    (hx : x ∉ Set.range e) : push e A x y = 0 := by
  simp [push, Function.extend_apply' _ _ _ hx]

theorem push_zero_right {e : U ↪ T} (A : U → U → ℤ) (x : T) {y : T}
    (hy : y ∉ Set.range e) : push e A x y = 0 := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hx
    simp [push, e.injective.extend_apply, Function.extend_apply' _ _ _ hy]
  · exact push_zero_left _ _ hx

theorem push_ne {e : U ↪ T} {A : U → U → ℤ} {x y : T} (ne : push e A x y ≠ 0) :
    ∃ i j, e i = x ∧ e j = y ∧ A i j ≠ 0 := by
  have hx : x ∈ Set.range e := by_contra fun h => ne (push_zero_left _ _ h)
  have hy : y ∈ Set.range e := by_contra fun h => ne (push_zero_right _ _ h)
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i,j,rfl,rfl,by rwa [push_apply] at ne⟩

variable [Fintype U] [Fintype T]

theorem push_dot (e : U ↪ T) (A : U → U → ℤ) (i j : U) :
    dot (push e A) (e i) (e j) = dot A i j := by
  symm
  unfold dot
  apply Fintype.sum_of_injective e e.injective
  · intro y hy
    rw [push_zero_right _ _ hy, zero_mul]
  · intro k
    rw [push_apply, push_apply]

theorem Good.push {A : U → U → ℤ} (g : Good r A) (e : U ↪ T) :
    Good r (push e A) := by
  constructor
  · intro x y
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : y ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hy
        rw [push_apply, push_apply, g.symm]
      · rw [push_zero_right _ _ hy, push_zero_left _ _ hy]
    · rw [push_zero_left _ _ hx, push_zero_right _ _ hx]
  · intro x y ne
    obtain ⟨i,j,rfl,rfl,h⟩ := push_ne ne
    rw [push_apply]
    exact g.sign _ _ h
  · intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      rw [push_apply, g.diag]
    · exact push_zero_left _ _ hx
  · intro x y ne
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : y ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hy
        rw [push_dot]
        exact g.ortho _ _ (fun he => ne (congrArg e he))
      · simp [dot, fun z => push_zero_left A z hy]
    · simp [dot, fun z => push_zero_left A z hx]
  · intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      rw [push_dot]
      exact g.norm i
    · left
      simp [dot, fun z => push_zero_left A z hx]

theorem Tiling.transport {W : C → U → U → ℤ} (p : Tiling r W) (e : U ≃ T) :
    Tiling r (fun c => push e.toEmbedding (W c)) := by
  refine ⟨p.pos, fun c => (p.good c).push e.toEmbedding, ?_⟩
  intro x y ne
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  change ∃! c, push e.toEmbedding (W c) (e.toEmbedding i) (e.toEmbedding j) ≠ 0
  simp_rw [push_apply]
  exact p.cover i j (fun h => ne (congrArg e h))

end Transport

namespace Join

abbrev Points (I X : Type) := Option (X × I)

/-- A decomposition of the complete graph on one extra point and n sets of size |I|. -/
def Shape (r : ℕ) (I : Type) [Fintype I] (n : ℕ) : Prop :=
  ∃ (X C : Type) (_ : Fintype X) (_ : Fintype C) (W : C → Points I X → Points I X → ℤ),
    Fintype.card X = n ∧ Tiling r W

/-- A decomposition of a complete bipartite graph into signed regular graphs. -/
structure Bridge {I E : Type} [Fintype I] (r : ℕ) (V : E → Bool × I → Bool × I → ℤ) : Prop where
  good : ∀ e, Good r (V e)
  side : ∀ e p q, p.1 = q.1 → V e p q = 0
  cross : ∀ i j, ∃! e, V e (false,i) (true,j) ≠ 0

section

variable {X Y C D E I : Type} {r : ℕ}

private def putL : Points I X ↪ Points I (X ⊕ Y) where
  toFun := Option.map (fun p => (Sum.inl p.1, p.2))
  inj' := by
    rintro (_ | ⟨x,i⟩) (_ | ⟨y,j⟩) h <;> simp_all

private def putR : Points I Y ↪ Points I (X ⊕ Y) where
  toFun := Option.map (fun p => (Sum.inr p.1, p.2))
  inj' := by
    rintro (_ | ⟨x,i⟩) (_ | ⟨y,j⟩) h <;> simp_all

private def putB (x : X) (y : Y) : Bool × I ↪ Points I (X ⊕ Y) where
  toFun := fun p => some (if p.1 then Sum.inr y else Sum.inl x, p.2)
  inj' := by
    rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ h <;> simp_all

private theorem shared {x : Points I X} {y : Points I Y} (h : putL x = putR y) :
    x = none ∧ y = none := by
  change Option.map (fun p => (Sum.inl p.1, p.2)) x =
    Option.map (fun p => (Sum.inr p.1, p.2)) y at h
  cases x <;> cases y <;> simp_all

private theorem bridgeL {x : X} {y : Y} {p : Bool × I} {a : Points I X}
    (h : putB x y p = putL a) : p.1 = false := by
  change some (if p.1 then Sum.inr y else Sum.inl x, p.2) =
    Option.map (fun q => (Sum.inl q.1, q.2)) a at h
  rcases p with ⟨(_|_),i⟩ <;> cases a <;> simp_all

private theorem bridgeR {x : X} {y : Y} {p : Bool × I} {a : Points I Y}
    (h : putB x y p = putR a) : p.1 = true := by
  change some (if p.1 then Sum.inr y else Sum.inl x, p.2) =
    Option.map (fun q => (Sum.inr q.1, q.2)) a at h
  rcases p with ⟨(_|_),i⟩ <;> cases a <;> simp_all

variable (A : C → Points I X → Points I X → ℤ) (B : D → Points I Y → Points I Y → ℤ)

/-- The tiles of both original decompositions share just one point.
Use the bridge decomposition on each pair of sets on opposite sides. -/
private noncomputable def joined (V : E → Bool × I → Bool × I → ℤ) :
    C ⊕ D ⊕ (X × Y × E) → Points I (X ⊕ Y) → Points I (X ⊕ Y) → ℤ
  | .inl c => push putL (A c)
  | .inr (.inl d) => push putR (B d)
  | .inr (.inr (x,y,e)) => push (putB x y) (V e)

variable [Fintype X] [Fintype Y] [Fintype I] {A B} {V : E → Bool × I → Bool × I → ℤ}

omit [Fintype Y] in
private theorem sameL (g : Bridge r V) (ha : Tiling r A) (p q : Points I X) (ne : p ≠ q)
    (B : D → Points I Y → Points I Y → ℤ) :
    ∃! c, joined A B V c (putL p) (putL q) ≠ 0 := by
  obtain ⟨c, hc, hu⟩ := ha.cover p q ne
  refine ⟨Sum.inl c, by simp only [joined, push_apply]; assumption, ?_⟩
  rintro (c' | d | ⟨x,y,e⟩) h
  · rw [joined, push_apply] at h
    exact congrArg Sum.inl (hu c' h)
  · rw [joined] at h
    obtain ⟨i,j,hi,hj,_⟩ := push_ne h
    exact (ne ((shared hi.symm).1.trans (shared hj.symm).1.symm)).elim
  · rw [joined] at h
    obtain ⟨i,j,hi,hj,hij⟩ := push_ne h
    exact (hij (g.side e i j ((bridgeL hi).trans (bridgeL hj).symm))).elim

omit [Fintype X] in
private theorem sameR (g : Bridge r V) (hb : Tiling r B) (p q : Points I Y) (ne : p ≠ q)
    (A : C → Points I X → Points I X → ℤ) :
    ∃! c, joined A B V c (putR p) (putR q) ≠ 0 := by
  obtain ⟨d, hd, hu⟩ := hb.cover p q ne
  refine ⟨Sum.inr (Sum.inl d), by simp only [joined, push_apply]; assumption, ?_⟩
  rintro (c | d' | ⟨x,y,e⟩) h
  · rw [joined] at h
    obtain ⟨i,j,hi,hj,_⟩ := push_ne h
    exact (ne ((shared hi).2.trans (shared hj).2.symm)).elim
  · rw [joined, push_apply] at h
    exact congrArg (fun a => Sum.inr (Sum.inl a)) (hu d' h)
  · rw [joined] at h
    obtain ⟨i,j,hi,hj,hij⟩ := push_ne h
    exact (hij (g.side e i j ((bridgeR hi).trans (bridgeR hj).symm))).elim

omit [Fintype X] [Fintype Y] in
private theorem opposite (g : Bridge r V)
    (A : C → Points I X → Points I X → ℤ) (B : D → Points I Y → Points I Y → ℤ)
    (x : X) (y : Y) (i j : I) :
    ∃! c, joined A B V c (putL (some (x,i))) (putR (some (y,j))) ≠ 0 := by
  obtain ⟨e,he,hu⟩ := g.cross i j
  refine ⟨Sum.inr (Sum.inr (x,y,e)), ?_, ?_⟩
  · change push (putB x y) (V e) (putB x y (false,i)) (putB x y (true,j)) ≠ 0
    rwa [push_apply]
  · rintro (c | d | ⟨x',y',e'⟩) h
    · rw [joined] at h
      obtain ⟨_,_,_,hj,_⟩ := push_ne h
      cases (shared hj).2
    · rw [joined] at h
      obtain ⟨_,_,hi,_,_⟩ := push_ne h
      cases (shared hi.symm).1
    · rw [joined] at h
      obtain ⟨⟨a,k⟩,⟨b,l⟩,hi,hj,hn⟩ := push_ne h
      change some (if a then Sum.inr y' else Sum.inl x', k) = some (Sum.inl x, i) at hi
      change some (if b then Sum.inr y' else Sum.inl x', l) = some (Sum.inr y, j) at hj
      cases a <;> cases b <;> simp at hi hj
      rcases hi with ⟨rfl,rfl⟩
      rcases hj with ⟨rfl,rfl⟩
      rw [hu _ hn]

private theorem joined_tiling (g : Bridge r V) (ha : Tiling r A) (hb : Tiling r B) :
    Tiling r (joined A B V) := by
  have good : ∀ c, Good r (joined A B V c) := by
    rintro (c | d | ⟨x,y,e⟩)
    · exact (ha.good c).push _
    · exact (hb.good d).push _
    · exact (g.good e).push _
  refine ⟨ha.pos, good, ?_⟩
  rintro (_ | ⟨(x|y),i⟩) (_ | ⟨(x'|y'),j⟩) h
  · exact (h rfl).elim
  · exact sameL g ha none (some (x',j)) (by simp) B
  · exact sameR g hb none (some (y',j)) (by simp) A
  · exact sameL g ha (some (x,i)) none (by simp) B
  · exact sameL g ha (some (x,i)) (some (x',j)) (fun e => h (congrArg putL e)) B
  · exact opposite g A B x y' i j
  · exact sameR g hb (some (y,i)) none (by simp) A
  · simp_rw [fun c => (good c).symm (some (Sum.inr y,i)) (some (Sum.inl x',j))]
    exact opposite g A B x' y j i
  · exact sameR g hb (some (y,i)) (some (y',j)) (fun e => h (congrArg putR e)) A

end

variable {I E : Type} [Fintype I] [Fintype E] {r : ℕ} {V : E → Bool × I → Bool × I → ℤ}

theorem Shape.add {m n : ℕ} (a : Shape r I m) (b : Shape r I n)
    (g : Bridge r V) : Shape r I (m+n) := by
  obtain ⟨X,C,_,_,A,hx,ha⟩ := a
  obtain ⟨Y,D,_,_,B,hy,hb⟩ := b
  exact ⟨X ⊕ Y, C ⊕ D ⊕ (X × Y × E), inferInstance, inferInstance, _,
    by rw [Fintype.card_sum, hx, hy], joined_tiling g ha hb⟩

theorem Shape.scale {m : ℕ} (a : Shape r I m) (g : Bridge r V) (k : ℕ) (hk : 0 < k) :
    Shape r I (m*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · simpa [e]
    rw [Nat.mul_succ]
    exact (ih (by omega)).add a g

end Join
end Book.Tile

/-!
# Explicit decompositions into signed 4-regular graphs

The octahedron and the complete bipartite graph K₄,₄ both admit signings
with mutually orthogonal rows. Two small cyclic difference families cover
the complete graphs on 25 and 33 points. These decompositions can be joined
at one vertex, using copies of K₄,₄ between their remaining vertices.
-/

namespace Book.Tile

open Finset

section Differences

variable {U G : Type} [Fintype U] [AddCommGroup G] [Fintype G]

/-- Translate one signed graph around an additive group. Every nonzero
difference must appear exactly once among its ordered edges. -/
theorem cyclic_at {r : ℕ} (hr : 0 < r) {A : U → U → ℤ} (g : Good r A) (e : U ↪ G)
    (cover : ∀ d : G, d ≠ 0 → ∃ i j, A i j ≠ 0 ∧ e j - e i = d)
    (unique : ∀ i j a b, A i j ≠ 0 → A a b ≠ 0 → e j - e i = e b - e a → i = a) :
    Tiling r (fun t : G => push (e.trans (Equiv.addRight t).toEmbedding) A) := by
  refine ⟨hr, fun _ => g.push _, ?_⟩
  intro x y ne
  obtain ⟨i,j,hn,hij⟩ := cover (y-x) (sub_ne_zero.mpr ne.symm)
  let t := x - e i
  let f := e.trans (Equiv.addRight t).toEmbedding
  have hx : f i = x := by
    change e i + (x - e i) = x
    rw [add_comm, sub_add_cancel]
  have hy : f j = y := by
    change e j + (x - e i) = y
    rw [← add_sub_assoc, add_comm _ x, add_sub_assoc, hij, add_comm, sub_add_cancel]
  refine ⟨t, ?_, ?_⟩
  · change push f A x y ≠ 0
    rwa [← hx, ← hy, push_apply]
  · intro s hs
    obtain ⟨a,b,ha,hb,hne⟩ := push_ne hs
    change e a + s = x at ha
    change e b + s = y at hb
    have h : i = a := unique _ _ _ _ hn hne (by rw [hij, ← ha, ← hb, add_sub_add_right_eq_sub])
    subst a
    unfold t
    rw [← ha, add_sub_cancel_left]

theorem cyclic {A : U → U → ℤ} (g : Good 4 A) (e : U ↪ G)
    (cover : ∀ d : G, d ≠ 0 → ∃ i j, A i j ≠ 0 ∧ e j - e i = d)
    (unique : ∀ i j a b, A i j ≠ 0 → A a b ≠ 0 → e j - e i = e b - e a → i = a) :
    Tiling 4 (fun t : G => push (e.trans (Equiv.addRight t).toEmbedding) A) :=
  cyclic_at (by decide) g e cover unique

end Differences

/-- In three groups of size two, direct a cycle of groups. On each
directed edge use a block whose two rows are both (1,−1). -/
def oct (i j : Fin 6) : ℤ :=
  if i.val/2 = j.val/2 then 0
  else if (i.val/2 + 1) % 3 = j.val/2 then
    if j.val % 2 = 0 then 1 else -1
  else if i.val % 2 = 0 then 1 else -1

theorem oct_good : Good 4 oct := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The two sides are indexed by the Boolean coordinate. -/
def bi (i j : Bool × Fin 4) : ℤ :=
  if i.1 = j.1 then 0 else if i.2 = j.2 then 1 else -1

theorem bi_good : Good 4 bi := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Each of the three pairs is a nonedge of the octahedron.
The twelve unsigned differences on the edges range from 1 to 12. -/
def loc25 (i : Fin 6) : ZMod 25 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 12
  | _ => 20

/-- The cross differences between {0,1,2,3} and {4,8,12,16}
are exactly the integers from 1 through 16. -/
def loc33 (i : Bool × Fin 4) : ZMod 33 :=
  if i.1 then 4 * ((i.2.val : ZMod 33) + 1) else i.2.val

/-- A point shared when joining two designs, and n sets of four others. -/
abbrev Points (X : Type) := Option (X × Fin 4)

/-- Existence of a decomposition of K_(4n+1) into signed graphs of degree four. -/
abbrev Shape (n : ℕ) := Join.Shape 4 (Fin 4) n

set_option maxHeartbeats 1000000 in
theorem shape_six : Shape 6 := by
  let e : Fin 6 ↪ ZMod 25 := ⟨loc25, by unfold Function.Injective; decide +kernel⟩
  have cover : ∀ d : ZMod 25, d ≠ 0 → ∃ i j, oct i j ≠ 0 ∧ e j - e i = d := by
    unfold e
    decide +kernel
  have unique : ∀ i j a b, oct i j ≠ 0 → oct a b ≠ 0 →
      e j - e i = e b - e a → i = a := by
    unfold e
    decide +kernel
  let f : ZMod 25 ≃ Points (Fin 6) := Fintype.equivOfCardEq (by simp [Points])
  exact ⟨Fin 6, ZMod 25, inferInstance, inferInstance, _, Fintype.card_fin 6,
    (cyclic oct_good e cover unique).transport f⟩

set_option maxHeartbeats 1000000 in
theorem shape_eight : Shape 8 := by
  let e : Bool × Fin 4 ↪ ZMod 33 := ⟨loc33, by unfold Function.Injective; decide +kernel⟩
  have cover : ∀ d : ZMod 33, d ≠ 0 → ∃ i j, bi i j ≠ 0 ∧ e j - e i = d := by
    unfold e
    decide +kernel
  have unique : ∀ i j a b, bi i j ≠ 0 → bi a b ≠ 0 →
      e j - e i = e b - e a → i = a := by
    unfold e
    decide +kernel
  let f : ZMod 33 ≃ Points (Fin 8) := Fintype.equivOfCardEq (by simp [Points])
  exact ⟨Fin 8, ZMod 33, inferInstance, inferInstance, _, Fintype.card_fin 8,
    (cyclic bi_good e cover unique).transport f⟩

theorem bridge_four : Join.Bridge 4 (fun _ : Unit => bi) := by
  refine ⟨fun _ => bi_good, ?_, ?_⟩
  · intro _ x y e
    simp [bi, e]
  · intro i j
    refine ⟨(), ?_, fun _ _ => rfl⟩
    simp [bi]
    split <;> decide

theorem Shape.add {m n : ℕ} (a : Shape m) (b : Shape n) : Shape (m+n) :=
  Join.Shape.add a b bridge_four

theorem Shape.plus_mul {m n : ℕ} (a : Shape m) (b : Shape n) (k : ℕ) :
    Shape (m + n*k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.add b

/-- The number t of groups is 4(h−2)+1, so each group has exactly h−2
incident tiles. Write h = 4u. The odd case starts with three copies of K₂₅,
the even case with one. Thereafter increase u by two using K₃₃. -/
theorem shape_large (u : ℕ) (hu : 4 ≤ u) : Shape (4*u-2) := by
  rcases Nat.even_or_odd u with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show 4*u-2 = 6+8*(k-1) by omega]
    exact shape_six.plus_mul shape_eight _
  · rw [show 4*u-2 = (6+6+6)+8*(k-2) by omega]
    exact ((shape_six.add shape_six).add shape_six).plus_mul shape_eight _

end Book.Tile

/-!
# A second simultaneous family

With a Hadamard matrix of order h = 4u, take t = 4(h−2)+1 groups of
size h. The incidence labels from Book.Octahedron use h−2 vectors at
each group and leave one vector for the diagonal block. At n = ut+1
this attains the book upper bound. When u ≡ 2 mod 3, the order ht+1
is 3 modulo 9, so the same construction attains the K₂,ₙ bound.
-/

namespace Book

namespace Tile

variable {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}

/-- The lower bounds come from the same signed graph. -/
theorem lower (h : Design.Hadamard H) (hu : 4 ≤ u) (hc : Fintype.card X = 4*u) :
    (∀ m, m < 4*(u*(16*u-7)+1)-3 → ¬ Forces m (u*(16*u-7)+1-2) (u*(16*u-7)+1)) ∧
    (∀ m, m < 4*(u*(16*u-7)+1)-3 → ¬ KTwo.Forces m (u*(16*u-7)+1)) := by
  obtain ⟨Y,C,_,_,W,hy,g⟩ := shape_large u hu
  have size : Fintype.card (Join.Points (Fin 4) Y) = 16*u-7 := by
    simp only [Join.Points, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hy]
    omega
  apply of_hadamard g h (by omega)
  · omega
  · rw [size, hc]
    ring

theorem parameters (hu : 4 ≤ u) : 4 ≤ u*(16*u-7)+1 ∧ u*(16*u-7)+1 ≠ 6 := by
  have b : 4 * 57 ≤ u*(16*u-7) := Nat.mul_le_mul hu (by omega)
  omega

theorem modulo (h3 : u % 3 = 2) : (4*(u*(16*u-7)+1)-3)%9 = 3 := by
  obtain ⟨t,ht⟩ : ∃ t, u = 3*t+2 := ⟨u/3, by omega⟩
  rw [ht, show 16*(3*t+2)-7 = 48*t+25 by omega,
    show 4*((3*t+2)*(48*t+25)+1) = 9*(64*t*t+76*t+22)+6 by ring]
  omega

end Tile

/-- A family from four-regular signed tiles, for arbitrary Hadamard orders
h = 4u at least 16. -/
theorem tile_exact {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 4 ≤ u) (hc : Fintype.card X = 4*u) :
    let n := u*(16*u-7)+1
    IsBookRamsey (n-2) n (4*n-3) := by
  obtain ⟨hn,he⟩ := Tile.parameters hu
  exact ⟨gap_two_upper _ (by omega) he, (Tile.lower h hu hc).1⟩

/-- When u ≡ 2 modulo 3, the second ordinary Ramsey number is exact too. -/
theorem tile_bipartite {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 4 ≤ u) (hc : Fintype.card X = 4*u)
    (h3 : u % 3 = 2) :
    let n := u*(16*u-7)+1
    KTwo.IsRamsey n (4*n-3) :=
  ⟨KTwo.mod_three_upper _ (Tile.parameters hu).1 (Or.inl (Tile.modulo h3)),
    (Tile.lower h hu hc).2⟩

/-- A Paley specialization. The additional divisibility condition is used
only for the complete bipartite graph. -/
theorem tile_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (h4 : p^e % 4 = 3) (hl : 15 ≤ p^e) :
    let q := p^e
    let n := (q+1)/4 * (4*q-3) + 1
    IsBookRamsey (n-2) n (4*n-3) ∧ (q % 3 = 1 → KTwo.IsRamsey n (4*n-3)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have g := Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact h4)
  have hu : 4 ≤ (p^e+1)/4 := by omega
  have hc : Fintype.card (Option (GaloisField p e)) = 4*((p^e+1)/4) := by
    rw [Fintype.card_option, card]
    omega
  dsimp only
  rw [show 4*p^e-3 = 16*((p^e+1)/4)-7 by omega]
  exact ⟨tile_exact g hu hc, fun h3 => tile_bipartite g hu hc (by omega)⟩

/-- Odd powers of primes congruent to 19 modulo 24 make this a
simultaneous unbounded sequence of even values. -/
theorem tile_joint_odd_powers (p j : ℕ) (hp : p.Prime) (hr : p%24 = 19) :
    let q := p^(2*j+1)
    let n := (q+1)/4 * (4*q-3) + 1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := p^(2*j+1)
  let n := (q+1)/4 * (4*q-3) + 1
  have eq : q % 24 = 19 := by
    have sq : p^2 % 24 = 1 := by
      rw [pow_two, Nat.mul_mod, hr]
    unfold q
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod (p^2), sq, one_pow, hr]
    decide
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+1) (Nat.lt_pow_self hp.one_lt)
  have ge : 15 ≤ q := by omega
  have lo : 4*q-3 ≤ (q+1)/4 * (4*q-3) := by
    simpa using Nat.mul_le_mul_right (4*q-3) (show 1 ≤ (q+1)/4 by omega)
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show (q+1)/4 % 2 = 1 by omega,
      show (4*q-3) % 2 = 1 by omega]
  obtain ⟨hb,hk⟩ := tile_prime_power p (2*j+1) hp (by omega)
    (by change q % 4 = 3; omega) ge
  exact ⟨show j < n by unfold n; omega, ev, hb, hk (by change q % 3 = 1; omega)⟩

theorem value_364_366 : IsBookRamsey 364 366 1461 :=
  (tile_prime_power 19 1 (by decide) (by decide) (by decide) (by decide)).1

theorem KTwo.value_366 : KTwo.IsRamsey 366 1461 :=
  (tile_prime_power 19 1 (by decide) (by decide) (by decide) (by decide)).2 (by decide)

theorem value_734_736 : IsBookRamsey 734 736 2941 :=
  (tile_prime_power 3 3 (by decide) (by decide) (by decide) (by decide)).1

theorem value_1858_1860 : IsBookRamsey 1858 1860 7437 :=
  (tile_prime_power 43 1 (by decide) (by decide) (by decide) (by decide)).1

theorem KTwo.value_1860 : KTwo.IsRamsey 1860 7437 :=
  (tile_prime_power 43 1 (by decide) (by decide) (by decide) (by decide)).2 (by decide)

end Book

/-!
# Projective planes and conference matrices

Over a finite field of order r ≡ 1 modulo 4, the projective lines
partition all unordered pairs of distinct points. A bordered Paley
matrix gives every such line a signed graph of degree r. This produces
a decomposition on r²+r+1 points to which the general lift applies.
-/

namespace Book.Tile.Plane

section Geometry

variable {F : Type}

/-- One point at vertical infinity, one for each finite slope, and F². -/
abbrev Point (F : Type) := Option (F × Option F)

/-- The line at infinity, vertical lines, and nonvertical lines. -/
abbrev Line (F : Type) := Option (Option F × F)

variable [Field F]

def through : Point F → Line F → Prop
  | none, none => True
  | none, some (none, _) => True
  | none, some (some _, _) => False
  | some (_, none), none => True
  | some (_, none), some (none, _) => False
  | some (m, none), some (some k, _) => m = k
  | some (_, some _), none => False
  | some (x, some _), some (none, b) => x = b
  | some (x, some y), some (some m, b) => y = m*x+b

def param : Line F → Option F → Point F
  | none, none => none
  | none, some m => some (m,none)
  | some (none,_), none => none
  | some (none,b), some y => some (b,some y)
  | some (some m,_), none => some (m,none)
  | some (some m,b), some x => some (x,some (m*x+b))

def points (L : Line F) : Option F ↪ Point F where
  toFun := param L
  inj' := by
    rcases L with (_|⟨(_|m),b⟩) <;>
      rintro (_|x) (_|y) h <;> simp_all [param]

theorem incidence (p : Point F) (L : Line F) :
    through p L ↔ p ∈ Set.range (points L) := by
  change through p L ↔ ∃ z, param L z = p
  rcases p with (_|⟨x,(_|y)⟩) <;> rcases L with (_|⟨(_|m),b⟩) <;>
    simp [through, Option.exists, param, eq_comm]

private theorem uniq_finite (x y u v : F) (ne : some (x,some y) ≠ some (u,some v)) :
    ∃! L, through (some (x,some y)) L ∧ through (some (u,some v)) L := by
  by_cases e : x = u
  · subst u
    refine ⟨some (none,x), by simp [through], ?_⟩
    rintro (_|⟨(_|m),b⟩) h
    · simp [through] at h
    · simp [through] at h
      rw [h]
    · have eq : y = v := h.1.trans h.2.symm
      exact (ne (by rw [eq])).elim
  · let m := (y-v)/(x-u)
    have hm : m*(x-u) = y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    refine ⟨some (some m, y-m*x), ?_, ?_⟩
    · simp only [through]
      constructor
      · ring
      · linear_combination hm
    · rintro (_|⟨(_|k),b⟩) h
      · simp [through] at h
      · exact (e (h.1.trans h.2.symm)).elim
      · simp only [through] at h
        have kh : k = m := by
          apply mul_right_cancel₀ (sub_ne_zero.mpr e)
          rw [hm, h.1, h.2]
          ring
        subst k
        congr 2
        rw [h.1]
        ring

private theorem uniq_ideal (m x y : F) :
    ∃! L, through (some (m,none)) L ∧ through (some (x,some y)) L := by
  refine ⟨some (some m, y-m*x), ?_, ?_⟩
  · simp [through]
  · rintro (_|⟨(_|k),b⟩) h
    · simp [through] at h
    · simp [through] at h
    · simp only [through] at h
      rw [h.1, h.2]
      simp

private theorem uniq_vertical (x y : F) :
    ∃! L, through none L ∧ through (some (x,some y)) L := by
  refine ⟨some (none,x), by simp [through], ?_⟩
  rintro (_|⟨(_|m),b⟩) h <;> simp_all [through]

private theorem uniq_infinity (x : F) :
    ∃! L, through none L ∧ through (some (x,none)) L := by
  refine ⟨none, by simp [through], ?_⟩
  rintro (_|⟨(_|m),b⟩) h <;> simp_all [through]

/-- Uniqueness in the affine chart and at infinity. -/
theorem line_unique (p q : Point F) (ne : p ≠ q) :
    ∃! L, through p L ∧ through q L := by
  rcases p with (_|⟨x,(_|y)⟩) <;> rcases q with (_|⟨u,(_|v)⟩)
  · exact (ne rfl).elim
  · exact uniq_infinity u
  · exact uniq_vertical u v
  · simpa only [and_comm] using uniq_infinity x
  · refine ⟨none, by simp [through], ?_⟩
    rintro (_|⟨(_|m),b⟩) h
    · rfl
    · simp [through] at h
    · have e : x = u := h.1.trans h.2.symm
      exact (ne (by rw [e])).elim
  · exact uniq_ideal x u v
  · simpa only [and_comm] using uniq_vertical x y
  · simpa only [and_comm] using uniq_ideal u x y
  · exact uniq_finite x y u v ne

end Geometry

section Tiles

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Border the Paley core with a zero diagonal and a row and column of ones. -/
noncomputable def bordered : Option F → Option F → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some x, some y => paley x y

theorem border_sign (hr : Fintype.card F % 4 = 1) (x y : Option F) (h : x ≠ y) :
    Sign (bordered x y) := by
  rcases x with (_|x) <;> rcases y with (_|y)
  · exact (h rfl).elim
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact (paley_conference hr).valid.2 x y (fun e => h (congrArg some e))

theorem border_good (hr : Fintype.card F % 4 = 1) :
    Good (Fintype.card F) (bordered (F := F)) := by
  have core := paley_conference hr
  have diag : ∀ x : Option F, bordered x x = 0 := by
    rintro (_|x)
    · rfl
    · exact core.diag x
  refine ⟨?_, ?_, diag, ?_, ?_⟩
  · rintro (_|x) (_|y)
    · rfl
    · rfl
    · rfl
    · exact core.valid.1 x y
  · intro x y ne
    exact border_sign hr x y (by rintro rfl; exact ne (diag _))
  · rintro (_|x) (_|y) h
    · exact (h rfl).elim
    · simp [dot, Fintype.sum_option, bordered]
      exact core.balanced y
    · simp [dot, Fintype.sum_option, bordered]
      exact core.balanced x
    · have xy : x ≠ y := fun e => h (congrArg some e)
      have eq : (∑ z, paley x z * paley y z) = -1 := core.corr x y xy
      simp [dot, Fintype.sum_option, bordered, eq]
  · intro x
    right
    have term (z : Option F) : bordered x z * bordered x z =
        1 - (if x = z then 1 else 0) := by
      by_cases e : x = z
      · subst z
        simp [diag]
      · rcases border_sign hr x z e with s | s <;> simp [s, e]
    unfold dot
    simp_rw [term]
    simp [Finset.sum_sub_distrib]

noncomputable def piece (L : Line F) : Point F → Point F → ℤ :=
  push (points L) bordered

theorem tiling (hr : Fintype.card F % 4 = 1) : Tiling (Fintype.card F) (piece (F := F)) := by
  refine ⟨Fintype.card_pos, fun L => (border_good hr).push (points L), ?_⟩
  intro p q ne
  have support (L : Line F) : piece L p q ≠ 0 ↔ through p L ∧ through q L := by
    rw [incidence, incidence]
    constructor
    · intro hn
      obtain ⟨x,y,hx,hy,_⟩ := push_ne hn
      exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
      rw [piece, push_apply]
      rcases border_sign hr x y (fun e => ne (congrArg (points L) e)) with s | s <;> simp [s]
  simp_rw [support]
  exact line_unique p q ne

end Tiles

/-- A signed r-regular edge decomposition of a complete graph of order t. -/
def Possible (r t : ℕ) : Prop :=
  ∃ (T C : Type) (_ : Fintype T) (_ : Fintype C) (W : C → T → T → ℤ),
    Fintype.card T = t ∧ Tiling r W

theorem seed (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hc : p^e % 4 = 1) :
    Possible (p^e) ((p^e+1)*p^e+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  let _ : Fintype F := Fintype.ofFinite _
  have card : Fintype.card F = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  refine ⟨Point F, Line F, inferInstance, inferInstance, piece, ?_, ?_⟩
  · simp only [Point, Fintype.card_option, Fintype.card_prod, card]
    ring
  · rw [← card]
    exact tiling (by rwa [card])

/-- The order grows linearly with k when the required bipartite
decomposition is available. -/
def Repeats (r : ℕ) : Prop := ∀ k, 0 < k → Possible r (((r+1)*k)*r+1)

theorem repeat_seed {r : ℕ} (s : Possible r ((r+1)*r+1))
    {I E : Type} [Fintype I] [Fintype E] {V : E → Bool × I → Bool × I → ℤ}
    (g : Join.Bridge r V) {a : ℕ} (ha : a * Fintype.card I = (r+1)*r) :
    Repeats r := by
  obtain ⟨T,C,_,_,W,ht,h⟩ := s
  let e : T ≃ Join.Points I (Fin a) :=
    Fintype.equivOfCardEq (by simp [Join.Points, ht, ha])
  have shape : Join.Shape r I a :=
    ⟨Fin a, C, inferInstance, inferInstance, _, Fintype.card_fin _, h.transport e⟩
  intro k hk
  obtain ⟨X,D,_,_,B,hx,hb⟩ := shape.scale g k hk
  refine ⟨Join.Points I X, D, inferInstance, inferInstance, B, ?_, hb⟩
  simp only [Join.Points, Fintype.card_option, Fintype.card_prod, hx]
  rw [mul_right_comm a, ha, mul_right_comm (r+1)]

/-- A bridge with two sides of size 2r is enough. -/
theorem double_bridge {r : ℕ} (h : Possible r ((r+1)*r+1)) (hc : r%4 = 1)
    {I E : Type} [Fintype I] [Fintype E] {V : E → Bool × I → Bool × I → ℤ}
    (g : Join.Bridge r V) (size : Fintype.card I = 2*r) : Repeats r := by
  apply repeat_seed h g (a := (r+1)/2)
  rw [size, ← mul_assoc, show ((r+1)/2)*2 = r+1 by omega]

/-- Use the regular witness for both book and complete bipartite lower
bounds. The ordinary book upper bound always applies in this range. -/
theorem Possible.lift {r t : ℕ} (s : Possible r t) {X : Type} [Fintype X]
    {H : X → X → ℤ} (h : Design.Hadamard H) {u : ℕ} (hu : 0 < u)
    (hc : Fintype.card X = 4*u) (ht : t = (4*u-2)*r+1) (hl : 6 ≤ t) :
    let n := u*t+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  obtain ⟨T,C,_,_,W,hw,g⟩ := s
  have ge : 6 ≤ u*t := by
    simpa using Nat.mul_le_mul hu hl
  obtain ⟨books,bip⟩ := of_hadamard g h (by omega) (by rw [hw, hc, ht]) (n := u*t+1)
    (by rw [hw, hc]; ring)
  exact ⟨⟨gap_two_upper _ (by omega) (by omega), books⟩,
    fun mod9 => ⟨KTwo.mod_three_upper _ (by omega) mod9, bip⟩⟩

theorem field_lift {r : ℕ} (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (hr : 3 ≤ r) (s : Possible r ((p^e-1)*r+1)) :
    let n := (p^e+1)/4*((p^e-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have h := Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq)
  have ht : 2*3 ≤ (p^e-1)*r := Nat.mul_le_mul (by omega) hr
  exact s.lift h (u := (p^e+1)/4) (by omega) (by rw [Fintype.card_option, card]; omega)
    (by rw [show 4*((p^e+1)/4)-2 = p^e-1 by omega]) (by omega)

end Book.Tile.Plane

namespace Book

/-- A pair of prime powers r and q = r+2 with r ≡ 1 modulo 4 gives
a construction on (q+1)(r²+r+1) vertices. -/
theorem plane_pair (p e a b : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (ha : a.Prime) (hb : b ≠ 0) (hr : a^b%4 = 1) (eq : p^e = a^b+2) :
    let r := a^b
    let n := (p^e+1)/4*((r+1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have hs : 1 < a^b := one_lt_pow₀ ha.one_lt hb
  have sub : p^e-1 = a^b+1 := by omega
  have seed := Tile.Plane.seed a b ha hb hr
  rw [← sub] at seed
  have g := Tile.Plane.field_lift p e hp he (by omega) (by omega) seed
  rw [sub] at g
  exact g

theorem value_272_274 : IsBookRamsey 272 274 1093 :=
  (plane_pair 11 1 3 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).1

end Book

/-!
# Bipartite decompositions from two pairs of ternary sequences

Each pair has total weight r and complementary periodic autocorrelations.
A standard two-circulant array produces a weighing matrix of order 2r
and weight r. The two arrays have disjoint supports covering the square,
so their bipartite graphs supply the bridge in Book.TileJoin.
-/

namespace Book.Tile.Plane

open Finset

/-- Exactly one entry is a sign, and the other is zero. -/
def Split (p q : ℤ) : Prop := (Sign p ∧ q = 0) ∨ (p = 0 ∧ Sign q)

theorem Split.neg {p q : ℤ} (h : Split p q) : Split (-p) (-q) := by
  unfold Split Sign at *
  omega

theorem Split.sign {f : Bool → ℤ} (h : Split (f false) (f true)) (e : Bool)
    (ne : f e ≠ 0) : Sign (f e) := by
  unfold Split Sign at *
  cases e <;> omega

theorem Split.unique {f : Bool → ℤ} (h : Split (f false) (f true)) :
    ∃! e, f e ≠ 0 := by
  unfold Split Sign at h
  rcases h with ⟨s,z⟩ | ⟨z,s⟩
  · refine ⟨false, by omega, ?_⟩
    rintro (_|_) hn
    · rfl
    · exact (hn z).elim
  · refine ⟨true, by omega, ?_⟩
    rintro (_|_) hn
    · exact (hn z).elim
    · rfl

variable {G : Type} [AddCommGroup G]

/-- The off-diagonal blocks of this weighing matrix are transposes. -/
def weigh (a b : G → ℤ) : Bool × G → Bool × G → ℤ
  | (false,x), (false,y) => a (y-x)
  | (false,x), (true,y) => b (y-x)
  | (true,x), (false,y) => b (x-y)
  | (true,x), (true,y) => -a (x-y)

def bip (a b : G → ℤ) : Bool × (Bool × G) → Bool × (Bool × G) → ℤ
  | (false,i), (true,j) => weigh a b i j
  | (true,i), (false,j) => weigh a b j i
  | _, _ => 0

variable [DecidableEq G] [Fintype G] {a b : G → ℤ}

/-- Complementarity is tested on the indexing group only. -/
def Complementary (a b : G → ℤ) : Prop :=
  ∀ d, (∑ z, (a z * a (z+d) + b z * b (z+d))) =
    if d = 0 then (Fintype.card G : ℤ) else 0

theorem Complementary.rev (h : Complementary a b) :
    Complementary (fun z => a (-z)) b := by
  intro d
  have eq : (∑ z, a (-z) * a (-(z+d))) = ∑ z, a z * a (z+d) := by
    rw [← (Equiv.subLeft (-d)).sum_comp (fun z => a z * a (z+d))]
    apply sum_congr rfl
    intro z _
    change _ = a (-d-z) * a (-d-z+d)
    rw [show -d-z = -(z+d) by abel, show -(z+d)+d = -z by abel, mul_comm]
  simpa only [sum_add_distrib, eq] using h d

omit [DecidableEq G] in
private theorem mixed (a b : G → ℤ) (x y : G) :
    dot (weigh a b) (false,x) (true,y) = 0 := by
  unfold dot
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [weigh, mul_neg, sum_neg_distrib]
  rw [← (Equiv.subLeft (x+y)).sum_comp (fun z => a (z-x) * b (y-z))]
  simp only [Equiv.subLeft_apply, show ∀ z, x+y-z-x = y-z by intro z; abel,
    show ∀ z, y-(x+y-z) = z-x by intro z; abel]
  rw [show (∑ z, a (y-z) * b (z-x)) = ∑ z, b (z-x) * a (y-z) from
    sum_congr rfl fun _ _ => mul_comm _ _, neg_add_cancel]

theorem Complementary.gram (h : Complementary a b) (i j : Bool × G) :
    dot (weigh a b) i j = if i = j then (Fintype.card G : ℤ) else 0 := by
  rcases i with ⟨(_|_),x⟩ <;> rcases j with ⟨(_|_),y⟩
  · have eq := h (x-y)
    rw [← (Equiv.subRight x).sum_comp (fun z => a z * a (z+(x-y)) + b z * b (z+(x-y)))] at eq
    rw [dot, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simpa only [weigh, Prod.mk.injEq, true_and, Equiv.subRight_apply,
      show ∀ z, z-x+(x-y) = z-y by intro z; abel,
      sum_add_distrib, sub_eq_zero, eq_self_iff_true] using eq
  · simpa using mixed a b x y
  · rw [show dot (weigh a b) (true,x) (false,y) = dot (weigh a b) (false,y) (true,x) from
      sum_congr rfl fun _ _ => mul_comm _ _]
    simpa using mixed a b y x
  · have eq := h (y-x)
    rw [← (Equiv.subLeft x).sum_comp (fun z => a z * a (z+(y-x)) + b z * b (z+(y-x)))] at eq
    rw [dot, Fintype.sum_prod_type, Fintype.sum_bool]
    simpa only [weigh, Prod.mk.injEq, true_and, Equiv.subLeft_apply, neg_mul_neg,
      show ∀ z, x-z+(y-x) = y-z by intro z; abel,
      sum_add_distrib, sub_eq_zero, eq_self_iff_true, eq_comm (a := y) (b := x)] using eq

omit [DecidableEq G] [Fintype G] in
private theorem transpose (a b : G → ℤ) (i j : Bool × G) :
    weigh a b j i = weigh (fun z => a (-z)) b i j := by
  rcases i with ⟨(_|_),x⟩ <;> rcases j with ⟨(_|_),y⟩ <;> simp [weigh]

theorem Complementary.columns (h : Complementary a b) (i j : Bool × G) :
    (∑ z, weigh a b z i * weigh a b z j) =
      if i = j then (Fintype.card G : ℤ) else 0 := by
  simp_rw [fun z => transpose a b i z, fun z => transpose a b j z]
  exact h.rev.gram i j

theorem Complementary.bip_dot (h : Complementary a b) (i j : Bool × (Bool × G)) :
    dot (bip a b) i j = if i = j then (Fintype.card G : ℤ) else 0 := by
  rcases i with ⟨(_|_),x⟩ <;> rcases j with ⟨(_|_),y⟩
  · simpa [dot, bip, Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool × G)] using h.gram x y
  · simp [dot, bip, Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool × G)]
  · simp [dot, bip, Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool × G)]
  · simpa [dot, bip, Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool × G)] using h.columns x y

variable {A B : Bool → G → ℤ}

theorem bridge (ha : ∀ z, Split (A false z) (A true z))
    (hb : ∀ z, Split (B false z) (B true z))
    (hc : ∀ e, Complementary (A e) (B e)) :
    Join.Bridge (Fintype.card G) (fun e => bip (A e) (B e)) := by
  have hs : ∀ i j, Split (weigh (A false) (B false) i j) (weigh (A true) (B true) i j) := by
    rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
    · exact ha _
    · exact hb _
    · exact hb _
    · exact (ha _).neg
  constructor
  · intro e
    have ok (i j : Bool × G) (ne : weigh (A e) (B e) i j ≠ 0) :
        Sign (weigh (A e) (B e) i j) :=
      Split.sign (f := fun d => weigh (A d) (B d) i j) (hs i j) e ne
    constructor
    · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ <;> rfl
    · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ hn
      · exact (hn rfl).elim
      · exact ok x y hn
      · exact ok y x hn
      · exact (hn rfl).elim
    · rintro ⟨(_|_),x⟩ <;> rfl
    · intro i j ne
      rw [(hc e).bip_dot, ite_eq_right ne]
    · intro i
      right
      rw [(hc e).bip_dot, ite_eq_left rfl]
  · rintro e ⟨(_|_),x⟩ ⟨(_|_),y⟩ q <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
      bip]
  · intro i j
    exact Split.unique (f := fun d => weigh (A d) (B d) i j) (hs i j)

theorem repeats_of_pairs {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (hr : p^e % 4 = 1)
    (hg : Fintype.card G = p^e)
    (ha : ∀ z, Split (A false z) (A true z))
    (hb : ∀ z, Split (B false z) (B true z))
    (hc : ∀ d, Complementary (A d) (B d)) : Repeats (p^e) := by
  have g := bridge ha hb hc
  rw [hg] at g
  exact double_bridge (seed p e hp he hr) hr g (by simp [hg])

end Book.Tile.Plane

/-!
# Families from repeated projective planes

Weights 5, 9 and 13 allow a projective-plane seed and a complementary
pair of bipartite tiles. At each of these weights r one may use any
positive multiple of r+1 for the number h−2 of incident tiles, provided
that a Hadamard matrix of order h exists. Odd powers of a suitable prime
give simultaneous unbounded sequences of even book and K₂,ₙ parameters.
-/

namespace Book.Tile.Plane

/-- Existence of a signed decomposition of K_(2r,2r) into tiles of weight r. -/
def Bridge2 (r : ℕ) : Prop :=
  ∃ (I E : Type) (_ : Fintype I) (_ : Fintype E) (V : E → Bool × I → Bool × I → ℤ),
    Fintype.card I = 2*r ∧ Join.Bridge r V

theorem Bridge2.of_pairs {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Bool → G → ℤ} {r : ℕ} (hg : Fintype.card G = r)
    (ha : ∀ z, Split (A false z) (A true z))
    (hb : ∀ z, Split (B false z) (B true z))
    (hc : ∀ d, Complementary (A d) (B d)) : Bridge2 r := by
  have g := bridge ha hb hc
  rw [hg] at g
  exact ⟨Bool × G, Bool, inferInstance, inferInstance, _, by simp [hg], g⟩

theorem Bridge2.repeats {r : ℕ} (b : Bridge2 r) (h : Possible r ((r+1)*r+1))
    (hr : r%4 = 1) : Repeats r := by
  obtain ⟨_,_,_,_,_,size,g⟩ := b
  exact double_bridge h hr g size

private def x5 (e : Bool) (z : ZMod 5) : ℤ :=
  if e then ([0,0,-1,1,1] : List ℤ).getD z.val 0
  else ([-1,-1,0,0,0] : List ℤ).getD z.val 0

private def y5 (e : Bool) (z : ZMod 5) : ℤ :=
  if e then ([0,1,0,1,0] : List ℤ).getD z.val 0
  else ([-1,0,-1,0,1] : List ℤ).getD z.val 0

theorem bridge5 : Bridge2 5 := by
  refine Bridge2.of_pairs (A := x5) (B := y5)
    (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem repeat5 : Repeats 5 :=
  bridge5.repeats (seed 5 1 (by decide) (by decide) (by decide)) (by decide)

private def x9 (e : Bool) (z : ZMod 3 × ZMod 3) : ℤ :=
  if e then ([0,1,1,-1,0,0,-1,0,0] : List ℤ).getD (3*z.1.val+z.2.val) 0
  else ([-1,0,0,0,1,1,0,1,1] : List ℤ).getD (3*z.1.val+z.2.val) 0

private def y9 (e : Bool) (z : ZMod 3 × ZMod 3) : ℤ :=
  if e then ([0,1,0,1,-1,1,0,1,0] : List ℤ).getD (3*z.1.val+z.2.val) 0
  else ([1,0,-1,0,0,0,-1,0,1] : List ℤ).getD (3*z.1.val+z.2.val) 0

theorem bridge9 : Bridge2 9 := by
  refine Bridge2.of_pairs (A := x9) (B := y9)
    (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem repeat9 : Repeats 9 :=
  bridge9.repeats (seed 3 2 (by decide) (by decide) (by decide)) (by decide)

private def x13 (e : Bool) (z : ZMod 13) : ℤ :=
  if e then ([0,0,0,-1,0,1,1,-1,1,-1,-1,0,-1] : List ℤ).getD z.val 0
  else ([1,1,1,0,-1,0,0,0,0,0,0,1,0] : List ℤ).getD z.val 0

private def y13 (e : Bool) (z : ZMod 13) : ℤ :=
  if e then ([0,0,0,0,-1,0,0,0,-1,-1,-1,1,0] : List ℤ).getD z.val 0
  else ([1,1,1,-1,0,1,-1,1,0,0,0,0,-1] : List ℤ).getD z.val 0

theorem bridge13 : Bridge2 13 := by
  refine Bridge2.of_pairs (A := x13) (B := y13)
    (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem repeat13 : Repeats 13 :=
  bridge13.repeats (seed 13 1 (by decide) (by decide) (by decide)) (by decide)

theorem Repeats.to_field {r : ℕ} (h : Repeats r) (hr : 3 ≤ r)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3)
    (ha : p^e%(r+1) = 1) :
    let n := (p^e+1)/4*((p^e-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have div := Nat.mod_add_div (p^e) (r+1)
  rw [ha] at div
  have pos : 0 < p^e/(r+1) := by
    by_contra! eq
    rw [Nat.eq_zero_of_le_zero eq, mul_zero] at div
    omega
  have s := h _ pos
  rw [show (r+1)*(p^e/(r+1)) = p^e-1 by omega] at s
  exact field_lift p e hp he hq hr s

theorem Repeats.joint {r : ℕ} (h : Repeats r) (hr : 3 ≤ r)
    (p j : ℕ) (hp : p.Prime) (h8 : p%8 = 3) (h9 : p%9 = 1) (ha : p%(r+1) = 1) :
    let q := p^(2*j+1)
    let n := (q+1)/4*((q-1)*r+1)+1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := p^(2*j+1)
  let n := (q+1)/4*((q-1)*r+1)+1
  have q8 : q%8 = 3 := by
    have sq : p^2 % 8 = 1 := by
      rw [pow_two, Nat.mul_mod, h8]
    unfold q
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod (p^2), sq, one_pow, h8]
    decide
  have q9 : q%9 = 1 := by
    unfold q
    rw [Nat.pow_mod, h9, one_pow]
    decide
  have qr : q%(r+1) = 1 := by
    unfold q
    rw [Nat.pow_mod, ha, one_pow, Nat.mod_eq_of_lt (by omega)]
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+1) (Nat.lt_pow_self hp.one_lt)
  have lo : q-1 ≤ (q-1)*r := by
    simpa using Nat.mul_le_mul_left (q-1) (show 1 ≤ r by omega)
  have ge : (q-1)*r+1 ≤ (q+1)/4*((q-1)*r+1) := by
    simpa using Nat.mul_le_mul_right ((q-1)*r+1) (show 1 ≤ (q+1)/4 by omega)
  have odd : ((q-1)*r+1)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show (q-1)%2 = 0 by omega, zero_mul]
    decide
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show ((q+1)/4)%2 = 1 by omega, odd]
  have mod9 : (4*n-3)%9 = 3 := by
    have shape : 4*n-3 = (q+1)*((q-1)*r+1)+1 := by
      unfold n
      rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
      omega
    have l : ((q-1)*r+1)%9 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, show (q-1)%9 = 0 by omega, zero_mul]
      decide
    rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 2 by omega, l]
  obtain ⟨hb,hk⟩ := h.to_field hr p (2*j+1) hp (by omega)
    (by change q%4 = 3; omega) qr
  exact ⟨show j < n by unfold n; omega, ev, hb, hk (Or.inl mod9)⟩

theorem chosen {r : ℕ} (hr : r = 5 ∨ r = 9 ∨ r = 13) : Repeats r := by
  rcases hr with rfl | rfl | rfl
  · exact repeat5
  · exact repeat9
  · exact repeat13

end Book.Tile.Plane

namespace Book

/-- Repeating the seed planes works whenever r+1 divides q−1. -/
theorem plane_prime_power (r p e : ℕ) (hr : r = 5 ∨ r = 9 ∨ r = 13)
    (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3) (ha : p^e%(r+1) = 1) :
    let q := p^e
    let n := (q+1)/4*((q-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) :=
  (Tile.Plane.chosen hr).to_field (by omega) p e hp he hq ha

/-- Three choices of (r,p) are (5,19), (9,811) and (13,379). -/
theorem plane_joint_odd_powers (r p j : ℕ) (hr : r = 5 ∨ r = 9 ∨ r = 13)
    (hp : p.Prime) (h8 : p%8 = 3) (h9 : p%9 = 1) (ha : p%(r+1) = 1) :
    let q := p^(2*j+1)
    let n := (q+1)/4*((q-1)*r+1)+1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) :=
  (Tile.Plane.chosen hr).joint (by omega) p j hp h8 h9 ha

/-- These hypotheses can be discharged for each of the three weights. -/
theorem plane_unbounded (r : ℕ) (hr : r = 5 ∨ r = 9 ∨ r = 13) (j : ℕ) :
    ∃ n, j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
      ∃ p : ℕ, p.Prime ∧ n = (p^(2*j+1)+1)/4*((p^(2*j+1)-1)*r+1)+1 := by
  obtain ⟨p,hp,h8,h9,ha⟩ : ∃ p : ℕ, p.Prime ∧ p%8 = 3 ∧ p%9 = 1 ∧ p%(r+1) = 1 := by
    rcases hr with rfl | rfl | rfl
    · exact ⟨19, by decide⟩
    · exact ⟨811, by decide +kernel⟩
    · exact ⟨379, by decide +kernel⟩
  obtain ⟨ge,ev,hb,hk⟩ := plane_joint_odd_powers r p j hr hp h8 h9 ha
  exact ⟨_, ge, ev, hb, hk, p, hp, rfl⟩

theorem value_454_456 : IsBookRamsey 454 456 1821 :=
  (plane_prime_power 5 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1

theorem KTwo.value_456 : KTwo.IsRamsey 456 1821 :=
  (plane_prime_power 5 19 1 (by decide) (by decide) (by decide) (by decide)
    (by decide)).2 (by decide)

theorem value_6016_6018 : IsBookRamsey 6016 6018 24069 :=
  (plane_prime_power 13 43 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1

theorem KTwo.value_6018 : KTwo.IsRamsey 6018 24069 :=
  (plane_prime_power 13 43 1 (by decide) (by decide) (by decide) (by decide)
    (by decide)).2 (by decide)

end Book

/-!
# The bipartite host K_{N,N}

Unlike Book.KTwo.Forces, both parts now have N vertices. A colouring is
an arbitrary N by N array. The row and column sets are separate copies
of the index set, so equal indices on opposite sides cause no collision.
Both orientations of K₂,ₙ are allowed.
-/

namespace Book.Bip
open Finset

variable {V W : Type} {n N : ℕ}

def tr {R : Type} (A : V → V → R) (i j : V) : R := A j i

def TwoRows (c : V → V → Bool) (t : Bool) (n : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ ∃ f : Fin n ↪ V, ∀ i, c x (f i) = t ∧ c y (f i) = t

def Contains (c : V → V → Bool) (t : Bool) (n : ℕ) : Prop :=
  TwoRows c t n ∨ TwoRows (tr c) t n

def Forces (N n : ℕ) : Prop :=
  ∀ c : Fin N → Fin N → Bool, Contains c false n ∨ Contains c true n

def IsRamsey (n N : ℕ) : Prop :=
  Forces N n ∧ ∀ m, m < N → ¬ Forces m n

theorem TwoRows.map {c : W → W → Bool} {t : Bool}
    (e : V ↪ W) (h : TwoRows (fun i j => c (e i) (e j)) t n) : TwoRows c t n := by
  obtain ⟨x,y,ne,f,hf⟩ := h
  exact ⟨e x,e y,e.injective.ne ne,f.trans e,hf⟩

theorem Contains.map {c : W → W → Bool} {t : Bool}
    (e : V ↪ W) (h : Contains (fun i j => c (e i) (e j)) t n) : Contains c t n :=
  h.imp (TwoRows.map (c := c) e) (TwoRows.map (c := tr c) e)

variable [Fintype V]

def common (A : V → V → ℤ) (t : ℤ) (i j : V) : Finset V :=
  univ.filter fun k => A i k = t ∧ A j k = t

theorem two_iff {A : V → V → ℤ} {c : V → V → Bool}
    (rep : ∀ i j, A i j = val (c i j)) (t : Bool) (n : ℕ) :
    TwoRows c t n ↔ ∃ i j, i ≠ j ∧ n ≤ (common A (val t) i j).card := by
  have eqv (i j : V) : A i j = val t ↔ c i j = t := by
    rw [rep]
    cases c i j <;> cases t <;> decide
  constructor
  · rintro ⟨i,j,ne,f,h⟩
    refine ⟨i,j,ne,?_⟩
    have hle := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin n)))
      (t := common A (val t) i j) f (fun k _ => mem_filter.mpr
        ⟨mem_univ _,(eqv i _).mpr (h k).1,(eqv j _).mpr (h k).2⟩) f.injective.injOn
    simpa using hle
  · rintro ⟨i,j,ne,hn⟩
    obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin n) (s := common A (val t) i j) (by simpa)
    refine ⟨i,j,ne,f,fun k => ?_⟩
    obtain ⟨_,a,b⟩ := mem_filter.mp (hf ⟨k,rfl⟩)
    exact ⟨(eqv _ _).mp a,(eqv _ _).mp b⟩

def Full (A : V → V → ℤ) : Prop := ∀ i j, Sign (A i j)

variable {A : V → V → ℤ}

omit [Fintype V] in
theorem Full.transpose (h : Full A) : Full (tr A) := fun i j => h j i

theorem Full.four (h : Full A) {t : ℤ} (ht : Sign t) (i j : V) :
    4 * ((common A t i j).card : ℤ) =
      Fintype.card V + dot A i j + t * (row A i + row A j) := by
  have step (k : V) :
      (if A i k = t ∧ A j k = t then (4 : ℤ) else 0) =
        1 + A i k * A j k + t * (A i k + A j k) := by
    rcases ht with rfl|rfl <;> rcases h i k with a|a <;>
      rcases h j k with b|b <;> norm_num [a,b]
  have r := sum_congr (s₁ := univ) rfl (fun k _ => step k)
  rw [← sum_filter] at r
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at r
  unfold common row dot
  rw [mul_comm]
  exact r

theorem Full.parity (h : Full A) (i : V) :
    row A i % 2 = (Fintype.card V:ℤ) % 2 := by
  have step (k : V) : 2*(if A i k = 1 then (1:ℤ) else 0) = A i k + 1 := by
    rcases h i k with a|a <;> norm_num [a]
  have r := sum_congr (s₁ := univ) rfl (fun k _ => step k)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at r
  unfold row
  omega

theorem Full.diag (h : Full A) (i : V) : dot A i i = Fintype.card V := by
  have f (k : V) : A i k * A i k = 1 := by
    rcases h i k with a|a <;> norm_num [a]
  simp [dot,f]

theorem dot_row (A : V → V → ℤ) (i : V) :
    (∑ j, dot A i j) = ∑ k, A i k * row (tr A) k := by
  unfold dot
  rw [sum_comm]
  simp only [← mul_sum,row,tr]

theorem dot_sum (A : V → V → ℤ) :
    ∑ i, ∑ j, dot A i j = ∑ k, row (tr A) k * row (tr A) k := by
  simp_rw [dot_row]
  rw [sum_comm]
  simp only [← sum_mul,row,tr]

def AvoidRows (A : V → V → ℤ) (n : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ t, Sign t → (common A t i j).card < n

theorem avoid_equiv {c : V → V → Bool} (rep : ∀ i j, A i j = val (c i j)) :
    AvoidRows A n ↔ ¬TwoRows c false n ∧ ¬TwoRows c true n := by
  rw [two_iff rep,two_iff rep]
  constructor
  · intro h
    exact ⟨fun ⟨i,j,ne,b⟩ => (h i j ne (-1) (Or.inl rfl)).not_ge b,
      fun ⟨i,j,ne,b⟩ => (h i j ne 1 (Or.inr rfl)).not_ge b⟩
  · rintro ⟨f,g⟩ i j ne t (rfl|rfl)
    · exact lt_of_not_ge (fun b => f ⟨i,j,ne,b⟩)
    · exact lt_of_not_ge (fun b => g ⟨i,j,ne,b⟩)

theorem from_failure (hf : ¬ Forces N n) :
    ∃ A : Fin N → Fin N → ℤ, Full A ∧ AvoidRows A n ∧ AvoidRows (tr A) n := by
  unfold Forces Contains at hf
  push Not at hf
  obtain ⟨c,⟨f₁,f₂⟩,g₁,g₂⟩ := hf
  let A (i j) := val (c i j)
  refine ⟨A,?_,(avoid_equiv (c := c) (fun _ _ => rfl)).mpr ⟨f₁,g₁⟩,
    (avoid_equiv (c := tr c) (fun _ _ => rfl)).mpr ⟨f₂,g₂⟩⟩
  intro i j
  unfold A
  cases c i j <;> simp [Sign,val]

theorem witness (h : Full A) (ha : AvoidRows A n) (hb : AvoidRows (tr A) n)
    (card : N ≤ Fintype.card V) : ¬ Forces N n := by
  let c := fun i j => decide (A i j = 1)
  have rep (i j : V) : A i j = val (c i j) := by
    rcases h i j with a|a <;> norm_num [c,val,a]
  have rep' (i j : V) : tr A i j = val (tr c i j) := rep j i
  obtain ⟨f,g⟩ := (avoid_equiv rep).mp ha
  obtain ⟨f',g'⟩ := (avoid_equiv rep').mp hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin N) (β := V) (by simpa)
  intro hf
  exact (hf (fun i j => c (e i) (e j))).elim
    (fun x => (Contains.map (c := c) e x).elim f f')
    (fun x => (Contains.map (c := c) e x).elim g g')

theorem bound (h : Full A) (ha : AvoidRows A n) (i j : V) (ne : i ≠ j) :
    dot A i j + |row A i + row A j| ≤ 4*(n:ℤ) - 4 - (Fintype.card V:ℤ) := by
  have t := h.four (t := 1) (Or.inr rfl) i j
  have u := h.four (t := -1) (Or.inl rfl) i j
  have x := ha _ _ ne 1 (Or.inr rfl)
  have y := ha _ _ ne (-1) (Or.inl rfl)
  rw [abs_eq_max_neg]
  omega

end Book.Bip

/-!
# An upper bound and a matrix construction for a bipartite host

At odd order 4n-3 it suffices to use the row orientation alone. The
column sums have absolute value at least one. Counting the inner products
twice forces every pair of row sums to add to zero, a contradiction.
-/

namespace Book.Bip
open Finset
variable {V : Type} [Fintype V] {n : ℕ} {A : V → V → ℤ}

private theorem pos_cols (h : Full A) (odd : Fintype.card V % 2 = 1) :
    (Fintype.card V:ℤ) ≤ ∑ i, ∑ j, dot A i j := by
  rw [dot_sum]
  have p (i : V) : 1 ≤ row (tr A) i * row (tr A) i := by
    have t := h.transpose.parity i
    rcases le_or_gt (row (tr A) i) 0 with b|b
    · have a : row (tr A) i ≤ -1 := by omega
      nlinarith
    · nlinarith
  simpa using sum_le_sum (s := univ) (fun i _ => p i)

private theorem row_forced (n : ℕ) (hn : 2 ≤ n)
    (size : Fintype.card V = 4*n-3) (h : Full A) (ha : AvoidRows A n) : False := by
  classical
  let g (i j : V) := (if i=j then (Fintype.card V:ℤ)+1 else 0) - 1 - dot A i j
  have nn (i j : V) : 0 ≤ g i j := by
    by_cases a : i=j
    · simp [g,a,h.diag]
    have b := bound h ha _ _ a
    simp only [g,a,↓reduceIte]
    have p := abs_nonneg (row A i + row A j)
    omega
  have sum : ∑ i, ∑ j, g i j ≤ 0 := by
    have low := pos_cols h (by omega)
    simp only [g,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,
      nsmul_eq_mul,mul_one]
    linarith
  have opp (i j : V) (ne : i ≠ j) : row A i + row A j = 0 := by
    have l : g i j ≤ ∑ k, g i k :=
      single_le_sum (f := g i) (fun k _ => nn i k) (mem_univ j)
    have r : (∑ k, g i k) ≤ ∑ x, ∑ y, g x y :=
      single_le_sum (f := fun x => ∑ y, g x y)
        (fun x _ => sum_nonneg (fun y _ => nn x y)) (mem_univ i)
    have z := l.trans (r.trans sum)
    simp only [g,ne,↓reduceIte] at z
    have b := bound h ha i j ne
    rw [abs_eq_max_neg] at b
    omega
  let e := Fintype.equivFin V
  let i := e.symm ⟨0,by omega⟩
  let j := e.symm ⟨1,by omega⟩
  let k := e.symm ⟨2,by omega⟩
  have ij : i ≠ j := fun t => by have p := congrArg Fin.val (e.symm.injective t); simp at p
  have jk : j ≠ k := fun t => by have p := congrArg Fin.val (e.symm.injective t); simp at p
  have ik : i ≠ k := fun t => by have p := congrArg Fin.val (e.symm.injective t); simp at p
  have a := opp _ _ ij
  have b := opp _ _ jk
  have c := opp _ _ ik
  have p := h.parity i
  omega

theorem upper (n : ℕ) (hn : 2 ≤ n) : Forces (4*n-3) n := by
  by_contra hf
  obtain ⟨A,h,ha,_⟩ := from_failure hf
  exact row_forced n hn (Fintype.card_fin _) h ha

structure Good (A : V → V → ℤ) : Prop where
  rows : ∀ i, row A i = 0
  off : ∀ i j, i ≠ j → dot A i j ≤ 0

theorem Good.avoid (h : Good A) (hh : Full A) (size : Fintype.card V + 4 = 4*n) :
    AvoidRows A n := by
  intro i j ne t ht
  have x := hh.four ht i j
  rw [h.rows,h.rows,add_zero,mul_zero] at x
  have r := h.off _ _ ne
  omega

theorem exact_of_good (h : Full A) (a : Good A) (b : Good (tr A))
    (hn : 2 ≤ n) (size : Fintype.card V + 4 = 4*n) : IsRamsey n (4*n-3) :=
  ⟨upper n hn, fun _ hm => witness h (a.avoid h size) (b.avoid h.transpose size) (by omega)⟩

theorem exact_of_symmetric (h : Full A) (hs : ∀ i j, A i j = A j i)
    (hr : ∀ i, row A i = 0) (hc : ∀ i j, i ≠ j → dot A i j ≤ 0)
    (hn : 2 ≤ n) (size : Fintype.card V + 4 = 4*n) : IsRamsey n (4*n-3) := by
  have a : Good A := ⟨hr,hc⟩
  have hh : tr A = A := funext (fun i => funext (fun j => hs j i))
  exact exact_of_good h a (by rwa [hh]) hn size

theorem regular (h : Valid A) (hd : ∀ i, A i i = -1)
    (hr : ∀ i, row A i = 0) (hc : ∀ i j, i ≠ j → dot A i j ≤ 0)
    (hn : 2 ≤ n) (size : Fintype.card V + 4 = 4*n) : IsRamsey n (4*n-3) := by
  apply exact_of_symmetric _ h.1 hr hc hn size
  intro i j
  by_cases ij : i=j
  · subst j
    exact Or.inl (hd i)
  exact h.2 _ _ ij

theorem hadamard {X : Type} [Fintype X] {H : X → X → ℤ}
    (h : Design.Hadamard H) (hx : 0 < Fintype.card X) (hn : 2 ≤ n)
    (he : (Fintype.card X - 1) * Fintype.card X + 4 = 4*n) : IsRamsey n (4*n-3) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hx
  have f := Design.frame h p
  exact regular (Design.valid f) (Design.diag f) (Design.rows f) (Design.nonpos f) hn (by
    rw [Fintype.card_prod,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ]
    exact he)

theorem prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) (hn : 2 ≤ n) (size : p^e * (p^e+1) + 4 = 4*n) :
    IsRamsey n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  apply hadamard (Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq)) _ hn
  · rwa [Fintype.card_option,card,Nat.add_sub_cancel]
  · rw [Fintype.card_option]
    omega

theorem value_34 : IsRamsey 34 133 :=
  prime_power 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_96 : IsRamsey 96 381 :=
  prime_power 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_190 : IsRamsey 190 757 :=
  prime_power 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)

end Book.Bip

/-!
# Rigidity of extremal bipartite colourings, first estimates

Let r and c be the row and column sums of the sign matrix and N its order.
Write T for the total sum, R = ∑ |rᵢ|, C = ∑ |cⱼ|. In either orientation
an avoiding array on N = 4n-4 satisfies

  dot(i,j) + |rᵢ + rⱼ| ≤ 0   (i ≠ j).

This first gives (N-2)|rᵢ| + sign(rᵢ) T ≤ N + C. It also gives
R < 2N as soon as N ≥ 8.
-/

namespace Book.Bip
open Finset
variable {V : Type} [Fintype V] {A : V → V → ℤ}

def mass (A : V → V → ℤ) := ∑ i, |row A i|
def total (A : V → V → ℤ) := ∑ i, row A i
def energy (A : V → V → ℤ) := ∑ i, row A i * row A i

theorem mass_nonneg (A : V → V → ℤ) : 0 ≤ mass A := sum_nonneg (fun _ _ => abs_nonneg _)
theorem energy_nonneg (A : V → V → ℤ) : 0 ≤ energy A :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem total_transpose (A : V → V → ℤ) : total (tr A) = total A := by
  unfold total row tr
  exact sum_comm

structure Limited (A : V → V → ℤ) : Prop where
  full : Full A
  even : ∀ i, row A i % 2 = 0
  rest : ∀ i j, i ≠ j → dot A i j + |row A i + row A j| ≤ 0

theorem limited {n : ℕ} (h : Full A) (ha : AvoidRows A n)
    (size : Fintype.card V + 4 = 4*n) : Limited A := by
  refine ⟨h,fun i => ?_,fun i j ne => ?_⟩
  · have := h.parity i
    omega
  · have := bound h ha _ _ ne
    omega

namespace Limited

theorem row_ineq (h : Limited A) (i : V) {e : ℤ} (he : Sign e) :
    (Fintype.card V - (2:ℤ)) * (e * row A i) + e * total A ≤
      (Fintype.card V:ℤ) - ∑ j, dot A i j := by
  classical
  have pt (j : V) : dot A i j + (e*row A i + e*row A j) ≤
      if i=j then (Fintype.card V:ℤ)+2*(e*row A i) else 0 := by
    by_cases b : i=j
    · subst j
      rw [h.full.diag,ite_eq_left rfl]
      ring_nf
      exact le_rfl
    have x := h.rest _ _ b
    rw [abs_eq_max_neg] at x
    rw [ite_eq_right b]
    rcases he with rfl|rfl <;> omega
  have l := sum_le_sum (s := univ) (fun j _ => pt j)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_ite_eq,mem_univ,↓reduceIte] at l
  unfold total
  linarith only [l]

theorem point (h : Limited A) (i : V) {e : ℤ} (he : Sign e) :
    (Fintype.card V - (2:ℤ)) * (e * row A i) + e * total A ≤
      (Fintype.card V:ℤ) + mass (tr A) := by
  apply (h.row_ineq i he).trans
  have pt (j : V) : - |row (tr A) j| ≤ A i j * row (tr A) j := by
    rw [abs_eq_max_neg]
    rcases h.full i j with v|v <;> rw [v] <;> omega
  have l := sum_le_sum (s := univ) (fun j _ => pt j)
  rw [sum_neg_distrib, ← dot_row] at l
  unfold mass
  omega

theorem total_ineq (h : Limited A) {e : ℤ} (he : Sign e) :
    (2*(Fintype.card V:ℤ)-2) * (e * total A) ≤ (Fintype.card V:ℤ)^2 := by
  have k := sum_le_sum (s := univ) (fun i _ => h.row_ineq i he)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    dot_sum] at k
  have pos := energy_nonneg (tr A)
  unfold energy at pos
  unfold total at *
  linarith only [pos,k]

theorem mass_small (h : Limited A) (hn : 8 ≤ Fintype.card V) :
    mass A < 2 * (Fintype.card V:ℤ) := by
  let N : ℤ := Fintype.card V
  have card : 8 ≤ N := by unfold N; omega
  have t : (2*N-2)*|total A| ≤ N^2 := by
    rcases le_or_gt 0 (total A) with k|k
    · rw [abs_of_nonneg k]
      simpa only [one_mul] using h.total_ineq (e := 1) (Or.inr rfl)
    · rw [abs_of_neg k]
      simpa only [neg_one_mul] using h.total_ineq (e := -1) (Or.inl rfl)
  have pt (i : V) : (N-2) * |row A i| - |total A| ≤ N - ∑ j, dot A i j := by
    conv =>
      lhs
      rhs
      rw [abs_eq_max_neg]
    rcases le_or_gt 0 (row A i) with k|k
    · rw [abs_of_nonneg k]
      have l := h.row_ineq i (e := 1) (Or.inr rfl)
      rw [one_mul,one_mul] at l
      unfold N
      omega
    · rw [abs_of_neg k]
      have l := h.row_ineq i (e := -1) (Or.inl rfl)
      rw [neg_one_mul,neg_one_mul] at l
      unfold N
      omega
  have l := sum_le_sum (s := univ) (fun i _ => pt i)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,dot_sum] at l
  have k : (N-2) * mass A - N * |total A| ≤ N * N - energy (tr A) := l
  have pos := energy_nonneg (tr A)
  change mass A < 2*N
  by_contra! bad
  have z := mul_le_mul_of_nonneg_left bad (show 0 ≤ N-2 by omega)
  have b : N-4 ≤ |total A| := by
    apply le_of_mul_le_mul_left _ (show 0 < N by omega)
    linarith only [k,z,pos]
  have l' := mul_le_mul_of_nonneg_left b (show 0 ≤ 2*N-2 by omega)
  have u : (N-10)*N + 8 ≤ 0 := by linarith only [t,l']
  have small : N < 10 := by nlinarith only [card,u]
  have eq : N = 8 := by
    have hp : 0 < Fintype.card V := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hp
    have a := h.full.parity i
    have c := h.even i
    unfold N at *
    omega
  rw [eq] at k z t
  have zt : |total A| = 4 := by omega
  have cp : energy (tr A) = 0 := by omega
  have zero (i : V) : row (tr A) i = 0 := by
    have b' : row (tr A) i * row (tr A) i ≤ energy (tr A) :=
      single_le_sum (f := fun a => row (tr A) a * row (tr A) a)
        (fun a _ => mul_self_nonneg _) (mem_univ i)
    nlinarith
  rw [← total_transpose, total] at zt
  simp [zero] at zt

end Limited
end Book.Bip

/-!
# A mass inequality for avoiding sign arrays

For even integers x,y, the absolute value |x+y| is at least
|x|+|y|+(xy-|x||y|)/2. Summing over all pairs gives a quadratic
inequality relating the two orientations. This leaves only one boundary
case, on eight vertices per part.
-/

namespace Book.Bip
open Finset

private theorem same_bound {x y : ℤ} (hx : x%2=0) (hy : y%2=0) :
    2*|x|+2*|y|+x*y-|x| * |y| ≤ 2*|x+y| := by
  by_cases x0 : x=0
  · simp [x0]
  by_cases y0 : y=0
  · simp [y0]
  have r (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
      2*a+2*b - 2*a*b ≤ 0 := by nlinarith
  rcases lt_or_gt_of_ne x0 with a|a <;> rcases lt_or_gt_of_ne y0 with b|b
  · rw [abs_of_neg a,abs_of_neg b,abs_of_neg (by omega : x+y < 0)]
    linarith
  · rw [abs_of_neg a,abs_of_pos b]
    linarith only [r (-x) y (by omega) (by omega),abs_nonneg (x+y)]
  · rw [abs_of_pos a,abs_of_neg b]
    linarith only [r x (-y) (by omega) (by omega),abs_nonneg (x+y)]
  · rw [abs_of_pos a,abs_of_pos b,abs_of_pos (by omega : 0 < x+y)]
    linarith

variable {V : Type} [Fintype V] {A : V → V → ℤ}
namespace Limited

theorem energy_large (h : Limited A) : 2 * mass A ≤ energy A := by
  have p (i : V) : 2 * |row A i| ≤ row A i * row A i := by
    have e := h.even i
    rcases lt_trichotomy (row A i) 0 with a|a|a
    · rw [abs_of_neg a]
      have k : row A i ≤ -2 := by omega
      nlinarith
    · simp [a]
    · rw [abs_of_pos a]
      have k : 2 ≤ row A i := by omega
      nlinarith
  unfold energy mass
  rw [mul_sum]
  exact sum_le_sum (fun i _ => p i)

theorem quadratic (h : Limited A) (ht : Limited (tr A)) :
    4 * ((Fintype.card V:ℤ)-1) * mass A - mass A^2 + 4 * mass (tr A) ≤
      2 * (Fintype.card V:ℤ)^2 := by
  classical
  have pt (i j : V) : 2*dot A i j +
      (2*|row A i| + 2*|row A j| + row A i * row A j - |row A i| * |row A j|) ≤
      if i=j then 2*(Fintype.card V:ℤ)+4*|row A i| else 0 := by
    by_cases ij : i=j
    · subst j
      rw [h.full.diag,ite_eq_left rfl]
      have k : |row A i| * |row A i| = row A i * row A i := by
        rcases le_or_gt 0 (row A i) with b|b
        · rw [abs_of_nonneg b]
        rw [abs_of_neg b]
        ring
      rw [k]
      linarith
    rw [ite_eq_right ij]
    linarith only [h.rest i j ij,same_bound (h.even i) (h.even j)]
  have sum := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => pt i j))
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,dot_sum,← sum_mul] at sum
  have l := ht.energy_large
  have r := mul_self_nonneg (total A)
  unfold energy mass total at *
  linarith only [sum,l,r]

theorem nz (hp : 0 < mass A) : ∃ i, row A i ≠ 0 := by
  by_contra! h
  simp [mass,h] at hp

theorem positive (h : Limited A) (hp : 0 < mass A)
    {e : ℤ} (he : Sign e) (ht : 0 ≤ e * total A) : ∃ i, 2 ≤ e * row A i := by
  by_contra! bad
  obtain ⟨i,ne⟩ := nz hp
  have nn (j : V) : e * row A j ≤ 0 := by
    have t := bad j
    have k := h.even j
    rcases he with rfl|rfl <;> omega
  have s : 0 < -(e * row A i) := by
    have := nn i
    rcases he with rfl|rfl <;> omega
  have l := single_le_sum (f := fun j => -(e * row A j))
    (fun j _ => neg_nonneg.mpr (nn j)) (mem_univ i)
  rw [sum_neg_distrib,← mul_sum] at l
  unfold total at ht
  omega

theorem lower_mass (h : Limited A) (hp : 0 < mass A) (hn : 8 ≤ Fintype.card V) :
    (Fintype.card V:ℤ) - 4 + |total A| ≤ mass (tr A) := by
  have t (e : ℤ) (he : Sign e) (ht : 0 ≤ e * total A) :
      (Fintype.card V:ℤ) - 4 + e * total A ≤ mass (tr A) := by
    obtain ⟨i,hi⟩ := h.positive hp he ht
    have b := h.point i he
    have g := mul_le_mul_of_nonneg_left hi (show 0 ≤ (Fintype.card V:ℤ)-2 by omega)
    linarith only [b,g]
  rcases le_or_gt 0 (total A) with a|a
  · rw [abs_of_nonneg a]
    simpa only [one_mul] using t 1 (Or.inr rfl) (by omega)
  rw [abs_of_neg a]
  simpa only [neg_one_mul] using t (-1) (Or.inl rfl) (by omega)

private theorem numeric {N R C : ℤ} (hn : 8 ≤ N) (hm : N=8 ∨ 12 ≤ N)
    (hr : N-4 ≤ R) (hc : N-4 ≤ C) (small : R < 2*N)
    (q : 4*(N-1)*R-R^2+4*C ≤ 2*N^2) : N=8 ∧ R=4 := by
  have dn := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 3*N-R by omega)
  rcases hm with h|h
  · subst N
    have up : R ≤ 4 := by
      by_contra! bad
      have e := mul_nonneg (show 0 ≤ R-5 by omega) (show 0 ≤ 23-R by omega)
      nlinarith only [e,hc,q]
    omega
  · have b : 0 ≤ N*(N-12) := mul_nonneg (by omega) (by omega)
    exfalso
    linarith only [dn,hc,q,b,hn]

theorem boundary (h : Limited A) (ht : Limited (tr A)) (hn : 8 ≤ Fintype.card V)
    (hm : Fintype.card V%4 = 0) (hp : 0 < mass A) :
    Fintype.card V = 8 ∧ mass A = 4 ∧ mass (tr A) = 4 ∧ total A = 0 := by
  have hc := h.lower_mass hp hn
  have hc' := abs_nonneg (total A)
  have hp' : 0 < mass (tr A) := by omega
  have hr := ht.lower_mass hp' hn
  change (Fintype.card V:ℤ)-4 + |total (tr A)| ≤ mass A at hr
  rw [total_transpose] at hr
  have a := numeric (by omega) (by omega) (by omega) (by omega) (h.mass_small hn)
    (h.quadratic ht)
  have b := numeric (C := mass A) (by omega) (by omega) (by omega) (by omega)
    (ht.mass_small hn) (ht.quadratic h)
  change (Fintype.card V:ℤ) = 8 ∧ mass (tr A) = 4 at b
  rw [abs_eq_max_neg] at hc
  omega

end Limited
end Book.Bip

/-!
# Characterization at the bipartite upper bound

For every n ≥ 3, equality for a bipartite host is equivalent to the existence
of a (4n-4)-square sign matrix with all row and column sums zero, and with
nonpositive pairwise inner products in both orientations. In fact every
extremal colouring itself has these properties.
-/

namespace Book.Bip
open Finset
variable {V : Type} [Fintype V] {A : V → V → ℤ}

namespace Limited

private theorem tight (h : Limited A) (hn : Fintype.card V = 8)
    (hc : mass (tr A) = 4) (ht : total A = 0)
    {i : V} {e : ℤ} (he : Sign e) (hi : 2 ≤ e * row A i) (j : V) :
    A i j * row (tr A) j + |row (tr A) j| = 0 := by
  have s := h.row_ineq i he
  rw [ht,hn, mul_zero, add_zero,dot_row] at s
  norm_num at s
  have nn (k : V) : 0 ≤ A i k * row (tr A) k + |row (tr A) k| := by
    rw [abs_eq_max_neg]
    rcases h.full i k with a|a <;> rw [a] <;> omega
  have b := single_le_sum (f := fun k => A i k * row (tr A) k + |row (tr A) k|)
    (fun k _ => nn k) (mem_univ j)
  rw [sum_add_distrib] at b
  unfold mass at hc
  have := nn j
  omega

theorem balanced (h : Limited A) (ht : Limited (tr A))
    (hn : 8 ≤ Fintype.card V) (hm : Fintype.card V%4=0) :
    ∀ i, row A i = 0 := by
  have m0 : mass A = 0 := by
    by_contra ne
    have hp := lt_of_le_of_ne (mass_nonneg A) (Ne.symm ne)
    obtain ⟨n8,m,c,t⟩ := h.boundary ht hn hm hp
    have t' : total (tr A) = 0 := (total_transpose A).trans t
    obtain ⟨i,hi⟩ := h.positive hp (e := 1) (Or.inr rfl) (by omega)
    obtain ⟨j,hj⟩ := ht.positive (by omega) (e := -1) (Or.inl rfl) (by omega)
    have a := h.tight n8 c t (Or.inr rfl) hi j
    have b := ht.tight n8 m t' (Or.inl rfl) hj i
    change A i j * row A i + |row A i| = 0 at b
    rw [abs_of_neg (by omega : row (tr A) j < 0)] at a
    rw [abs_of_pos (by omega : 0 < row A i)] at b
    rcases h.full i j with u|u <;> rw [u] at a b <;> omega
  intro i
  have b : |row A i| ≤ mass A :=
    single_le_sum (f := fun k => |row A k|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [m0,abs_eq_max_neg] at b
  omega

theorem good (h : Limited A) (ht : Limited (tr A)) (hn : 8 ≤ Fintype.card V)
    (hm : Fintype.card V%4=0) : Good A := by
  refine ⟨h.balanced ht hn hm,fun i j ne => ?_⟩
  have b := h.rest _ _ ne
  have x := abs_nonneg (row A i + row A j)
  omega

end Limited

theorem rigidity {n : ℕ} (hn : 3 ≤ n) (size : Fintype.card V + 4 = 4*n)
    (h : Full A) (p : AvoidRows A n) (q : AvoidRows (tr A) n) :
    Good A ∧ Good (tr A) := by
  have f := limited h p size
  have g := limited h.transpose q size
  exact ⟨f.good g (by omega) (by omega),g.good f (by omega) (by omega)⟩

theorem characterization (n : ℕ) (hn : 3 ≤ n) :
    IsRamsey n (4*n-3) ↔
      ∃ A : Fin (4*n-4) → Fin (4*n-4) → ℤ, Full A ∧ Good A ∧ Good (tr A) := by
  constructor
  · intro h
    obtain ⟨A,ha,p,q⟩ := from_failure (h.2 (4*n-4) (by omega))
    exact ⟨A,ha,rigidity hn (by rw [Fintype.card_fin]; omega) ha p q⟩
  · rintro ⟨A,ha,p,q⟩
    exact exact_of_good ha p q (by omega) (by rw [Fintype.card_fin]; omega)

/-- The threshold n=3 is necessary for the universal rigidity statement. -/
theorem unbalanced_at_two :
    ∃ A : Fin 4 → Fin 4 → ℤ, Full A ∧ AvoidRows A 2 ∧ AvoidRows (tr A) 2 ∧ row A 3 ≠ 0 := by
  let A := fun i j : Fin 4 => if j=0 ∨ j=i+1 then (1:ℤ) else -1
  let D := fun i j : Fin 4 => if i=3 then (if j=0 then (-1:ℤ) else 1) else A i j
  have eqv : ∀ M : Fin 4 → Fin 4 → ℤ,
      (∀ i j, i ≠ j → (common M (-1) i j).card < 2 ∧ (common M 1 i j).card < 2) →
      AvoidRows M 2 := by
    rintro M h i j ne t (rfl|rfl)
    · exact (h i j ne).1
    · exact (h i j ne).2
  refine ⟨D,?_,eqv D ?_,eqv (tr D) ?_,?_⟩ <;>
    unfold D A <;> first | (unfold Full Sign; decide +kernel) | decide +kernel

end Book.Bip

/-!
# Simultaneous sharp values for three Ramsey problems

The ordinary complete graph and the bipartite host have different forcing
predicates. A single balanced matrix is useful for both of them.
-/
namespace Book

theorem Bip.four_prime_power (p e : ℕ) (hp : p.Prime)
    (he : e ≠ 0) (hq : p^e % 4 = 3) :
    Bip.IsRamsey (p^e + 1) (4 * p^e + 1) := by
  obtain ⟨T, inst, K, card, b⟩ := KFour.prime_power p e hp he hq
  have hn : 2 ≤ p^e + 1 := by omega
  rw [show 4*p^e + 1 = 4*(p^e + 1) - 3 by omega]
  exact Bip.exact_of_symmetric b.sign b.symm b.rows b.nonpos hn (by omega)

theorem Bip.value_60 : Bip.IsRamsey 60 237 :=
  Bip.four_prime_power 59 1 (by decide) (by decide) (by decide)

theorem triple_odd_powers (p j : ℕ) (hp : p.Prime) (hr : p%24 = 19) :
    let q := p^(2*j+1)
    let n := (q+1)/4 * q + 1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
    Bip.IsRamsey n (4*n-3) := by
  let q := p^(2*j+1)
  let n := (q+1)/4 * q + 1
  obtain ⟨gt,ev,book,k⟩ := joint_odd_powers p j hp hr
  have h : q % 4 = 3 := by
    unfold q
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show p^2 %4 = 1 by
      rw [pow_two,Nat.mul_mod,show p%4=3 by omega], one_pow, show p%4=3 by omega]
    rfl
  refine ⟨gt,ev,book,k,?_⟩
  have ge : 2 ≤ n := by
    change j < n at gt
    change Even n at ev
    rw [Nat.even_iff] at ev
    omega
  have h4 : 4*((q+1)/4) = q+1 := by omega
  exact Bip.prime_power p (2*j+1) hp (by omega) h ge (by
    change q*(q+1)+4 = 4*n
    unfold n
    rw [Nat.mul_add 4, ← mul_assoc 4, h4, mul_comm (q+1)])

theorem triple_unbounded (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
    Bip.IsRamsey n (4*n-3) :=
  ⟨_, triple_odd_powers 19 B (by decide) (by decide)⟩

theorem triple_96 :
    IsBookRamsey 94 96 381 ∧ KTwo.IsRamsey 96 381 ∧ Bip.IsRamsey 96 381 :=
  ⟨value_94_96,KTwo.value_96,Bip.value_96⟩

theorem triple_34 :
    IsBookRamsey 32 34 133 ∧ KTwo.IsRamsey 34 133 ∧ Bip.IsRamsey 34 133 :=
  ⟨design_32_34,KTwo.value_34,Bip.value_34⟩

end Book

/-!
# Quadratic-time kernel certificates for conference graphs

One vertex per byte. All digits are 0 or 1. Since 256 is 1 modulo 255,
a row below 255 positions has weight equal to its remainder modulo 255.
XOR gives the distance between rows by the same formula. Thus the concrete
check uses one word operation per pair instead of a cubic correlation scan.
-/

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

private theorem binary {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a ^^^ b) ≤ 1 ∧ (1-2*(a:ℤ))*(1-2*(b:ℤ)) = 1-2*((a ^^^ b : ℕ):ℤ) := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> decide

theorem verify {N : ℕ} (w : Fin N → ℕ) (small : N < 255)
    (size : ∀ i, w i >>> (8*N) = 0)
    (bin : ∀ i j : Fin N, digit (w i) j.val ≤ 1)
    (diag : ∀ i, digit (w i) i.val = 0)
    (symm : ∀ i j, digit (w i) j.val = digit (w j) i.val)
    (wt : ∀ i, 2*(w i % 255)+1=N)
    (dist : ∀ i j, i ≠ j → 2*((w i ^^^ w j)%255)+1=N+4*digit (w i) j.val) :
    Conference (entry w) := by
  have rep (i j : Fin N) : entry w i j =
      1-2*(digit (w i) j.val : ℤ) - if i=j then 1 else 0 := by
    by_cases e : i=j
    · simp [entry,e,diag]
    · simp [entry,e]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro i j
    rw [rep,rep,symm i j]
    simp only [eq_comm (a := i)]
  · intro i j e
    have := bin i j
    rw [rep,ite_eq_right e]
    unfold Sign
    omega
  · intro i
    simp [entry]
  · intro i
    have c := count small (size i) (bin i)
    have a := wt i
    simp only [row,rep,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte,c]
    omega
  · intro i j e
    have point (k : Fin N) : entry w i k * entry w j k =
        1 - 2 * (digit (w i ^^^ w j) k.val : ℤ) -
        (if i=k then 1-2*(digit (w i) j.val:ℤ) else 0) -
        (if j=k then 1-2*(digit (w i) j.val:ℤ) else 0) := by
      rw [xor_digit,rep,rep,← (binary (bin i k) (bin j k)).2]
      by_cases hi : i=k
      · subst k
        simp [diag,Ne.symm e,symm j i]
      by_cases hj : j=k
      · subst k
        simp [diag,e]
      simp [hi,hj]
    have sx : (w i ^^^ w j) >>> (8*N) = 0 := by
      rw [Nat.shiftRight_xor_distrib,size,size,Nat.xor_zero]
    have bx (k : Fin N) : digit (w i ^^^ w j) k.val ≤ 1 := by
      rw [xor_digit]
      exact (binary (bin i k) (bin j k)).1
    have c := count small sx bx
    have a := dist i j e
    simp only [dot,point,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte,c]
    omega

end Book.Wide

/-!
# The classical 45-vertex conference graph

This is Mathon's construction for t=1. It is included to make numerical
coverage unconditional, not as a new conference graph. Number the vertices
by 9a+3x+y, where a runs modulo 5 and x,y run modulo 3. For (a,x,y) and
(b,v,w) the positive entries are as follows, with negative differences
handled by symmetry.
  b-a = 0  when x ≠ v and x+y ≠ v+w
  b-a = 1  when w = y+1+x+v
  b-a = 2  when w ≠ x.
The row words store a 1 byte at negative entries and 0 elsewhere. All properties required by the
proof are checked directly from the words.
Reference: R. Mathon, 1978, and the SageMath documentation for
MathonPseudocyclicStronglyRegularGraph(1).
-/

namespace Book
namespace Mathon

def words : Array ℕ := #[
  0x10100010001000101000000000000010101000001000001000001010100000101010001000100010000010100,
  0x10001000101010100000000010101000000000001000001000001010001010100000101010000000001010001,
  0x101010100010001010101000000000000000001000001000001000101010001010100000001000100000101,
  0x101010100010001000000000000010101000100000100000100010001010100000101010000010100000100,
  0x10100010001000101000000010101000000000100000100000100000101010001010100000001010001010000,
  0x10001000101010100010101000000000000000100000100000100010100000101010001000100000101000001,
  0x10001000101010100000000000000010101010000010000010000000101010001010100010100000100010000,
  0x101010100010001000000010101000000010000010000010000010100000101010001010001010000000001,
  0x10100010001000101010101000000000000010000010000010000010001010100000101000101000001000100,
  0x10101000001000001000001010100000101010001000100010000010100010100010001000101,
  0x10101000000000001000001000001010001010100000101010000000001010001010001000101010100,
  0x10101000000000000000001000001000001000101010001010100000001000100000101000101010100010001,
  0x10101000100000100000100010001010100000101010000010100000100000101010100010001,
  0x10101000000000100000100000100000101010001010100000001010001010000010100010001000101,
  0x10101000000000000000100000100000100010100000101010001000100000101000001010001000101010100,
  0x10101010000010000010000000101010001010100010100000100010000010001000101010100,
  0x10101000000010000010000010000010100000101010001010001010000000001000101010100010001,
  0x10101000000000000010000010000010000010001010100000101000101000001000100010100010001000101,
  0x1000001000001010100000101010001000100010000010100010100010001000101000000000000010101,
  0x1000001000001010001010100000101010000000001010001010001000101010100000000010101000000,
  0x1000001000001000101010001010100000001000100000101000101010100010001010101000000000000,
  0x100000100000100010001010100000101010000010100000100000101010100010001000000000000010101,
  0x100000100000100000101010001010100000001010001010000010100010001000101000000010101000000,
  0x100000100000100010100000101010001000100000101000001010001000101010100010101000000000000,
  0x10000010000010000000101010001010100010100000100010000010001000101010100000000000000010101,
  0x10000010000010000010100000101010001010001010000000001000101010100010001000000010101000000,
  0x10000010000010000010001010100000101000101000001000100010100010001000101010101000000000000,
  0x10100000101010001000100010000010100010100010001000101000000000000010101000001000001000001,
  0x10001010100000101010000000001010001010001000101010100000000010101000000000001000001000001,
  0x101010001010100000001000100000101000101010100010001010101000000000000000001000001000001,
  0x10001010100000101010000010100000100000101010100010001000000000000010101000100000100000100,
  0x101010001010100000001010001010000010100010001000101000000010101000000000100000100000100,
  0x10100000101010001000100000101000001010001000101010100010101000000000000000100000100000100,
  0x101010001010100010100000100010000010001000101010100000000000000010101010000010000010000,
  0x10100000101010001010001010000000001000101010100010001000000010101000000010000010000010000,
  0x10001010100000101000101000001000100010100010001000101010101000000000000010000010000010000,
  0x100010000010100010100010001000101000000000000010101000001000001000001010100000101010001,
  0x10000000001010001010001000101010100000000010101000000000001000001000001010001010100000101,
  0x1000100000101000101010100010001010101000000000000000001000001000001000101010001010100,
  0x10000010100000100000101010100010001000000000000010101000100000100000100010001010100000101,
  0x1010001010000010100010001000101000000010101000000000100000100000100000101010001010100,
  0x100000101000001010001000101010100010101000000000000000100000100000100010100000101010001,
  0x10100000100010000010001000101010100000000000000010101010000010000010000000101010001010100,
  0x10001010000000001000101010100010001000000010101000000010000010000010000010100000101010001,
  0x101000001000100010100010001000101010101000000000000010000010000010000010001010100000101]

def rows (i : Fin 45) : ℕ := words[i.val]'(by exact i.isLt)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem checked : Conference (Wide.entry rows) := by
  apply Wide.verify <;> decide +kernel

end Mathon

theorem value_91_93 : IsBookRamsey 91 93 369 :=
  Board.from_conference (n := 93) Board.available4 Mathon.checked (by decide) (by decide)
    (by decide) (by decide)

theorem KTwo.value_12 : KTwo.IsRamsey 12 46 :=
  KTwo.of_conference Mathon.checked (by decide) (by decide)

end Book

/-!
# A 153-vertex conference graph

The graph order is recorded in Brouwer's table, credited to Chen Wang and
also reported by Jose Yip Zheng Ho. The certificate below is an independent
reconstruction using the line-incidence construction of Yip, described
by A. Kovaľ and J. Yip, https://doi.org/10.5281/zenodo.25087381.

Vertices are (i,x,y) in Z/17 × (Z/3)², numbered 9i+3x+y. In a fibre,
different points are adjacent when one coordinate agrees. For two fibres
orient their difference i-j into one of the four sets in this table.
Use the indicated forms at the first and second ends respectively.

    differences     first       second
       15,16         x+y           x
       13,14         x+y           y
        7, 8         x-y           x
        5, 6         x-y           y

For a square difference modulo 17, join the points if the first form
minus the second is 1 modulo 3. For a nonsquare take the other pairs.
The simultaneous translation i ↦ i+1 rotates each row by nine bytes.
Only the first fibre's rows need to be specified.
-/

namespace Book
namespace Ridge153

private def seed (t : ℕ) : ℕ :=
  match t with
  | 0 => 0x10000000001000100010000000001000100000101010100010001010000000001000100000101000101000101000101000101000101000000010101010101010101000000000000000100000001010000010001010100000101010001010100000101010001010100000101010000010000010000000101000101000101010101000000000000010101000000000000000001000001010100
  | 1 => 0x10000000001000100010000000001000100010100010001000101000001000100010000010001010001010001010001010001010001010101000000010101000000010101000000000100000001010000010001010100000101010100000101010001010100000101010001000001000001000001010100010100010100000000000000010101000000000000010101000100000100010001
  | 2 => 0x10000000001000100010000000001000100010001000101010100000100010000000001010100010100010100010100010100010100010101010101000000000000000000010101000100000001010000010001010100000101000101010001010100000101010001010100000100000100000100010001010001010001000000010101000000000000010101000000010000010000000101
  | 3 => 0x1000100010000000001000100010000000101010100010001010000000001000100010100010100010100010100010100010100010101010101000000000000000000010101000001010000000100010100000101010001010001010100000101010001010100000101000001000001000001010100010100010100000000000000010101000000000000010101000001010100000001
  | 4 => 0x1000100010000000001000100010000010100010001000101000001000100010000000101000101000101000101000101000101000000010101010101010101000000000000000001010000000100010100000101010001010100000101010001010100000101010001000100000100000100010001010001010001000000010101000000000000010101000000000100010001000100
  | 5 => 0x1000100010000000001000100010000010001000101010100000100010000000001010001010001010001010001010001010001010101000000010101000000010101000000000001010000000100010100000101010001000101010001010100000101010001010100010000010000010000000101000101000101010101000000000000010101000000000000010000000101010000
  | 6 => 0x100010000000001000100010000000001000101010100010001010000000001000100010001010001010001010001010001010001010101000000010101000000010101000000010000000100000001000101010001010100010001010100000101010001010100000101000100000100000100010001010001010001000000010101000000000000010101000000010100000001000001
  | 7 => 0x100010000000001000100010000000001010100010001000101000001000100010000010100010100010100010100010100010100010101010101000000000000000000010101010000000100000001000101010001010100010100000101010001010100000101010001010000010000010000000101000101000101010101000000000000010101000000000000010001000100000100
  | _ => 0x100010000000001000100010000000001010001000101010100000100010000000001000101000101000101000101000101000101000000010101010101010101000000000000010000000100000001000101010001010100000101010001010100000101010001010100000001000001000001010100010100010100000000000000010101000000000000010101000101010000010000

/-- A byte of value one denotes an edge. -/
def word (i : Fin 153) : ℕ :=
  (seed (i.val % 9) <<< (72 * (i.val / 9))) % (2^1224 - 1)

set_option maxRecDepth 30000
set_option maxHeartbeats 6400000

private theorem size : ∀ i, word i >>> (8*153) = 0 := by decide +kernel
private theorem diag : ∀ i, Wide.digit (word i) i.val = 0 := by decide +kernel
private theorem weight : ∀ i, 2*(word i % 255)+1 = 153 := by decide +kernel

private theorem binary : ∀ i j : Fin 153, Wide.digit (word i) j.val ≤ 1 := by
  decide +kernel

private theorem symmetry : ∀ i j : Fin 153, Wide.digit (word i) j.val = Wide.digit (word j) i.val := by
  decide +kernel

private theorem distance : ∀ i j, i ≠ j →
    2*((word i ^^^ word j)%255)+1 = 153+4*Wide.digit (word i) j.val := by
  decide +kernel

theorem conference : Conference (Wide.entry word) :=
  Wide.verify word (by decide) size binary diag symmetry weight distance

end Ridge153

theorem value_153_155 : IsBookRamsey 153 155 617 := by
  have hb := Board.border_ok Ridge153.conference (by rw [Fintype.card_fin]; decide)
  exact (Compact.of_border hb).exact_value (n := 155)
    (by rw [Fintype.card_option,Fintype.card_fin]) (by decide) (by decide)

theorem value_305_307 : IsBookRamsey 305 307 1225 := by
  have h := of_conference Ridge153.conference (by rw [Fintype.card_fin]; decide)
  rw [Fintype.card_fin] at h
  exact h

end Book

/-!
# Verma's conference graph of order 85

We expand the seven-element fibres from H. Verma, arXiv:2610.08893,
Section 2, equations (2.1) and (2.2). Vertex 0 is distinguished.
Numbers 1+7i+a denote element a of fibre i. Adjacent vertices receive
byte 1. The formal proof checks the expanded array unconditionally.
-/

namespace Book
namespace Verma85

def words : Array ℕ := #[
  0x1010101010101010101010101010101010101010100000000000000000000000000000000000000000001010101010101010101010101010101010101010100000000000000000000000000000000000000000000,
  0x100010101000001000101010000010001010100000100000101000001000100010000000001010100000100010101010100010000010000000000000101010001000000010100010000000101010101010000,
  0x10001010100000100010101000001000101010000010000010100000100010001000000000101010000010001010100010001000001010000000000010001000100000001010001000000010101010101000100,
  0x1000101010000010001010100000100010101000001000001010000010001000100000000010101000001000101010000000100000101010000000001000000010000000101000100000001010101010100010100,
  0x10101000001000101010000010001010100000100000101000001000100010000010001010100000000010101000001010000010101000000000100000001000000010100010000000101000101010001010100,
  0x1010100000100010101000001000101010000010000010100000100010001000001000101010000000001010100000100000001010100010000010000000000000001010001000000010100010101000101010100,
  0x1010000010001010100000100010101000001000101010000010000000100000100010101000000000101010000010001000101010001000001000000000000000101000100000001010001000100010101010100,
  0x1000001000101010000010001010100000100010101000001000001010000010001000100000000010101000001000101010101000100000100000000000000010100010000000101000100000001010101010100,
  0x1010000010001010000010001010001010100000101010000000100010001010000000001000101000001010001000001000000000000010000010001010101010001000000010101010101000000010001010000,
  0x1000001000101000001000101010101010000010001000000010001000101000000010100010100000001000100000101000000000001000001000101010001000100000001010101010100010001000101000000,
  0x100010101000100010101000101000001000100000001000101010100000001000001010000000100010000010101000000000100000100010101000000010000000101010101010001010100010100000000,
  0x10001010100010001010100000100000100010100000100010100010000000100010101000000010001000001010100000000010000000001010100000101000000010100010101000101010001010000000100,
  0x1000101010000000101010000010000010001010100010001010000000000010001010100000001000100000101010001000001000000000101010000010000000001010001010100010101010101000000010000,
  0x10101000001010101000001000001000101010001000101000000000001000101000000000100010100010101000100000100000000000101000001000100000101000100010001010101010100000001000100,
  0x1010100000100010100000100010100010101000000010100000001000100010100000000010001010001010100010000010000000000000100000100010100010100010000000101010101010000000100010100,
  0x1010000000100010001010000000001000101000000010001010101010101000001010100010101000100000100010101010100010000010101000100000100000000000000000001000101000000010001010000,
  0x1000000010001000101000000010100010100000001000101010100010100000101010001010100010100010001010100010001000001010100010000010100000000000000000100010100000001000101000000,
  0x1000101010100000001000001010000000100010101010001010000010101010101010001010001000101010000000100000101010001000001010100000000000000010001010000000100010100000000,
  0x100010100010000000100010101000000010001010101000100000001010101010101000101000100010101000001010000010101000100000101010000000000000000000101000000010001010000000100,
  0x10001010000000000010001010100000001000101010100010001000101010101000100010100010101010100000100000001010100010000010101000100000000000000010100000001000101000000010000,
  0x1000101000000000001000101000000000100010101010001000101010101010100000001010001010101010000010001000101010001000001010100010000000000000000010000000100010100000001000100,
  0x10100000001000100010100000000010001010001000100010101010101010000010101000101010001000001000101010101000100000101010001000000000000000000000000010001010000000100010100,
  0x10001000101010101000000010100000101000101010000000101010001010000010001000101000100000100010101000001000101010000000000000000000100010101010100010000010000000000000101,
  0x1000100010100010100000001010000010100010101000000010101000101000001010100010100010000010001010100000100010101000000000000000000010001010100010001000001010000000000010001,
  0x10001010001010000000101010001010001010000000001010101010100000101000001010001000101000101010000010001010100000000000000000001000101010000000100000101010000000001000001,
  0x1000101000100000000010101010101000101000000000101010100010000010100010101000100010000010101000001000101010000010000000000000000010101000001010000010101000000000100000001,
  0x10100010001000001010101000100010100000100010101010000000001010001010100010001000101010100000100010101000001000000000000000001010100000100000001010100010000010000000001,
  0x1010001000100000101010100000001010000010101010101000000000101000101000001000100010101010000010001010100000100010000000000000001010000010001000101010001000001000000000001,
  0x1000100010001010101010000000101000001010001010100000001010100010100000100010001010001000001000101010000010001010000000000000001000001000101010101000100000100000000000001,
  0x1000100010001000000010101010001010000010101010100010000010000010101000001010100010000000100010101000000000000000101000100000100000100010101000000000000010000010001010101,
  0x10001000101000001010101000101000001010001010001000001000001010100010101010001000000010001010100000000000000000100010000010100010001010100000000000001000001000101010001,
  0x1000100010100000101010100000100000101000101000100000101000101010001000101000100000101000101010000000000000000000001000001010101000101010000000000000100000100010101000001,
  0x10001010001010101010000000000010100010100010000010101010101000100000100010000010100010101000001000000000000000100000101010000010101000001000000010000000001010100000101,
  0x1000101000100010101000000010001010001010001000001010100010100010000010001000001010101010100000100000000000000000000010101000101010100000100000001000000000101010000010001,
  0x10100010001010100000001010101000101000000000101010001010001000001010100000101010001010000010001000000000000000001010100010001010000010001000100000000000101000001000101,
  0x1010001000100010000000101010100010100000100010101000100000100000101010000010101000101000001000101000000000000000101010001000001000001000101010000000000000100000100010101,
  0x1000001000100000000010100000000000101000000010100000001010001000001010001000001010101010100010100010000010101000100000101010001000001000001000101010101000100000101,
  0x100000100010000000001000000000000010100000001010001000101000100000101000100000001010101010001010001000001010100010000010101000100000101000100010101000100010000010101,
  0x10000010000000000000100010000000001010000000101000100010100010000000100010000000101010101000101000100000101010001000001010100010000010101010001010100000001000001010101,
  0x1000001000000000000010001000000000101000000010100010000010001000000010001000000010101010100010101010000010101000100000101010001000001010100000101010000010100000101010001,
  0x100000001000001000100000000010100000001010001000000000100000001010100000001010001010001010101000001010100010000010101000100000101010001010101000001000000010101000101,
  0x10000000100000100010000000001010000000001000100000001010000000101000000000101000101000101010101000101010001000001010100010000010101000100010100000100010001010100010001,
  0x1000000010000010001000000000101000000000000010000000101000000010100010000010100010000010101010101010101000100000101010001000001010100010000010000010001010101010001000001,
  0x1000000000101000000000100000001010101010100010100010001010001010000010000010100000000010001010000010001010100000001010001000100010101000101000101000100000101000000000100,
  0x10101000000010000000101010101010001010001000100000101000001010001010000000001000101000000000101010000010101000100010001010100010100010100010000000100000000010100,
  0x1010100000001000000000101010101000101000100010001010100000101000101000000000000010100000001010101000001000100010001000101010001010001010001000000010000000001010100,
  0x101010000000100000000000101010100010100010001000101010000010100010100000000000101010000000100010100000100010001000100010101000101000101000100000001010000000101010000,
  0x10101000000010000000000000101010001010101000100010100000001010001010000000000010101000000010001010000010001010100010001010000010100010101010000000101000000010101000000,
  0x1010100000000000000000000010101000101010100010001010001000101000101000000000001010000000001000101000001000101010001000101000101010001010100000000010100010001010100000000,
  0x1010000000001000000000001000100010101010101000101000100010100010100000000000101000000000100010100000100010101000100010100010001000101010001000001010001000101010000000000,
  0x100000000010001010101010001000001000101010000000101010000000001000000010100010101000101000000010101000001000000010100010101000001010101000001010001000001000100000100,
  0x10000000000000101010101010100000100010001000000010101000000000100010001010001010000010100000001010100000100010001010001010000000101010101000101000100000100010000010000,
  0x1000000000000010101010101000000010001000100000001010101000000010001000101000101000001010000000100010000010001010101000101000000010101010100010100010000000001000001000100,
  0x1010101010100010001000100010000000101010100000001000100000100010100000101000000010001000001000101010100010100000101010101010000010001000000010100000100010000,
  0x100010101010001010100010001000000010101010000000100010000000001010000010100000001000101000100010101000001010000010101010101000001000100000001010000010001000100,
  0x10000010101000101010001000100000101010101000000010001000000000101000001010000000100010100010001010100000101000001010001010100000101010000000101000001000100010000,
  0x1000000010100010101010100010000010001010100000001000100000000010100000101000100010001010000000101010000010100000101000101010000010101000000010100010100010001000000,
  0x1010100010101000001010000010000000000010000010000010000010000000101010001000101000101010000000100000100010101000100000001010101010100010001010000000101000100000100000100,
  0x1010001010101000101000001000000000001000001000001000000000000010101010100010100010001000000010001010001010100000000000101010101010001000101000000010100010000010000010100,
  0x1000101010101010100000100000000000100000000000100000001000001010101000001010001000100000001000101000101010000010000010101010001000100010101000001010001000001000001010000,
  0x10101010101010000010000010000010000000000010000000100000101010100000101000100010000000100010100010101000001000001010101000000010001010101000101000100000100000101000000,
  0x1010101010100000001000001010001000000000001000000010000010101010000000100010001000100010001010000010100000100010101010100000001000101010100010100010000000000010100000100,
  0x1010101010001000100000101000100000000000000000001000001010101000000010001000100010101000101000000010000010001010101010000000100010101010001010001000000010001010000010000,
  0x1010101000101010000010100000000000000000100000100000100010100000001010100010001010000010100000001000001000101010101000000010101010101000100000100000001010101000001000000,
  0x101010000010000010001000001010101000001000000000000000100000100010101010101000100000000000101010000010100010001010000010100010100010000000001010100010101000100000101,
  0x10101000000000001000100010101010100000000000000000001010000010001000101010100010100000000010100000001010001010101000001010001010001000000000101010001000100010000010101,
  0x1010100000000000100010001000101010000000100000000000100000001000100010101010001010100000001010000000101000101000100000101000101000100000001010101000100000001000001010101,
  0x1010000000001010001000100000101000000010100000000010000000100010001000101000101010100000101000000010100010100000000010100010100010000000101010100010000010100000101010001,
  0x1000000000101000100010000010100000001010100000001000000010001000100000100010101010100010100000000010001010000010001010001010001000000010100010001000001010000010101000101,
  0x10101010001000001000000000101010100000100000000000100010000010001010101010101010000000000000101000001010101000101000000000001010001000100000101010001010100010001,
  0x1010100000100000100010000010101010000010000000000010001000001000101010101010001000000000001010100000101000100010100000100000101000100010000010101000101010001000001,
  0x1010000010000010001010001000100010000010000000101000001010101010001010001000000000000000000010001010101000000010000000101010100000101000100010001000001010101000100000101,
  0x1000001000001000101000100010001000001000100010100000100010101000101010100000000000000000001000100010100000001010000010101010000010100010000000100000101010100010000010101,
  0x100000101010100010001000100000100010001010000010000010100010101010000000000000100000100010000010000000101010001010101000001010001000000010000010101000001000001010101,
  0x10000010100010001000100010000010001000101000001000001010001010101010000000000010000010001000000000000010101010101010100000001000100000001000001010100010100000101010001,
  0x1000001010000000100010001010001000100010000000100000101000101010101010000000001000001000100000000000001010101000101010000000100010000000101000101010001000000010101000101,
  0x101000001010001000101000100010001000000010000010100010101010101000000000100000000010000000001000101010100000101000000010101000000010100010101000100000001010100010001,
  0x10100000100000100010100010001000100000101000001010000010101010100010000010000000001000000000100010101010000000100000001010100000001010001010100010000010101010001000001,
  0x1010000010100000100000101000001010100000001010001010101000000010000000100000000010100000100000001000100010001010100010001000101000000010100000100000101010101000100000101,
  0x1000001010001010000010100000101010000000001000101010101000001000000000000000001010100010000000100010001000101000001000100010100000001010001010000010101000100010000010101,
  0x101000101000001010000010101000000000100010101010101000100000000000000000101010001000000010000000100010100010100010001010000000101000100000001010100010001000001010101,
  0x10100010100000101000001000100000000010101010101010100010000000000000000010101000000000001000001010001010001000001000101000100010100010000000101010001000100000101010001,
  0x1010001010000010100000100000000000001010101010101010001000000000000010001010100000000000100000100000101000100010100010100010001010001000000010101000100000000010101000101,
  0x1000101000001010000010000010000000101010001010101000101000000000001000101010000000000010000010000010100010001000001010001000101000100000001010100010000010001010100010001,
  0x10100000101000001000001010000010101000001010100010101000000000100000101000000000101000001000000010001000100010101000100010000010000000101010001000001010101010001000001]

def rows (i : Fin 85) : ℕ := words[i.val]'(by exact i.isLt)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem checked : Conference (Wide.entry rows) := by
  apply Wide.verify <;> decide +kernel

end Verma85

theorem value_171_173 : IsBookRamsey 171 173 689 :=
  Board.from_conference (n := 173) Board.available4 Verma85.checked (by decide) (by decide)
    (by decide) (by decide)

theorem value_183_185 : IsBookRamsey 183 185 737 :=
  Board.from_conference (n := 185) Board.available8 Mathon.checked (by decide) (by decide)
    (by decide) (by decide)

theorem KTwo.value_22 : KTwo.IsRamsey 22 86 :=
  KTwo.of_conference Verma85.checked (by decide) (by decide)

end Book

/-!
# A conference matrix of order 186 and its 185-vertex descendant

Brouwer's table attributes the existence of a conference graph of
order 185 to Jose Yip Zheng Ho. The matrix here was found independently
by searching six circulant blocks per row with a multiplier of order 5.

Number the coordinates 6a+2t+s for a in Z/31, t in Z/3, and s in {0,1}.
Write z = 25^t (a-b) modulo 31 for a pair of coordinates at a and b.
Four functions f,g,u,v of z are constant on the orbits of multiplication
by 2. Their values at orbit representatives are

     z      0   1   3   9  27  19  26
     f      0  -1   1   1  -1   1   1
     g     -1  -1   1   1   1   1  -1
     u      1  -1   1  -1   1   1  -1
     v      1   1  -1   1   1  -1  -1

Within group t use the block [f(z),g(z); g(-z),-f(z)]. From group t
to t+1 use [-u(z),v(z); u(z),v(z)], completing the reverse by transpose.
Only the six rows at a=0 are stored. A byte is one for a minus sign,
zero otherwise. Simultaneous translation increments a, rotating each
row by six bytes. Switching signs to make row zero positive and deleting
its coordinate yields the graph whose parameters are checked below.
-/

namespace Book
namespace Ridge185

private def seed (t : ℕ) : ℕ :=
  match t with
  | 0 => 0x10000000101010000000101010001010000010000000101000100000000010001010000000101010000010000000101000100000000000100000000000101000100010001010000000101000100000101010000010000010001010000000101010001010000000100000000000101010000000100000000000101000100000101000100010000010001010001010000000101010000000101000100010000010001000101010000010000010001010000010001000100010100
  | 1 => 0x10100010000010100010000000001000100010100010000010100010101000001000100000001000100010100010000010100010101010100010101010101010100000001000100010101010100000001000100000000000001010100010000000001000100010100010101000001000100010100010101010101010100010101010100000000000001000001000100000001000100010101010100000000000001000001000100000000000001000000000001000000000001
  | 2 => 0x10100000001010100000001010001000001010100000001000001010100010001000001000000000001010100000001000001010100000001010100000100010100010001000001000100010100000000000001010100000100010100000001010001000001000001010100000000000001000001010100000100010100000100010100010100000100010001000001000000000001000100010100010100000100000000000001010100000100010100000100000101000001
  | 3 => 0x10001000000010001000000010101000101010001000000000100000101010101000101000101010101010001000000000100000101000100000101000000010000010101000101000000010000000101010101010001000000010001000000010101000101000100000101000101010101000100000101000000010000000000010000010001000000010101000101000101010101000000010000010001000000000101010101010001000000010001000000000000010000
  | 4 => 0x10000000000010000000101000001000000010000000000010101000101000001010101000000000000010000000000010101000000010101000001000101000101000001000001000101010101000000010000010100000000010000000101000001000000010101010101000000000000010101000001000101000001000101010000010100000101000001010101000000000001000101010000010100010101000000010000010100010000010100010000010001
  | _ => 0x10101010001010101010001000100000000010101010001010000000100000100000000000001010001010101010001010000000100010000000100010000000100000100000000010000000100000001010001010001010101010101010001000100000000010000000100000001010001010000000100010000000100010000000100010001010101000100000000000001010001010000000100010001010101000001010001010001010101010001010101000100000000

private def mask : ℕ := (2^1488 - 1) / 255

private def raw (i : ℕ) : ℕ :=
  (seed (i % 6) <<< (48 * (i / 6))) % (2^1488 - 1)

def word (i : Fin 185) : ℕ :=
  let a := i.val + 1
  (raw a ^^^ seed 0 ^^^ (Wide.digit (seed 0) a * mask)) >>> 8

set_option maxRecDepth 35000
set_option maxHeartbeats 8000000

private theorem size : ∀ i, word i >>> (8*185) = 0 := by decide +kernel
private theorem diag : ∀ i, Wide.digit (word i) i.val = 0 := by decide +kernel
private theorem weight : ∀ i, 2*(word i % 255)+1 = 185 := by decide +kernel

/-- Each bounded computation checks at most one fifth of the row pairs. -/
private def atRow (a : Fin 5) (i : Fin 37) : Fin 185 :=
  ⟨37 * a.val + i.val, by omega⟩

private def pair (i j : Fin 185) : Prop :=
  Wide.digit (word i) j.val ≤ 1 ∧
  Wide.digit (word i) j.val = Wide.digit (word j) i.val ∧
  (i ≠ j → 2*((word i ^^^ word j)%255)+1 = 185+4*Wide.digit (word i) j.val)

private def checks (a : Fin 5) : Prop := ∀ i j, pair (atRow a i) j

private theorem check0 : checks 0 := by unfold checks pair; decide +kernel
private theorem check1 : checks 1 := by unfold checks pair; decide +kernel
private theorem check2 : checks 2 := by unfold checks pair; decide +kernel
private theorem check3 : checks 3 := by unfold checks pair; decide +kernel
private theorem check4 : checks 4 := by unfold checks pair; decide +kernel

private theorem checked (i j : Fin 185) : pair i j := by
  have full (a : Fin 5) : checks a := by
    rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact check0
    · exact check1
    · exact check2
    · exact check3
    · exact check4
  let a : Fin 5 := ⟨i.val / 37, by omega⟩
  let b : Fin 37 := ⟨i.val % 37, by omega⟩
  have h : atRow a b = i := by
    apply Fin.ext
    simp only [atRow, a, b]
    omega
  exact h ▸ full a b j

theorem conference : Conference (Wide.entry word) :=
  Wide.verify word (by decide) size (fun i j => (checked i j).1) diag
    (fun i j => (checked i j).2.1) weight (fun i j => (checked i j).2.2)

end Ridge185

theorem value_185_187 : IsBookRamsey 185 187 745 := by
  have hb := Board.border_ok Ridge185.conference (by rw [Fintype.card_fin]; decide)
  exact (Compact.of_border hb).exact_value (n := 187)
    (by rw [Fintype.card_option,Fintype.card_fin]) (by decide) (by decide)

theorem value_369_371 : IsBookRamsey 369 371 1481 := by
  have h := of_conference Ridge185.conference (by rw [Fintype.card_fin]; decide)
  rw [Fintype.card_fin] at h
  exact h

end Book

/-!
# Weight five at every Hadamard order at least eight

The seeds have 31, 41 and 51 points. The first is the projective plane
of order five. The others use translates of signed graphs on 8 and 10
vertices. Glue the seeds at one point, using the decomposition of
K₁₀,₁₀ proved in Book.PlaneFamily.
-/

namespace Book.Tile.Plane

/-- The number of points away from the joining point is a multiple of 2r. -/
abbrev Many (r m : ℕ) : Prop := Possible r (m*(2*r)+1)

theorem Many.shape {r m : ℕ} (h : Many r m) {I : Type} [Fintype I]
    (size : Fintype.card I = 2*r) : Join.Shape r I m := by
  obtain ⟨T,C,_,_,W,ht,h⟩ := h
  let e : T ≃ Join.Points I (Fin m) :=
    Fintype.equivOfCardEq (by simp [Join.Points, ht, size])
  exact ⟨Fin m, C, inferInstance, inferInstance, _, Fintype.card_fin _, h.transport e⟩

theorem Many.add {r m n : ℕ} (h : Many r m) (k : Many r n) (b : Bridge2 r) :
    Many r (m+n) := by
  obtain ⟨I,E,_,_,V,size,g⟩ := b
  obtain ⟨X,C,_,_,W,hx,t⟩ := Join.Shape.add (h.shape size) (k.shape size) g
  exact ⟨Join.Points I X, C, inferInstance, inferInstance, W, by simp [Join.Points, hx, size], t⟩

theorem Many.plus_mul {r m n : ℕ} (h : Many r m) (k : Many r n) (b : Bridge2 r)
    (a : ℕ) : Many r (m+n*a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.add k b

end Book.Tile.Plane

namespace Book.Tile.Five

open Plane

/-- In the off-diagonal blocks use 2I−J, and inside the two parts
give the matching opposite signs. -/
def signed (i j : Fin 8) : ℤ :=
  if i.val/4 = j.val/4 then
    if i.val/2 = j.val/2 ∧ i ≠ j then if i.val < 4 then 1 else -1 else 0
  else if i.val%4 = j.val%4 then 1 else -1

theorem good : Good 5 signed := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The twenty edge differences up to sign cover the nonzero classes. -/
def label (i : Fin 8) : ZMod 41 :=
  ([0,1,2,4,16,24,32,38] : List (ZMod 41)).getD i.val 0

theorem seed31 : Many 5 3 := seed 5 1 (by decide) (by decide) (by decide)

set_option maxHeartbeats 1000000 in
theorem seed41 : Many 5 4 := by
  let e : Fin 8 ↪ ZMod 41 := ⟨label, by unfold Function.Injective; decide +kernel⟩
  have cover : ∀ d : ZMod 41, d ≠ 0 → ∃ i j, signed i j ≠ 0 ∧ e j - e i = d := by
    unfold e
    decide +kernel
  have unique : ∀ i j a b, signed i j ≠ 0 → signed a b ≠ 0 →
      e j - e i = e b - e a → i = a := by
    unfold e
    decide +kernel
  exact ⟨ZMod 41, ZMod 41, inferInstance, inferInstance, _,
    by simp, cyclic_at (by decide) good e cover unique⟩

/-- A symmetric two-circulant array on ten vertices. Its diagonal
blocks are signed five-cycles. -/
def signed10 (i j : Fin 10) : ℤ :=
  if i.val/5 = j.val/5 then
    let d := (j.val+5-i.val)%5
    if d = 2 ∨ d = 3 then if i.val < 5 then -1 else 1 else 0
  else
    let d := (if i.val < 5 then j.val-i.val else i.val-j.val)%5
    if d = 4 then 1 else if d = 0 ∨ d = 2 then -1 else 0

theorem good10 : Good 5 signed10 := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def label10 (i : Fin 10) : ZMod 51 :=
  ([0,16,1,30,36,39,41,3,49,7] : List (ZMod 51)).getD i.val 0

set_option maxHeartbeats 1000000 in
theorem seed51 : Many 5 5 := by
  let e : Fin 10 ↪ ZMod 51 := ⟨label10, by unfold Function.Injective; decide +kernel⟩
  have cover : ∀ d : ZMod 51, d ≠ 0 → ∃ i j, signed10 i j ≠ 0 ∧ e j - e i = d := by
    unfold e
    decide +kernel
  have unique : ∀ i j a b, signed10 i j ≠ 0 → signed10 a b ≠ 0 →
      e j - e i = e b - e a → i = a := by
    unfold e
    decide +kernel
  exact ⟨ZMod 51, ZMod 51, inferInstance, inferInstance, _,
    by simp, cyclic_at (by decide) good10 e cover unique⟩

/-- Glue the three seeds to cover every order 10k+1 with k ≥ 3. -/
theorem many (k : ℕ) (hk : 3 ≤ k) : Many 5 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | large
    · exact seed31
    · exact seed41
    · exact seed51
    · have step := (ih (k-3) (by omega) (by omega)).add seed31 bridge5
      rwa [Nat.sub_add_cancel hk] at step

theorem all (u : ℕ) (hu : 2 ≤ u) : Possible 5 (20*u-9) := by
  rw [show 20*u-9 = (2*u-1)*(2*5)+1 by omega]
  exact many _ (by omega)

end Book.Tile.Five

namespace Book

/-- The weight-five family has no additional congruence restriction on u. -/
theorem five_exact {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 2 ≤ u) (hc : Fintype.card X = 4*u) :
    let n := u*(20*u-9)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) :=
  (Tile.Five.all u hu).lift h (by omega) hc (by omega) (by omega)

/-- A prime-power specialization using a Paley Hadamard matrix of order q+1. -/
theorem five_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (hl : 7 ≤ p^e) :
    let q := p^e
    let n := (q+1)/4 * (5*q-4) + 1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have s := Tile.Five.all ((p^e+1)/4) (by omega)
  rw [show 20*((p^e+1)/4)-9 = (p^e-1)*5+1 by omega] at s
  dsimp only
  rw [show 5*p^e-4 = (p^e-1)*5+1 by omega]
  exact Tile.Plane.field_lift p e hp he hq (by decide) s

/-- Powers of three here never satisfy the congruence q ≡ 1 modulo 6
that was needed for repeating only projective planes. -/
theorem five_joint_odd_powers (j : ℕ) :
    let q := 3^(2*j+3)
    let n := (q+1)/4 * (5*q-4) + 1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := 3^(2*j+3)
  let n := (q+1)/4 * (5*q-4) + 1
  have eq : q % 72 = 27 := by
    have sq : ∀ j : ℕ, 3^(2*j+3)%72 = 27 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 2*k.succ+3 = 2*k+3+2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    exact sq j
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+3)
    (Nat.lt_pow_self (by decide : 1 < 3))
  have lo : 5*q-4 ≤ (q+1)/4 * (5*q-4) := by
    simpa using Nat.mul_le_mul_right (5*q-4) (show 1 ≤ (q+1)/4 by omega)
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show (q+1)/4%2 = 1 by omega,
      show (5*q-4)%2 = 1 by omega]
  have mod9 : (4*n-3)%9 = 6 := by
    have shape : 4*n-3 = (q+1)*(5*q-4)+1 := by
      unfold n
      rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
      omega
    rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 1 by omega,
      show (5*q-4)%9 = 5 by omega]
  obtain ⟨hb,hk⟩ := five_prime_power 3 (2*j+3) (by decide) (by omega)
    (by change q%4 = 3; omega) (by change 7 ≤ q; omega)
  exact ⟨show j < n by unfold n; omega, ev, hb, hk (Or.inr mod9)⟩

theorem value_152_154 : IsBookRamsey 152 154 613 :=
  (five_prime_power 11 1 (by decide) (by decide) (by decide) (by decide)).1

theorem value_916_918 : IsBookRamsey 916 918 3669 :=
  (five_joint_odd_powers 0).2.2.1

theorem KTwo.value_918 : KTwo.IsRamsey 918 3669 :=
  (five_joint_odd_powers 0).2.2.2

end Book

/-!
# A difference construction with unequal weights

Start with an orthogonal signed array A, allowing different row norms.
Assign a group label f i and a balanced sign vector v i to each row.
Every directed edge i → j with nonzero entry accounts for difference
f j − f i. A single negative loop supplies the zero difference.

Translating this array over the label group yields a symmetric sign
matrix. Its row products at distinct group elements vanish. Within a
group the remaining test is a weighted sum over the sign vectors, with
the squared row norms of A as the weights.
-/

namespace Book.Walsh

open Finset
variable {G I X : Type} [AddCommGroup G] [Fintype I] [Fintype X]

/-- The hypotheses can be checked entirely on the generating array.
The group labels need only be injective along edges. -/
structure Kit (A : I → I → ℤ) (f : I → G) (v : I → X → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  signs : ∀ i j, A i j ≠ 0 → Sign (A i j)
  loop : ∃ i, A i i = -1
  ortho : ∀ i j, i ≠ j → dot A i j = 0
  cover : ∀ d : G, ∃ i j, A i j ≠ 0 ∧ f j - f i = d
  unique : ∀ i j a b, A i j ≠ 0 → A a b ≠ 0 → f j - f i = f b - f a → i = a
  signV : ∀ i x, Sign (v i x)
  balanced : ∀ i, (∑ x, v i x) = 0
  orthV : ∀ i j, i ≠ j → (∑ x, v i x * v j x) = 0
  energy : ∀ x y, x ≠ y → (∑ i, dot A i i * (v i x * v i y)) ≤ 0

namespace Kit

variable {A : I → I → ℤ} {f : I → G} {v : I → X → ℤ} (h : Kit A f v)

section Matrix

variable [DecidableEq G]

/-- A row of group x uses the translated copy with translation x−f i. -/
def mat (A : I → I → ℤ) (f : I → G) (v : I → X → ℤ) (a b : G × X) : ℤ :=
  ∑ i, ∑ j, if a.1 - f i = b.1 - f j then A i j * (v i a.2 * v j b.2) else 0

omit [DecidableEq G] in
private theorem diff {a b c d : G} : a - c = b - d ↔ d - c = b - a := by
  constructor
  · intro e
    calc
      d - c = d + (a-c) - a := by abel
      _ = b - a := by rw [e]; abel
  · intro e
    calc
      a - c = a + (d-c) - d := by abel
      _ = b - d := by rw [e]; abel

include h

theorem entry (a b : G × X) (i j : I) (nz : A i j ≠ 0)
    (e : f j - f i = b.1 - a.1) :
    mat A f v a b = A i j * (v i a.2 * v j b.2) := by
  classical
  have zero (k l : I) (hne : k ≠ i ∨ l ≠ j) :
      (if a.1 - f k = b.1 - f l then A k l * (v k a.2 * v l b.2) else 0) = 0 := by
    split
    · next eq =>
        by_cases z : A k l = 0
        · simp [z]
        have de := (diff.mp eq).trans e.symm
        rcases hne with hk | hl
        · exact (hk (h.unique _ _ _ _ z nz de)).elim
        · have rev : f k - f l = f i - f j := by rw [← neg_sub, de, neg_sub]
          exact (hl (h.unique l k j i (by rwa [h.symm]) (by rwa [h.symm]) rev)).elim
    · rfl
  unfold mat
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · exact ite_eq_left (diff.mpr e)
    · exact fun l _ hl => zero i l (Or.inr hl)
    · simp
  · exact fun k _ hk => sum_eq_zero fun l _ => zero k l (Or.inl hk)
  · simp

theorem valid : Valid (mat A f v) := by
  constructor
  · intro a b
    obtain ⟨i,j,nz,e⟩ := h.cover (b.1 - a.1)
    have rev : f i - f j = a.1 - b.1 := by rw [← neg_sub, e, neg_sub]
    rw [h.entry a b i j nz e, h.entry b a j i (by rwa [h.symm]) rev, h.symm, mul_comm (v i _)]
  · intro a b _
    obtain ⟨i,j,nz,e⟩ := h.cover (b.1 - a.1)
    rw [h.entry a b i j nz e]
    rcases h.signs i j nz with ha | ha <;> rcases h.signV i a.2 with hu | hu <;>
      rcases h.signV j b.2 with hw | hw <;> rw [ha,hu,hw] <;> unfold Sign <;> decide

theorem diag (a : G × X) : mat A f v a a = -1 := by
  obtain ⟨i,e⟩ := h.loop
  rw [h.entry a a i i (by omega) (by simp), e]
  rcases h.signV i a.2 with u | u <;> rw [u] <;> decide

omit h in
private theorem against (a : G × X) (z : G) (g : X → ℤ) :
    (∑ t, mat A f v a (z,t) * g t) =
      ∑ i, ∑ j, if a.1 - f i = z - f j then
        A i j * v i a.2 * (∑ t, v j t * g t) else 0 := by
  simp only [mat, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases e : a.1 - f i = z - f j
  · simp only [e, ↓reduceIte, mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  · simp [e]

private theorem projection (b : G × X) (z : G) (j : I) :
    (∑ t, v j t * mat A f v b (z,t)) = (Fintype.card X : ℤ) *
      ∑ k, if b.1 - f k = z - f j then A k j * v k b.2 else 0 := by
  classical
  simp_rw [fun t => mul_comm (v j t) (mat A f v b (z,t))]
  rw [against, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single j]
  · have sq (t : X) : v j t * v j t = 1 := by
      rcases h.signV j t with u | u <;> rw [u] <;> decide
    simp only [sq, sum_const, card_univ, nsmul_eq_mul, mul_one]
    split <;> ring
  · intro i _ ne
    rw [h.orthV i j ne]
    simp
  · simp

variable [Fintype G]

theorem rows (a : G × X) : row (mat A f v) a = 0 := by
  unfold row
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro z _
  simpa [h.balanced] using (against (A := A) (f := f) (v := v) a z (fun _ => 1))

omit h in
private theorem collapse (a b : G × X) (i j : I) :
    (∑ z, if a.1 - f i = z - f j then
      A i j * v i a.2 * ((Fintype.card X : ℤ) *
        ∑ k, if b.1 - f k = z - f j then A k j * v k b.2 else 0) else 0) =
    (Fintype.card X : ℤ) * ∑ k, A i j * A k j *
      (if b.1 - f k = a.1 - f i then v i a.2 * v k b.2 else 0) := by
  rw [sum_eq_single (a.1 - f i + f j)]
  · simp only [add_sub_cancel_right, ↓reduceIte, mul_sum]
    apply sum_congr rfl
    intro k _
    split <;> ring
  · intro z _ nz
    have ne : a.1 - f i ≠ z - f j := fun e => nz (by rw [e, sub_add_cancel])
    simp [ne]
  · simp

/-- Products of rows from different groups vanish. The diagonal group
uses precisely the weighted expression in the kit. -/
theorem gram (a b : G × X) :
    dot (mat A f v) a b = (Fintype.card X : ℤ) *
      ∑ i, dot A i i * (if b.1 = a.1 then v i a.2 * v i b.2 else 0) := by
  classical
  unfold dot
  rw [Fintype.sum_prod_type]
  simp_rw [fun z => against (A := A) (f := f) (v := v) a z (fun t => mat A f v b (z,t)),
    h.projection]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [fun j => collapse (A := A) (f := f) (v := v) a b i j]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single i]
  · simp
  · intro k _ ne
    have eq := h.ortho i k ne.symm
    unfold dot at eq
    rw [eq, zero_mul]
  · simp

theorem nonpos (a b : G × X) (ne : a ≠ b) : dot (mat A f v) a b ≤ 0 := by
  rw [h.gram]
  by_cases e : b.1 = a.1
  · have ne' : a.2 ≠ b.2 := fun p => ne (Prod.ext e.symm p)
    simp only [e, ↓reduceIte]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.energy _ _ ne')
  · simp [e]

end Matrix

variable [Fintype G]
include h

theorem joint_lower {n : ℕ} (card : Fintype.card G * Fintype.card X + 4 = 4*n) :
    (∀ m, m < 4*n-3 → ¬ Forces m (n-2) n) ∧
    (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) := by
  classical
  have hc : Fintype.card (G × X) + 4 = 4*n := by rw [Fintype.card_prod, card]
  refine ⟨?_, KTwo.regular_lower h.valid h.diag h.rows h.nonpos hc⟩
  intro m hm
  apply witness h.valid _ _ (by omega)
  · intro a b hab ht
    have e := four_pages h.valid hab ht
    rw [h.rows, h.rows, h.diag, h.diag] at e
    have d := h.nonpos a b hab
    omega
  · intro a b hab ht
    have e := four_pages h.valid hab ht
    rw [h.rows, h.rows, h.diag, h.diag] at e
    have d := h.nonpos a b hab
    omega

theorem exact_value {n : ℕ} (card : Fintype.card G * Fintype.card X + 4 = 4*n)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) :=
  ⟨gap_two_upper _ hn he, (h.joint_lower card).1⟩

end Kit
end Book.Walsh

/-!
# A signed array for 47 groups of size 16

The small array has a negative loop, three isolated edges, and the
eight-vertex signed graph of weight five. Its last twenty edges account
for every nonzero difference in ℤ/47 up to sign except 4, 8 and 20.
The three isolated edges provide these differences. Among the fifteen
nonconstant Walsh rows the first seven thus have weight one and the
last eight have weight five.
-/

namespace Book.Walsh

/-- Nonconstant Walsh rows, in binary order. A set bit denotes −1. -/
def vectors16 (i : Fin 15) (x : Fin 16) : ℤ :=
  let m := ([43690,52428,26214,61680,23130,15420,38550,65280,21930,13260,39270,4080,42330,49980,27030] : List ℕ).getD i.val 0
  if m.testBit x.val then -1 else 1

namespace Case189

def pattern (i j : Fin 15) : ℤ :=
  if i.val = 0 ∧ j.val = 0 then -1
  else if 7 ≤ i.val ∧ 7 ≤ j.val then
    Tile.Five.signed ⟨i.val-7, by omega⟩ ⟨j.val-7, by omega⟩
  else if 1 ≤ i.val ∧ i.val < 7 ∧ 1 ≤ j.val ∧ j.val < 7 ∧
      (i.val-1)/2 = (j.val-1)/2 ∧ i ≠ j then 1
  else 0

def label (i : Fin 15) : ZMod 47 :=
  ([0,0,4,0,8,0,20,0,1,2,4,7,30,16,38] : List (ZMod 47)).getD i.val 0

set_option maxHeartbeats 1800000 in
theorem checked : Kit pattern label vectors16 := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · exact ⟨0, rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Case189
end Book.Walsh

namespace Book

theorem value_187_189 : IsBookRamsey 187 189 753 :=
  Walsh.Case189.checked.exact_value (n := 189) (by simp) (by decide) (by decide)

theorem KTwo.lower_189 : ∀ m, m < 753 → ¬ KTwo.Forces m 189 :=
  (Walsh.Case189.checked.joint_lower (n := 189) (by simp)).2

end Book

/-!
# Translated rank-one blocks with cancellation in pairs

For each shift d choose a signed edge from i(d) to i(-d). The same
ordered pair of indices may be used at several shifts. Pairing terms
of opposite sign proves orthogonality at every nonzero displacement.
All tests use the small index set and the shifts, without expanding
the full two-colouring.
-/

namespace Book.WalshShift
open Finset

variable {G I X : Type} [AddCommGroup G] [Fintype G] [Fintype X]

/-- The last test pairs two edges with a common target with another
two edges at the same relative displacement. The pairing is involutive. -/
structure Kit (i : G → I) (s : G → ℤ) (m : G → G → G) (v : I → X → ℤ) : Prop where
  sign : ∀ d, Sign (s d)
  flip : ∀ d, s (-d) = s d
  loop : s 0 = -1
  signs : ∀ a x, Sign (v a x)
  balanced : ∀ a, (∑ x, v a x) = 0
  ortho : ∀ a b, a ≠ b → (∑ x, v a x * v b x) = 0
  energy : ∀ x y, x ≠ y → (∑ d, v (i d) x * v (i d) y) ≤ 0
  cancel : ∀ d e, d ≠ e → i (-d) = i (-e) →
    let t := m d e
    let u := t - d + e
    i t = i d ∧ i u = i e ∧ i (-t) = i (-u) ∧
      s t * s u = -(s d * s e) ∧ m t u = d

namespace Kit

variable {i : G → I} {s : G → ℤ} {m : G → G → G} {v : I → X → ℤ} (h : Kit i s m v)

/-- The block from group a to group b uses the edge at shift b-a. -/
def mat (i : G → I) (s : G → ℤ) (v : I → X → ℤ) (a b : G × X) : ℤ :=
  s (b.1-a.1) * (v (i (b.1-a.1)) a.2 * v (i (a.1-b.1)) b.2)

include h

theorem valid : Valid (mat i s v) := by
  constructor
  · intro a b
    have hs : s (a.1-b.1) = s (b.1-a.1) := by rw [← neg_sub, h.flip]
    simp only [mat, hs, mul_comm (v (i (a.1-b.1)) b.2)]
  · intro a b _
    unfold mat
    rcases h.sign (b.1-a.1) with hs | hs <;>
      rcases h.signs (i (b.1-a.1)) a.2 with ha | ha <;>
      rcases h.signs (i (a.1-b.1)) b.2 with hb | hb <;>
      rw [hs, ha, hb] <;> unfold Sign <;> decide

theorem diag (a : G × X) : mat i s v a a = -1 := by
  simp only [mat, sub_self, h.loop]
  rcases h.signs (i 0) a.2 with e | e <;> rw [e] <;> decide

theorem rows (a : G × X) : row (mat i s v) a = 0 := by
  rw [row, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro z _
  simp only [mat, ← mul_sum, h.balanced, mul_zero]

private theorem norm (a : I) : (∑ x, v a x * v a x) = (Fintype.card X : ℤ) := by
  have t (x : X) : v a x * v a x = 1 := by
    rcases h.signs a x with e | e <;> rw [e] <;> decide
  simp [t]

private def block (i : G → I) (s : G → ℤ) (v : I → X → ℤ) (x y : X) (d e : G) : ℤ :=
  s d * s e * (v (i d) x * v (i e) y) * (∑ t, v (i (-d)) t * v (i (-e)) t)

omit h in
private theorem decompose (a b : G × X) :
    dot (mat i s v) a b = ∑ z, block i s v a.2 b.2 (z-a.1) (z-b.1) := by
  rw [dot, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  simp only [mat, block, neg_sub, mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private theorem same (x y : X) (d : G) :
    block i s v x y d d = (Fintype.card X : ℤ) * (v (i d) x * v (i d) y) := by
  rw [block, h.norm]
  rcases h.sign d with hs | hs <;> rw [hs] <;> ring

private theorem different (a b : G × X) (ne : a.1 ≠ b.1) :
    dot (mat i s v) a b = 0 := by
  classical
  let f (z : G) := block i s v a.2 b.2 (z-a.1) (z-b.1)
  let partner (z : G) := if i (-(z-a.1)) = i (-(z-b.1))
    then m (z-a.1) (z-b.1) + a.1 else z
  have paired (z : G) : partner (partner z) = z ∧ f z + f (partner z) = 0 := by
    by_cases eq : i (-(z-a.1)) = i (-(z-b.1))
    · have hd : z-a.1 ≠ z-b.1 := fun e => ne (sub_right_inj.mp e)
      obtain ⟨ht,hu,hk,hs,hm⟩ := h.cancel _ _ hd eq
      let t := m (z-a.1) (z-b.1)
      let u := t - (z-a.1) + (z-b.1)
      have hw : partner z = t + a.1 := ite_eq_left eq
      have ha : partner z - a.1 = t := by rw [hw,add_sub_cancel_right]
      have hb : partner z - b.1 = u := by rw [hw]; unfold u; abel
      constructor
      · change (if i (-(partner z-a.1)) = i (-(partner z-b.1))
              then m (partner z-a.1) (partner z-b.1) + a.1 else partner z) = z
        rw [ha,hb,ite_eq_left hk,hm,sub_add_cancel]
      · change block i s v _ _ _ _ + block i s v _ _ _ _ = 0
        rw [ha,hb]
        unfold block
        rw [eq, hk, h.norm, h.norm, hs, ht, hu]
        ring
    · have hp : partner z = z := ite_eq_right eq
      have hz : f z = 0 := by
        unfold f block
        rw [h.ortho _ _ eq, mul_zero]
      exact ⟨by rw [hp,hp], by rw [hp,hz,zero_add]⟩
  let p : G ≃ G := ⟨partner,partner,fun z => (paired z).1,fun z => (paired z).1⟩
  have total : (∑ z, f z) + (∑ z, f (p z)) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun z _ => (paired z).2
  rw [Equiv.sum_comp p f] at total
  rw [decompose]
  change ∑ z, f z = 0
  omega

theorem nonpos (a b : G × X) (ne : a ≠ b) : dot (mat i s v) a b ≤ 0 := by
  by_cases he : a.1 = b.1
  · have hn : a.2 ≠ b.2 := fun e => ne (Prod.ext he e)
    rw [decompose]
    simp only [he, h.same, ← mul_sum]
    have hsum : (∑ z, v (i (z-b.1)) a.2 * v (i (z-b.1)) b.2) =
        ∑ d, v (i d) a.2 * v (i d) b.2 :=
      Equiv.sum_comp (Equiv.subRight b.1) (fun d => v (i d) a.2 * v (i d) b.2)
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.energy _ _ hn)
  · rw [h.different a b he]

theorem joint_lower {n : ℕ} (card : Fintype.card G * Fintype.card X + 4 = 4*n) :
    (∀ m, m < 4*n-3 → ¬ Forces m (n-2) n) ∧
    (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) := by
  classical
  have hc : Fintype.card (G × X) + 4 = 4*n := by rw [Fintype.card_prod, card]
  refine ⟨?_, KTwo.regular_lower h.valid h.diag h.rows h.nonpos hc⟩
  intro m hm
  apply witness h.valid _ _ (by omega)
  · intro a b hab ht
    have e := four_pages h.valid hab ht
    rw [h.rows, h.rows, h.diag, h.diag] at e
    have d := h.nonpos a b hab
    omega
  · intro a b hab ht
    have e := four_pages h.valid hab ht
    rw [h.rows, h.rows, h.diag, h.diag] at e
    have d := h.nonpos a b hab
    omega

theorem exact_value {n : ℕ} (card : Fintype.card G * Fintype.card X + 4 = 4*n)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) :=
  ⟨gap_two_upper _ hn he, (h.joint_lower card).1⟩

end Kit
end Book.WalshShift

/-!
# A signed difference array for 67 groups of size 16

The array has a negative loop on label 0, an edge from 1 to 2 at
shift 29, and a 4-cycle on labels 3 through 6 with potentials
(0,21,65,40) and just the closing edge negative.

For the remaining eight labels (numbered locally from 0), S(d,r)
takes j to j xor d with sign (-1)^(j·r) in three binary coordinates.
The array on these labels is
  S(1,0) + S(2,1) + S(4,3) + (z + 1/z)S(7,5) + (z - 1/z)S(3,5).
The five matrices pairwise anticommute. Only the last one squares to
-I. Thus this self-adjoint array squares to 7I. Add the destination
potential minus the source potential to every exponent, using
(0,9,41,2,5,24,55,12). Each shift modulo 67 now occurs exactly once.

The byte at shift d encodes the source index in bits 0 to 3, a minus
sign in bit 4 and the rank among edges with the same target in bits 5
to 7. For a pair (d,e) of shifts with common target, byte 7d+rank(e)
in the second table gives the first shift of its cancelling pair.
Lean verifies the tables directly, including every cancellation.
-/

namespace Book.WalshShift.Case269

private def tags : ℕ := 0xdadbaabb8bce98be686e4edc2edddcc9cba98cb82498246e25a7138a029da96d99784c483c0149160906ad257d035d4b2c6d0c3819871e674a273b1a0b473a271a1710
private def pairs : ℕ := 0x40a274004070008323e133f0802000a270242070600323e130641060800133f413200382b0c393b382d2f000f3a1f2136002b0c39363d1f210f002d2f3c36380c002b3b3d363d392b003d0c00301012341e203b38392b3b000c00111823251416001e2010123037002431241c0e1a003f411306083e220022331c0e1a1e2000373410123c00213a2d210f0000000000002c3c1f003a1f2f0f0000000000002e0c3638003b3d390000000000001705000901030b0d000000000015000a07004042020400000000000000231600161835110e003322331c1a142514001835110e310031241c1a0f3c3a002f1f2f371e12300012340f3c3a2d002d21371020301000340000000000000031331a0e0022240000000000190022240e1c31330000000000001b00110014163523250000000000002a3514250025181100000000002800352316230018113f410608003e3234373010200020232518003514163437301e121e002d2f1f213a003c1a31331c22240029090003050b0336383b3d2b39002909010005010d072702040040420501030b0d0029321306413e00410a40420204270032133f083e3f0001030929000b0d024227070a0042010d290509000d400427070a40000b032905090b0000000000000000

private def digit (x j : ℕ) : ℕ := (x >>> (8*j)) % 256
private def tag (x : ZMod 67) : ℕ := digit tags x.val

def idx (x : ZMod 67) : Fin 15 :=
  ⟨tag x % 16 % 15, Nat.mod_lt _ (by decide)⟩

def phase (x : ZMod 67) : ℤ := if (tag x / 16) % 2 = 1 then -1 else 1

def mate (x y : ZMod 67) : ZMod 67 :=
  (digit pairs (7*x.val + tag y / 32) : ℕ)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4600000 in
theorem checked : Kit idx phase mate Walsh.vectors16 := by
  constructor
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Walsh.Case189.checked.signV
  · exact Walsh.Case189.checked.balanced
  · exact Walsh.Case189.checked.orthV
  · decide +kernel
  · decide +kernel

end Book.WalshShift.Case269

namespace Book

theorem value_267_269 : IsBookRamsey 267 269 1073 :=
  WalshShift.Case269.checked.exact_value (n := 269) (by simp) (by decide) (by decide)

theorem KTwo.lower_269 : ∀ m, m < 1073 → ¬ KTwo.Forces m 269 :=
  (WalshShift.Case269.checked.joint_lower (n := 269) (by simp)).2

end Book

/-!
# A 117-vertex conference graph

Brouwer's table credits Jose Yip Zheng Ho with existence. These data were
obtained independently using Paley(9) fibres over Paley(13), the template
described in Kovaľ and Yip, https://doi.org/10.5281/zenodo.25087381.

Number vertices by 9i+3x+y with i in Z/13 and x,y in Z/3. A fibre is
a three by three rook graph. Use the following projective plane on the
thirteen fibres, with the four points on each line in the order u,v,w,z.

      1  2  0  6       0  4  5 10      11 12  0  7       0  9  3  8
      1  4  3 11       5  8  1  7       9 10  1 12       8 12  2  4
      3  7  2 10       2  5  9 11       3  6  5 12       6  7  4  9
     10 11  6  8

At each fibre use x-y then x+y for its two occurrences as u or v, and
y then x for its two occurrences as w or z, reading lines left to right.
For an ordered pair from uv,uw,uz,wv,zv,wz respectively, subtract the
second form from the first and test equality to 0,0,0,1,-1,1 modulo 3.
This test gives adjacency if the fibre difference is square modulo 13.
For a nonsquare difference, use the opposite result.

Each word below represents nine consecutive rows in binary, starting
with the lowest bit. The byte conversion allows Wide.verify to check
the entire graph using integer operations on pairs of rows.
-/

namespace Book
namespace Ridge117

private def fibre (i : ℕ) : ℕ :=
  match i with
  | 0 => 0x8cce925196db6db76d11495ccc4e4466752511db5b76d6d46125dc8ca92333b243136edadb6d98a499d88e262373924476db6b6b6cc449b998a3911b9924c4dbdb6db6d11923b918aa88dcd248cb6ed9b76d4624b3b1138989dc923136db76db6a3249733148cc4ee92232dadbdb36cc492772312a627712623b66db6f6d1124e76224e
  | 1 => 0x16d492335773e3ed8c50ae3c45c849b692519ab777e2da8c50fe11952495b6488cd5e747edb889507e62c4c936c4988bd6e7c76d98943f83147249b692445eaeefc6d918541fc455449db24a22f5ce8fedb118571d18714936e4862af5cf8f6d311507e8c91a49b69231579ddf86da3215c73125648db2498abd9d1feda22a1fc4449c49
  | 2 => 0x10a1c71edbabb9c92156d31392236d5081f8fb67adcc92a1db18aa48c6d95381c76dd7ae6922a36cc589316da1407fc6db56ee49286da8c8e18b6ca1e07e1b6f577490a9b6462aa236d2a0e3f16daf3b8930a6da30e28c6dc2b803f6deaf3a492a5b623234636d42381fdb5eb9d4942b6d114a98b6c54038ff6d5ecec9142db8893a236d
  | 3 => 0x38b6fe2e76d88a338f0a7201f565403db78eeedb23223f88554871ab85702da3fceb6cc4621fc2b13c0d5a840fb61fdceda6288fe1431ce03d4a9c0db7e1ddb6889887ea15501deb0a1c6db8f9d6da3119c7509c470f550f01b7c7b9db518621f9524638af15070db1fbbb6c624671ca895e057a14076dfe33adb88c47f0542701ebca1
  | 4 => 0x15edb36f8e54856ad24e4e06da1511d5b6f6dc78542b5724a90e1b6a1463d6db6de3a8615ab24e240f6d2a18abcdbb6fe0a8a17a9263838db284c5abb6b6ff10a50bd524aa03b6ca9117aedb6df850a85eb2438f02db0a4657adbb61f950a95e9248c0fb62a23357b6b68fe1454af1252bc06dc28c4f56db6c7ea12a579244e1c5b54311
  | 5 => 0x1c7fc5b64911fc231c88cd5c28939de38ff6c924671d195288ead4292b9f1f8edb249887e8cc498b5654923bbf03fb6a48c43f88c7118f550c933bf8e3ed89311fc44555117a9509373fc7e1b7244671e2271313d61492770ff8f6d24a338e6291a32bc54496747ff8db490c43f31256235e85492e63f1fb6d2511fc1889c62af28492ee
  | 6 => 0x3f7a95071c78539071c750c473bb6fc3d4a807e3a86a5c0fc428c5736df1dea54e071ca989038fca88c775b78f5e8501ff0a18e01ff05488e776c3faf42b81f82a2a8703f5098ae6dbfc57a1438fc428e3c0e3c2918eeb6fe356a1e00fca923e00fe1511ceedb8fab508e07f0a4a81f8e54315cdb63fd5a840e3f5093871f850a31dd6d
  | 7 => 0xee31703f1117242b3bc088f1f6df8cea300e3f88d49439d1c2307fb61fdce2238e3c471254ce81cc5f8db71ddc621c0fcc51c50dcc7062fc36ff19d467038e6255152e60788f1db63fb9c440ff8311c61573e02307edbe3bb8c407e3a3246547701d183fb6fe33a8c1c7e11895853bb8062fc5b47f7388f007e8c27285dc3888f1edbc7
  | 8 => 0x10a50eae22e4e07e22292db5b6dbab50a875662a901ff08c24b6f6cdb7a95143ab4662471f831492dadbdb57942547ac4638381f98893b6db6db56542a3d4c4aae00fe23246db6edaf585151ea8c3881c7e8c495b6dadbaf152155e88c8c0fc7464936cdb6deae150aaf1892a38e398924dbb6ed9eaa185579184ee071e2249b6edadb5e
  | 9 => 0x92e3a31c924af15215f8b6eaf8ea124fe2235224d78a8a1fc36debf8854907e62c4a4abc542a7e36d5e1f95093c788c7125ab854287fb6d5fe0a924fc1895524d5c29423fb6bd47ea1490fd187124eae14541fb6ebdc7854938e6291925eaa18571db7ab1fc2925f84625524f550a878fb67af1ca8491fc449d247aa84a9c7b6d7bf0a1
  | 10 => 0xdb8539143c7888e36ceecefe07062db286a50afc4440edbcee77f1c0465b4a9892a0fe23c0b6dcf3bf803c46daa18e153f06203ed9dd731f81cc4db2a2a9423f31701b79db98fc708cdb428e30ae3988716db9dcc7fc088ed8a923850fd19c0db3b9ddc7e018adb0a4a9538e8c1c36f3aeee381d18db5093943f84601edb737771c7111
  | 11 => 0x1117242b6c07248febd5efc150a9f84654943b6e024b8f5ed58fca90ae398b1254db0e249f8af3d78e54508fcc51c50b6f8124e3eaebdf8851507f1155151b63824fe357ab1fc2a15f8461c614db03a487fab7af1e14a1e3a324654b68e125f87ad7bf0a12a71cc495855b40f241fbd7563f50c287f1127286dbc024f1deaf5e3a8543f8
  | _ => 0xe488bb8a90a6dbbbf1b62a493f038a92333b0a50ed9ddf86d951243fe0624c57350952daeefc5b4a849e381e386277151436dce8fdb70a497e00eaa88e7614546de747f6d851247e3838a32e6a1856db3a3fdb42a49c7e048d18ee2a1536d73e3db54249fc7012a62cec2a156db9f1f6ca1920fc0e4e88dcd42a16ddcf8edb50a4b8e38

private def spread (s x : ℕ) : ℕ :=
  (x ||| (x <<< (7*s))) &&& (((2^1024 - 1) / (2^(8*s) - 1)) * (2^s - 1))

def word (i : Fin 117) : ℕ :=
  let b := (fibre (i.val / 9) >>> (117 * (i.val % 9))) % 2^117
  spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32 (spread 64 b))))))

set_option maxRecDepth 32000
set_option maxHeartbeats 7200000

private theorem size : ∀ i, word i >>> (8*117) = 0 := by decide +kernel
private theorem diag : ∀ i, Wide.digit (word i) i.val = 0 := by decide +kernel
private theorem weight : ∀ i, 2*(word i % 255)+1 = 117 := by decide +kernel

private def atRow (a : Fin 3) (i : Fin 39) : Fin 117 :=
  ⟨39 * a.val + i.val, by omega⟩

private def pair (i j : Fin 117) : Prop :=
  Wide.digit (word i) j.val ≤ 1 ∧
  Wide.digit (word i) j.val = Wide.digit (word j) i.val ∧
  (i ≠ j → 2*((word i ^^^ word j)%255)+1 = 117+4*Wide.digit (word i) j.val)

private def checks (a : Fin 3) : Prop := ∀ i j, pair (atRow a i) j

private theorem check0 : checks 0 := by unfold checks pair; decide +kernel
private theorem check1 : checks 1 := by unfold checks pair; decide +kernel
private theorem check2 : checks 2 := by unfold checks pair; decide +kernel

private theorem checked (i j : Fin 117) : pair i j := by
  have full (a : Fin 3) : checks a := by
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl | rfl | rfl
    · exact check0
    · exact check1
    · exact check2
  let a : Fin 3 := ⟨i.val / 39, by omega⟩
  let b : Fin 39 := ⟨i.val % 39, by omega⟩
  have h : atRow a b = i := by
    apply Fin.ext
    simp only [atRow, a, b]
    omega
  exact h ▸ full a b j

theorem conference : Conference (Wide.entry word) :=
  Wide.verify word (by decide) size (fun i j => (checked i j).1) diag
    (fun i j => (checked i j).2.1) weight (fun i j => (checked i j).2.2)

end Ridge117

theorem value_235_237 : IsBookRamsey 235 237 945 :=
  Board.from_conference (n := 237) Board.available4 Ridge117.conference
    (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin])
    (by decide) (by decide)

theorem value_233_235 : IsBookRamsey 233 235 937 := by
  have h := of_conference Ridge117.conference (by rw [Fintype.card_fin]; decide)
  rw [Fintype.card_fin] at h
  exact h

end Book

/-!
# A cyclic witness with twenty symbols

For n=6 the bipartite Ramsey number was missing in Corollary 15 of
Carnielli and Monte Carmelo (2000). This proof uses the same array
on a complete graph and on a bipartite host. No claim of priority
is made for the parameters or the underlying almost difference set.
-/
namespace Book
namespace BipSix

def entry (i j : Fin 20) : ℤ :=
  if (0x56cf : ℕ).testBit ((i.val + j.val) % 20) then 1 else -1

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem checked : KFour.Balanced entry := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j
    simp only [entry,add_comm i.val j.val]
  · intro i j
    unfold entry Sign
    split <;> simp
  · decide +kernel
  · decide +kernel

end BipSix

theorem Bip.value_6 : Bip.IsRamsey 6 21 :=
  Bip.exact_of_symmetric BipSix.checked.sign BipSix.checked.symm
    BipSix.checked.rows BipSix.checked.nonpos (by decide) (by decide)

theorem KTwo.value_6 : KTwo.IsRamsey 6 21 :=
  ⟨KTwo.nonsquare_upper 6 (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide)),
   BipSix.checked.lower (n := 6) (by decide)⟩

theorem six_comparison :
    IsBookRamsey 4 6 22 ∧ KTwo.IsRamsey 6 21 ∧ Bip.IsRamsey 6 21 :=
  ⟨value_4_6, KTwo.value_6, Bip.value_6⟩

end Book

/-!
# Which colourings work in more than one problem?

The matrix here includes one sign per diagonal position. In the complete
graph the sign on a diagonal is immaterial. In the bipartite host the
diagonal is a genuine matching. When a symmetric array avoids a mono-
chromatic K₂,ₙ on the bipartite host, rigidity implies that keeping its
off-diagonal entries gives a near-regular ordinary Ramsey witness.
The reverse implication requires only the colour opposite to each edge.
-/

namespace Book
namespace Transfer
open Finset

variable {V : Type} [Fintype V] {A : V → V → ℤ} {n : ℕ}

def Ordinary [DecidableEq V] (A : V → V → ℤ) (n : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ t, Sign t → (pages A t i j).card < n

def Books [DecidableEq V] (A : V → V → ℤ) (n : ℕ) : Prop :=
  ∀ i j, i ≠ j → (A i j = -1 → (pages A (-1) i j).card < n-2) ∧
    (A i j = 1 → (pages A 1 i j).card < n)

variable [DecidableEq V]

theorem ordinary_iff (h : Barrier.Signed A) (size : Fintype.card V + 4 = 4*n)
    (r : ∀ i, row A i = 0) :
    Ordinary A n ↔ KFour.Balanced A := by
  have hv : Valid A := ⟨h.symm,fun i j _ => h.sign i j⟩
  constructor
  · intro ha
    refine ⟨h,r,?_⟩
    intro i j ne
    have hr := ha i j ne (-1) (Or.inl rfl)
    have hb := ha i j ne 1 (Or.inr rfl)
    have er := KTwo.four_common hv ne (t := -1) (Or.inl rfl)
    have eb := KTwo.four_common hv ne (t := 1) (Or.inr rfl)
    rw [r, r] at er eb
    rcases h.sign i j with a|a
    · rw [a] at eb
      norm_num at eb
      omega
    · rw [a] at er
      norm_num at er
      omega
  · intro good i j ne t ht
    have ineq := good.nonpos i j ne
    have eq := KTwo.four_common hv ne ht
    rw [r,r,add_zero,mul_zero,add_zero] at eq
    have x : 0 ≤ 1 + t * A i j := by
      rcases ht with rfl|rfl <;> rcases h.sign i j with a|a <;> rw [a] <;> decide
    have y : 0 ≤ 2 + t * (A i i + A j j) := by
      rcases ht with rfl|rfl <;> rcases h.sign i i with a|a <;>
        rcases h.sign j j with b|b <;> rw [a,b] <;> decide
    have := mul_nonneg x y
    omega

/-- The matching signs are uniquely fixed by the off-diagonal degrees.
Equivalently each degree is either 2n-3 or 2n-2 in the ordinary graph. -/
theorem symmetric_iff (h : Barrier.Signed A) (hn : 3 ≤ n)
    (size : Fintype.card V + 4 = 4*n) :
    Bip.AvoidRows A n ↔ (∀ i, row A i = 0) ∧ Ordinary A n := by
  have sym : Bip.tr A = A := funext fun i => funext fun j => h.symm j i
  constructor
  · intro f
    obtain ⟨g,_⟩ := Bip.rigidity hn size h.sign f (by rwa [sym])
    exact ⟨g.rows,(ordinary_iff h size g.rows).mpr ⟨h,g.rows,g.off⟩⟩
  · rintro ⟨r,ord⟩
    have b := (ordinary_iff h size r).mp ord
    exact Bip.Good.avoid ⟨r,b.nonpos⟩ h.sign size

theorem books_iff (h : Barrier.Signed A) (hn : 3 ≤ n)
    (size : Fintype.card V + 4 = 4*n) (diag : ∀ i, A i i = -1) (r : ∀ i, row A i = 0) :
    Books A n ↔ KFour.Balanced A := by
  have hv : Valid A := ⟨h.symm,fun i j _ => h.sign i j⟩
  constructor
  · intro f
    refine ⟨h,r,?_⟩
    intro i j ne
    obtain ⟨red,blue⟩ := f i j ne
    rcases h.sign i j with a|a
    · have eq := four_pages hv ne a
      rw [r,r,diag,diag] at eq
      have := red a
      omega
    · have eq := four_pages hv ne a
      rw [r,r,diag,diag] at eq
      have := blue a
      omega
  · intro good i j ne
    have := good.nonpos i j ne
    constructor <;> intro a <;>
      have eq := four_pages hv ne a <;> rw [r,r,diag,diag] at eq <;> omega

/-- With blue degree exactly half the order, all three avoidance conditions
are equivalent on this particular colouring. -/
theorem three_iff (h : Barrier.Signed A) (hn : 3 ≤ n)
    (size : Fintype.card V + 4 = 4*n) (diag : ∀ i, A i i = -1) (r : ∀ i, row A i = 0) :
    (Books A n ↔ Ordinary A n) ∧ (Ordinary A n ↔ Bip.AvoidRows A n) := by
  rw [books_iff h hn size diag r, symmetric_iff h hn size, ordinary_iff h size r]
  exact ⟨Iff.rfl,⟨fun x => ⟨r,x⟩,fun x => x.2⟩⟩

end Transfer
end Book

/-!
# Cutting a conference graph at a vertex

Carnielli and Monte Carmelo (2000), Theorems 11 and 14.
After removing a point p, use the signs of the missing edges on the
diagonal of the bipartite array. For two distinct remaining vertices
with signs a and b to p the inner product is
−1 − ab + (a+b)s, where s is the sign between them.
-/

namespace Book
namespace Bip
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℤ}

def cut (P : V → V → ℤ) (p : V) (i j : ↥(univ.erase p)) : ℤ :=
  P i j + (if i=j then P i p else 0)

theorem cut_balanced (h : Conference P) (p : V) : KFour.Balanced (cut P p) := by
  have nz (i : ↥(univ.erase p)) : Sign (P i p) :=
    h.valid.2 _ _ (mem_erase.mp i.property).1
  have total (f : V → ℤ) : (∑ i : ↥(univ.erase p), f i) + f p = ∑ i, f i := by
    have z := sum_erase_add univ f (mem_univ p)
    rw [← sum_attach (univ.erase p) f] at z
    exact z
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j
    by_cases e : i=j
    · rw [e]
    simp [cut,e,Ne.symm e,h.valid.1 i.val j.val]
  · intro i j
    by_cases e : i=j
    · subst j
      simpa only [cut,ite_true,h.diag,zero_add] using nz i
    simp only [cut,e,↓reduceIte,add_zero]
    exact h.valid.2 _ _ (fun g => e (Subtype.ext g))
  · intro i
    simp only [row,cut,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
    exact (total (P i)).trans (h.balanced _)
  · intro i j e
    have z : i.val ≠ j.val := fun g => e (Subtype.ext g)
    have f (k : ↥(univ.erase p)) :
        cut P p i k * cut P p j k = P i k * P j k +
          (if i=k then P i p * P j i else 0) + (if j=k then P i j * P j p else 0) := by
      by_cases hi : i=k
      · subst k
        simp [cut,e.symm,add_mul]
      by_cases hj : j=k
      · subst k
        simp [cut,e,mul_add]
      simp [cut,hi,hj]
    have s := total (fun x => P i x * P j x)
    have b := h.corr _ _ z
    unfold dot at b ⊢
    rw [b] at s
    simp only [f,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,h.valid.1 j.val i.val]
    rcases nz i with a|a <;> rcases nz j with c|c <;>
      rcases h.valid.2 _ _ z with d|d <;> rw [a,c] at s <;> rw [a,c,d] <;> omega

theorem of_conference (h : Conference P) {n : ℕ} (hn : 2 ≤ n)
    (size : Fintype.card V = 4*n-3) : IsRamsey n (4*n-3) := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have b := cut_balanced h p
  apply exact_of_symmetric b.sign b.symm b.rows b.nonpos hn
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ]
  omega

theorem of_prime_order (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (hc : p^e = 4*n-3) : IsRamsey n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,hF,P,card,hP⟩ := has_conference_of_prime_power p e he (by omega)
  exact of_conference hP hn (card.trans hc)

theorem of_upper_endpoint {n : ℕ} (hn : 2 ≤ n) (h : KTwo.IsRamsey n (4*n-2)) :
    IsRamsey n (4*n-3) := by
  by_cases h4 : 4 ≤ n
  · obtain ⟨P,hP⟩ := (KTwo.conference_iff n h4).mp h
    exact of_conference hP hn (Fintype.card_fin _)
  have hi : n ≤ 3 := by omega
  interval_cases n
  · exact of_prime_order 5 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 3 2 (by decide) (by decide) (by decide) (by decide)

theorem value_12 : IsRamsey 12 45 :=
  of_conference Mathon.checked (by decide) (by decide)

theorem value_22 : IsRamsey 22 85 :=
  of_conference Verma85.checked (by decide) (by decide)

end Bip
end Book

/-!
# Half of a reflected conference matrix

Let B be a symmetric conference matrix with a border of ones, and a
signed permutation interchanging two halves as in Book.Amicable.Mirror.
On one half, after removing the border point b, two symmetric arrays
A and E have row sums -1 and 0. Their row products add to -2 at
distinct rows. The mixed products agree.

For the Paley matrix of order q+1, q ≡ 1 modulo 4, the half has
(q-1)/2 indices. They can be viewed as the nonzero squares, with
A(x,y) = χ(x-y) and E(x,y) = χ(a-xy) for a nonsquare a.
-/

namespace Book.BipEight
open Finset Amicable

/-- Data needed for the large blocks. -/
structure Half (R : Type) [Fintype R] where
  A : R → R → ℤ
  E : R → R → ℤ
  symA : ∀ x y, A x y = A y x
  symE : ∀ x y, E x y = E y x
  diag : ∀ x, A x x = 0
  fullA : ∀ x y, x ≠ y → Sign (A x y)
  fullE : ∀ x y, Sign (E x y)
  rowA : ∀ x, row A x = -1
  rowE : ∀ x, row E x = 0
  orth : ∀ x y, x ≠ y → dot A x y + dot E x y = -2
  mix : ∀ x y, gram A E x y = gram E A x y

namespace Split

variable {T : Type} [Fintype T] {B : T → T → ℤ} (r : Mirror B) (b : T)

abbrev Part := {x : T // x ≠ b ∧ r.s x = r.s b}

private def repr : Option (Part r b) → T
  | none => b
  | some x => x.val

private theorem repr_sign (x : Option (Part r b)) : r.s (repr r b x) = r.s b := by
  cases x with
  | none => rfl
  | some x => exact x.property.2

private theorem repr_inj : Function.Injective (repr r b) := by
  rintro (_|x) (_|y) h
  · rfl
  · exact False.elim (y.property.1 h.symm)
  · exact False.elim (x.property.1 h)
  · exact congrArg some (Subtype.ext h)

private theorem opposite_ne {x y : T} (hx : r.s x = r.s b) (hy : r.s y = r.s b) :
    x ≠ r.rev y := by
  intro h
  rw [h, r.opposite, hy] at hx
  rcases r.sign b with e | e <;> omega

private theorem repr_surj {x : T} (hx : r.s x = r.s b) :
    ∃ y, repr r b y = x := by
  by_cases e : x = b
  · exact ⟨none,e.symm⟩
  · exact ⟨some ⟨x,e,hx⟩,rfl⟩

private noncomputable def equiv : Option (Part r b) ⊕ Option (Part r b) ≃ T :=
  Equiv.ofBijective (Sum.elim (repr r b) (r.rev ∘ repr r b)) (by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (repr_inj r b h)
      · exact False.elim (opposite_ne r b (repr_sign r b x) (repr_sign r b y) h)
      · exact False.elim (opposite_ne r b (repr_sign r b y) (repr_sign r b x) h.symm)
      · exact congrArg Sum.inr (repr_inj r b (r.inv.injective h))
    · intro x
      by_cases hx : r.s x = r.s b
      · obtain ⟨y,hy⟩ := repr_surj r b hx
        exact ⟨Sum.inl y,hy⟩
      · have h : r.s (r.rev x) = r.s b := by
          rw [r.opposite]
          rcases r.sign x with e|e <;> rcases r.sign b with f|f <;> omega
        obtain ⟨y,hy⟩ := repr_surj r b h
        exact ⟨Sum.inr y, (congrArg r.rev hy).trans (r.inv x)⟩)

section Size
variable [DecidableEq T]

theorem card : 2 * Fintype.card (Part r b) + 2 = Fintype.card T := by
  have h := Fintype.card_congr (equiv r b)
  rw [Fintype.card_sum, Fintype.card_option] at h
  omega

private theorem total (f : T → ℤ) :
    ∑ z, f z = (f b + ∑ z : Part r b, f z) + (f (r.rev b) + ∑ z : Part r b, f (r.rev z)) := by
  rw [← Equiv.sum_comp (equiv r b) f, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  rfl

end Size

private theorem swap {x y : T} (hx : r.s x = r.s b) (hy : r.s y = r.s b) :
    B (r.rev x) y = B x (r.rev y) := by
  have h := r.symm x y
  rw [hx,hy,r.border.valid.1 (r.rev y) x] at h
  rcases r.sign b with e|e <;> simpa [e] using h

private theorem both {x y : T} (hx : r.s x = r.s b) (hy : r.s y = r.s b) :
    B (r.rev x) (r.rev y) = -B x y := by
  have h := r.symm x (r.rev y)
  rw [hx,r.opposite,hy,r.inv,r.border.valid.1 y x] at h
  rcases r.sign b with e|e <;> simp [e] at h <;> omega

private theorem swap_part (x y : Part r b) :
    B (r.rev x) y = B x (r.rev y) := swap r b x.property.2 y.property.2

private theorem both_part (x y : Part r b) :
    B (r.rev x) (r.rev y) = -B x y := both r b x.property.2 y.property.2

variable (h : ∀ x, x ≠ b → B b x = 1)

include h in
private theorem bx (x : Part r b) : B b x = 1 := h _ x.property.1

include h in
private theorem xb (x : Part r b) : B x b = 1 := (r.border.valid.1 _ _).trans (bx r b h x)

include h in
private theorem br (x : Part r b) : B b (r.rev x) = 1 :=
  h _ (opposite_ne r b rfl x.property.2).symm

include h in
private theorem rb (x : Part r b) : B (r.rev x) b = 1 :=
  (r.border.valid.1 _ _).trans (br r b h x)

include h in
private theorem rx (x : Part r b) : B (r.rev b) x = 1 :=
  (swap r b rfl x.property.2).trans (br r b h x)

include h in
private theorem xr (x : Part r b) : B x (r.rev b) = 1 :=
  (r.border.valid.1 _ _).trans (rx r b h x)

include h in
private theorem rr (x : Part r b) : B (r.rev b) (r.rev x) = -1 := by
  rw [both r b rfl x.property.2, bx r b h x]

include h in
private theorem rr' (x : Part r b) : B (r.rev x) (r.rev b) = -1 :=
  (r.border.valid.1 _ _).trans (rr r b h x)

include h in
private theorem bb : B b (r.rev b) = 1 := h _ (opposite_ne r b rfl rfl).symm

variable [DecidableEq T]

include h in
private theorem sums (x : Part r b) :
    (∑ z : Part r b, B x z) = -1 ∧ (∑ z : Part r b, B x (r.rev z)) = 0 := by
  have p := r.border.orth _ _ x.property.1
  have q := r.border.orth _ _ (opposite_ne r b x.property.2 rfl)
  have t : B (r.rev b) b = 1 := (r.border.valid.1 _ _).trans (bb r b h)
  unfold dot at p q
  rw [total r b] at p q
  simp only [bx r b h, br r b h, rx r b h, rr r b h, xb r b h, xr r b h,
    bb r b h, t, r.border.diag, mul_zero, mul_one, mul_neg, sum_neg_distrib] at p q
  omega

/-- Split off the border point and its reflected partner. -/
def half (h : ∀ x, x ≠ b → B b x = 1) : Half (Part r b) where
  A x y := B x y
  E x y := B x (r.rev y)
  symA _ _ := r.border.valid.1 _ _
  symE x y := (r.border.valid.1 _ _).trans (swap_part r b y x)
  diag _ := r.border.diag _
  fullA _ _ e := r.border.valid.2 _ _ (fun ne => e (Subtype.ext ne))
  fullE x y := r.border.valid.2 _ _ (opposite_ne r b x.property.2 y.property.2)
  rowA x := (sums r b h x).1
  rowE x := (sums r b h x).2
  orth x y e := by
    have p := r.border.orth (x : T) y (fun h => e (Subtype.ext h))
    unfold dot at p ⊢
    rw [total r b] at p
    simp only [xb r b h, xr r b h, mul_one] at p
    dsimp only
    omega
  mix x y := by
    have p := r.border.orth _ _ (opposite_ne r b x.property.2 y.property.2)
    unfold dot at p
    rw [total r b] at p
    simp only [xb r b h, xr r b h, rb r b h, rr' r b h, swap_part r b, both_part r b,
      one_mul, mul_neg, sum_neg_distrib] at p
    unfold gram
    dsimp only
    omega

end Split

theorem prime_power_half (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1) :
    ∃ (R : Type) (_ : Fintype R), 2 * Fintype.card R + 1 = p^e ∧ Nonempty (Half R) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have c : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  obtain ⟨r⟩ := paley_mirror (K := GaloisField p e) (by rw [c]; exact hq)
  refine ⟨Split.Part r none, inferInstance, ?_, ⟨Split.half r none ?_⟩⟩
  · have z := Split.card r none
    rw [Fintype.card_option, c] at z
    omega
  · rintro (_|x) hx
    · contradiction
    · rfl

end Book.BipEight

/-!
# A block criterion for a bipartite Ramsey colouring

There are four extra rows and columns. The large part is
A ⊗ H + E ⊗ V + I ⊗ C, with A and E supplied by Half.
All remaining conditions are finite tests on blocks of order at most eight.
The column tests are the row tests for the transposed blocks.
-/

namespace Book.BipEight
open Amicable Finset

/-- A sign parametrised by a bit, for finite tests. -/
def s (b : Bool) : ℤ := if b then 1 else -1

private theorem bit {z : ℤ} (h : Sign z) : ∃ b, s b = z := by
  rcases h with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

structure Layers where
  B : Fin 4 → Fin 4 → ℤ
  Q : Fin 4 → Fin 8 → ℤ
  T : Fin 4 → Fin 8 → ℤ
  H : Fin 8 → Fin 8 → ℤ
  V : Fin 8 → Fin 8 → ℤ
  C : Fin 8 → Fin 8 → ℤ

namespace Layers

variable (l : Layers)

def dual : Layers := ⟨Bip.tr l.B,l.T,l.Q,Bip.tr l.H,Bip.tr l.V,Bip.tr l.C⟩

def cell (a b c : ℤ) (i j : Fin 8) := a*l.H i j + b*l.V i j + c*l.C i j

/-- Contribution left after summing the two leading terms. -/
def remnant (a b c : ℤ) (i j : Fin 8) :=
  (∑ k, l.T k i * l.T k j) +
  a * (gram l.H l.C i j + gram l.C l.H i j) +
  b * (gram l.V l.C i j + gram l.C l.V i j) + c * dot l.C i j

structure Checks : Prop where
  fullB : ∀ i j, Sign (l.B i j)
  fullQ : ∀ i j, Sign (l.Q i j)
  fullT : ∀ i j, Sign (l.T i j)
  full0 : ∀ i j b, Sign (l.cell 0 (s b) 1 i j)
  full : ∀ i j a b, Sign (l.cell (s a) (s b) 0 i j)
  rowB : ∀ i, row l.B i = 0
  rowQ : ∀ i, (∑ k, l.Q i k) = 0
  rowT : ∀ i, (∑ k, l.T k i) + (∑ k, (l.C i k - l.H i k)) = 0
  corner : ∀ i j, i ≠ j → dot l.B i j ≤ 0
  extra : ∀ i j, i ≠ j → (∑ k, l.Q i k * l.Q j k) ≤ 0
  mixed : ∀ i j, (∑ k, l.B i k * l.T k j) +
    (∑ k, l.Q i k * (l.C j k - l.H j k)) ≤ 0
  norm : ∀ i j, dot l.V i j = dot l.H i j
  orth : ∀ i j, i ≠ j → dot l.H i j = 0
  anti : ∀ i j, gram l.V l.H i j = -gram l.H l.V i j
  same : ∀ i j, i ≠ j → ∀ b, l.remnant 0 (s b) 1 i j ≤ 0
  diff : ∀ i j a b, l.remnant (s a) (s b) 0 i j ≤ 2 * dot l.H i j

variable {l}

set_option maxHeartbeats 400000 in
private theorem block (h : l.Checks) (a b c d e f : ℤ) (i j : Fin 8) :
    (∑ k, l.cell a b c i k * l.cell d e f j k) =
    (a*d + b*e) * dot l.H i j + (a*e - b*d) * gram l.H l.V i j +
    (a*f) * gram l.H l.C i j + (c*d) * gram l.C l.H i j +
    (b*f) * gram l.V l.C i j + (c*e) * gram l.C l.V i j +
    (c*f) * dot l.C i j := by
  have n : b*e * dot l.H i j = b*e * dot l.V i j := by rw [h.norm]
  have m : -(b*d * gram l.H l.V i j) = b*d * gram l.V l.H i j := by
    rw [h.anti,mul_neg]
  rw [add_mul (a*d), sub_mul (a*e), n, sub_eq_add_neg, m]
  unfold dot gram
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by unfold cell; ring)

variable {R : Type} [Fintype R] [DecidableEq R]

private def unitAt (x y : R) : ℤ := if x = y then 1 else 0

def array (l : Layers) (p : Half R) :
    Fin 4 ⊕ (R × Fin 8) → Fin 4 ⊕ (R × Fin 8) → ℤ
  | .inl i, .inl j => l.B i j
  | .inl i, .inr (_,j) => l.Q i j
  | .inr (_,i), .inl j => l.T j i
  | .inr (x,i), .inr (y,j) => l.cell (p.A x y) (p.E x y) (unitAt x y) i j

theorem transpose (l : Layers) (p : Half R) : Bip.tr (l.array p) = l.dual.array p := by
  funext u v
  rcases u with i|⟨x,i⟩ <;> rcases v with j|⟨y,j⟩
  · rfl
  · rfl
  · rfl
  · simp only [Bip.tr, array, dual, cell, unitAt, p.symA y x, p.symE y x, eq_comm (a := y) (b := x)]

variable (p : Half R)

theorem full (h : l.Checks) : Bip.Full (l.array p) := by
  rintro (i|⟨x,i⟩) (j|⟨y,j⟩)
  · exact h.fullB i j
  · exact h.fullQ i j
  · exact h.fullT j i
  · obtain ⟨b,hb⟩ := bit (p.fullE x y)
    by_cases e : x = y
    · subst y
      simpa [array, unitAt, p.diag, ← hb] using h.full0 i j b
    · obtain ⟨a,ha⟩ := bit (p.fullA x y e)
      simpa [array, unitAt, e, ← ha, ← hb] using h.full i j a b

private theorem sum_cell (l : Layers) (x : R) (i k : Fin 8) :
    (∑ z, l.cell (p.A x z) (p.E x z) (unitAt x z) i k) = l.C i k - l.H i k := by
  have a : ∑ z, p.A x z = -1 := p.rowA _
  have b : ∑ z, p.E x z = 0 := p.rowE _
  have t : ∑ z, unitAt x z = 1 := by simp [unitAt]
  simp only [cell, sum_add_distrib, ← sum_mul, a, b, t]
  ring

theorem rows (h : l.Checks) (u : Fin 4 ⊕ (R × Fin 8)) : row (l.array p) u = 0 := by
  unfold row
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases u with i|⟨x,i⟩
  · have a : ∑ k, l.B i k = 0 := h.rowB i
    simp [array, a, h.rowQ]
  · simp only [array]
    rw [sum_comm]
    simp_rw [sum_cell]
    exact h.rowT _

private theorem mixed_dot (h : l.Checks) (i : Fin 4) (x : R) (j : Fin 8) :
    dot (l.array p) (.inl i) (.inr (x,j)) ≤ 0 := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [array]
  rw [sum_comm]
  simp only [← mul_sum, sum_cell]
  exact h.mixed _ _

private theorem prod_unit (D : R → R → ℤ) (x y : R) :
    (∑ z, D x z * unitAt y z) = D x y := by simp [unitAt, mul_ite]

private theorem unit_prod (D : R → R → ℤ) (x y : R) :
    (∑ z, unitAt x z * D y z) = D y x := by simp [unitAt, ite_mul]

private theorem products (h : l.Checks) (x y : R) (i j : Fin 8) :
    dot (l.array p) (.inr (x,i)) (.inr (y,j)) =
    (dot p.A x y + dot p.E x y) * dot l.H i j +
      l.remnant (p.A x y) (p.E x y) (unitAt x y) i j := by
  have q :
      (∑ z, p.A x z * p.E y z) - (∑ z, p.E x z * p.A y z) = 0 :=
    sub_eq_zero.mpr (p.mix x y)
  unfold dot remnant
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [array, block h, sum_add_distrib, sum_sub_distrib, ← sum_mul, q,
    prod_unit, unit_prod, p.symA y x, p.symE y x, zero_mul, add_zero]
  unfold dot
  ring

private theorem nonpos (h : l.Checks) (x y : R) (i j : Fin 8)
    (hne : (x,i) ≠ (y,j)) : dot (l.array p) (.inr (x,i)) (.inr (y,j)) ≤ 0 := by
  rw [products p h]
  obtain ⟨b,hb⟩ := bit (p.fullE x y)
  by_cases e : x = y
  · subst y
    have hij : i ≠ j := fun he => hne (by rw [he])
    simpa [unitAt, h.orth _ _ hij, p.diag, ← hb] using h.same i j hij b
  · obtain ⟨a,ha⟩ := bit (p.fullA x y e)
    rw [p.orth _ _ e, ← ha, ← hb, unitAt, ite_eq_right e]
    have := h.diff i j a b
    omega

theorem good (h : l.Checks) : Bip.Good (l.array p) := by
  refine ⟨rows p h, ?_⟩
  rintro (i|⟨x,i⟩) (j|⟨y,j⟩) hne
  · have hij : i ≠ j := fun e => hne (by rw [e])
    unfold dot
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [array]
    exact add_nonpos (h.corner _ _ hij) (sum_nonpos (fun _ _ => h.extra _ _ hij))
  · exact mixed_dot p h _ _ _
  · have z : dot (l.array p) (.inr (x,i)) (.inl j) =
        dot (l.array p) (.inl j) (.inr (x,i)) := by
      unfold dot
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [z]
    exact mixed_dot p h _ _ _
  · exact nonpos p h x y i j (fun e => hne (congrArg Sum.inr e))

end Layers
end Book.BipEight

/-!
# Bipartite Ramsey numbers with n - 1 an odd prime power

For q ≡ 1 modulo 4, the two arrays from the half-size split have
(q-1)/2 rows. Eight layers and four extra indices give 4q vertices
in each part. The displayed blocks below, including their transposes,
are checked inside the Lean kernel.
-/

namespace Book
namespace BipEight

private def v4 {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def v8 {α : Type} (a b c d e f g h : α) (i : Fin 8) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

def blocks : Layers where
  B := v4
    (v4 1 (-1) (-1) 1)
    (v4 (-1) (-1) 1 1)
    (v4 (-1) 1 1 (-1))
    (v4 1 1 (-1) (-1))
  Q := v4
    (v8 (-1) 1 (-1) 1 1 1 (-1) (-1))
    (v8 1 (-1) 1 (-1) 1 1 (-1) (-1))
    (v8 1 (-1) (-1) 1 (-1) 1 1 (-1))
    (v8 1 (-1) (-1) 1 1 (-1) (-1) 1)
  T := v4
    (v8 (-1) 1 1 1 (-1) (-1) 1 (-1))
    (v8 1 (-1) (-1) 1 1 (-1) 1 (-1))
    (v8 1 1 (-1) (-1) (-1) 1 1 (-1))
    (v8 1 1 (-1) 1 (-1) (-1) (-1) 1)
  H := v8
    (v8 0 0 0 0 1 1 1 1)
    (v8 0 0 0 0 1 (-1) 1 (-1))
    (v8 0 0 0 0 1 1 (-1) (-1))
    (v8 1 (-1) 1 1 0 0 0 0)
    (v8 1 1 (-1) 1 0 0 0 0)
    (v8 1 (-1) (-1) (-1) 0 0 0 0)
    (v8 1 1 1 (-1) 0 0 0 0)
    (v8 0 0 0 0 (-1) 1 1 (-1))
  V := v8
    (v8 1 1 (-1) 1 0 0 0 0)
    (v8 1 (-1) (-1) (-1) 0 0 0 0)
    (v8 1 1 1 (-1) 0 0 0 0)
    (v8 0 0 0 0 1 (-1) (-1) 1)
    (v8 0 0 0 0 (-1) (-1) (-1) (-1))
    (v8 0 0 0 0 (-1) 1 (-1) 1)
    (v8 0 0 0 0 (-1) (-1) 1 1)
    (v8 1 (-1) 1 1 0 0 0 0)
  C := v8
    (v8 0 0 0 0 1 (-1) 1 1)
    (v8 0 0 0 0 (-1) (-1) 1 (-1))
    (v8 0 0 0 0 1 1 1 (-1))
    (v8 1 (-1) 1 (-1) 0 0 0 0)
    (v8 1 1 1 1 0 0 0 0)
    (v8 1 1 (-1) (-1) 0 0 0 0)
    (v8 (-1) 1 1 (-1) 0 0 0 0)
    (v8 0 0 0 0 (-1) 1 1 1)

set_option maxRecDepth 10000
set_option maxHeartbeats 6400000

theorem rows_ok : blocks.Checks := by
  constructor
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  all_goals decide +kernel

theorem columns_ok : blocks.dual.Checks := by
  constructor
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  all_goals decide +kernel

/-- A square array with all row and column pairs satisfying the bounds. -/
theorem prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1) :
    ∃ (T : Type) (_ : Fintype T) (K : T → T → ℤ), Fintype.card T = 4*p^e ∧
      Bip.Full K ∧ Bip.Good K ∧ Bip.Good (Bip.tr K) := by
  classical
  obtain ⟨R,fR,hc,⟨z⟩⟩ := prime_power_half p e hp he hq
  refine ⟨Fin 4 ⊕ (R × Fin 8), inferInstance, blocks.array z, ?_,
    Layers.full z rows_ok, Layers.good z rows_ok, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [Layers.transpose]
    exact Layers.good z columns_ok

end BipEight

namespace Bip

theorem eight_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1) :
    IsRamsey (p^e + 1) (4*p^e + 1) := by
  obtain ⟨T,fT,K,hc,f,a,b⟩ := BipEight.prime_power p e hp he hq
  rw [show 4*p^e + 1 = 4*(p^e + 1) - 3 by omega]
  exact exact_of_good f a b (by omega) (by omega)

/-- The bipartite Ramsey number is 4n-3 whenever n-1 is an odd prime power. -/
theorem odd_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e)) :
    IsRamsey (p^e + 1) (4*p^e + 1) := by
  obtain ⟨k,hk⟩ := ho
  by_cases h : p^e % 4 = 1
  · exact eight_prime_power p e hp he h
  · exact four_prime_power p e hp he (by omega)

theorem value_18 : IsRamsey 18 69 :=
  eight_prime_power 17 1 (by decide) (by decide) (by decide)

theorem value_42 : IsRamsey 42 165 :=
  eight_prime_power 41 1 (by decide) (by decide) (by decide)

theorem value_54 : IsRamsey 54 213 :=
  eight_prime_power 53 1 (by decide) (by decide) (by decide)

end Bip
end Book

/-!
# Amplifying a balanced matrix

Tensor a sign array with a Hadamard matrix of order h. Zero row sums
stay zero, and distinct rows still have nonpositive inner product.
The transpose has the same property. If both factors are symmetric
this gives a colouring of a complete graph as well.
-/

namespace Book
namespace KLift
open Finset

variable {T X : Type} [Fintype T] [Fintype X] {K : T → T → ℤ} {H : X → X → ℤ}

def product (H : X → X → ℤ) (K : T → T → ℤ) (u v : X × T) : ℤ :=
  H u.1 v.1 * K u.2 v.2

omit [Fintype T] in
theorem full (h : Design.Hadamard H) (a : Bip.Full K) : Bip.Full (product H K) :=
  fun i j => Amicable.prod_sign (h.sign i.1 j.1) (a i.2 j.2)

theorem good (h : Design.Hadamard H) (a : Bip.Good K) : Bip.Good (product H K) := by
  constructor
  · rintro ⟨i,x⟩
    have r : ∑ y, K x y = 0 := a.rows x
    simp [row, product, Fintype.sum_prod_type, ← mul_sum, r]
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    have eq : dot (product H K) (i,x) (j,y) = dot H i j * dot K x y := by
      unfold dot
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    rw [eq]
    by_cases e : i = j
    · subst j
      have n : x ≠ y := fun z => ne (by rw [z])
      exact mul_nonpos_of_nonneg_of_nonpos (sum_nonneg (fun _ _ => mul_self_nonneg _)) (a.off x y n)
    · simp [h.ortho _ _ e]

theorem good_transpose (h : Design.Hadamard H) (a : Bip.Good (Bip.tr K)) :
    Bip.Good (Bip.tr (product H K)) := by
  have ht : Design.Hadamard (Bip.tr H) := ⟨fun i j => h.sign j i, Design.columns h⟩
  exact good ht a

theorem balanced (h : Barrier.Hadamard H) (b : KFour.Balanced K) :
    KFour.Balanced (product H K) := by
  have g := good (H := H) (K := K) ⟨h.sign,h.orth⟩ ⟨b.rows,b.nonpos⟩
  refine ⟨⟨?_,full ⟨h.sign,h.orth⟩ b.sign⟩,g.rows,g.off⟩
  intro i j
  rw [product, product, h.symm i.1, b.symm i.2]

/-- A witness for complete and bipartite hosts of order 4q per part. -/
def Witness (q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (A : V → V → ℤ), Fintype.card V = 4*q ∧ KFour.Balanced A

variable {q m : ℕ}

theorem Witness.lower (a : Witness q) :
    ∀ j, j < 4*q+1 → ¬ KTwo.Forces j (q+1) := by
  obtain ⟨V,iV,A,c,w⟩ := a
  have b := w.lower (n := q+1) (by omega)
  rwa [show 4*(q+1)-3=4*q+1 by omega] at b

theorem Witness.nonsquare (a : Witness q) (h : 3 ≤ q)
    (bad : ¬ ∃ x y : ℕ, 4*q+1 = x^2+y^2) : KTwo.IsRamsey (q+1) (4*q+1) := by
  refine ⟨?_,a.lower⟩
  rw [show 4*q+1=4*(q+1)-3 by omega] at bad ⊢
  exact KTwo.nonsquare_upper _ (by omega) bad

theorem Witness.bip (a : Witness q) (h : 0 < q) : Bip.IsRamsey (q+1) (4*q+1) := by
  obtain ⟨V,iV,A,c,w⟩ := a
  rw [show 4*q+1=4*(q+1)-3 by omega]
  exact Bip.exact_of_symmetric w.sign w.symm w.rows w.nonpos (by omega) (by omega)

theorem Witness.multiply (a : Witness q) (h : Barrier.Hadamard H)
    (c : Fintype.card X = m) : Witness (m*q) := by
  obtain ⟨V,iV,A,z,w⟩ := a
  exact ⟨X × V,inferInstance,product H A,
    by rw [Fintype.card_prod,c,z,mul_left_comm],balanced h w⟩

theorem Witness.amicable (a : Witness q) (h : Amicable.Available m) : Witness (m*q) := by
  obtain ⟨V,iV,A,B,c,z⟩ := h
  exact a.multiply z.had c

theorem Witness.pow_two_mul (a : Witness q) (k : ℕ) : Witness (2^k*q) :=
  a.amicable (Amicable.available_dyadic k)

theorem one : Witness 1 :=
  ⟨Fin 4,inferInstance,KFour.C, Fintype.card_fin 4,
    ⟨⟨KFour.Csymm,KFour.Csign⟩,KFour.Crows,KFour.Cdot⟩⟩

theorem dyadic (k : ℕ) : Witness (2^k) := by simpa using one.pow_two_mul k

theorem skew_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    Witness (p^e) := KFour.prime_power p e hp he hq

end KLift

namespace Bip

/-- Every exact upper endpoint can be amplified by any Hadamard order. -/
theorem tensor_hadamard {q m : ℕ} (a : IsRamsey (q+1) (4*q+1)) (hq : 0 < q)
    {X : Type} [Fintype X] {H : X → X → ℤ} (h : Design.Hadamard H)
    (c : Fintype.card X = m) (hm : 0 < m) :
    IsRamsey (m*q+1) (4*(m*q)+1) := by
  by_cases h1 : q = 1
  · subst q
    simp only [mul_one]
    have b := KLift.one
    obtain ⟨V,iV,A,z,w⟩ := b
    have g : Good A := ⟨w.rows,w.nonpos⟩
    have e : tr A = A := funext (fun i => funext (fun j => w.symm j i))
    rw [show 4*m+1 = 4*(m+1)-3 by omega]
    apply exact_of_good (KLift.full h w.sign) (KLift.good h g)
      (KLift.good_transpose h (by rwa [e])) (by omega)
    rw [Fintype.card_prod,c,z]
    omega
  rw [show 4*q+1 = 4*(q+1)-3 by omega] at a
  obtain ⟨K,f,u,v⟩ := (characterization _ (by omega)).mp a
  have pos : 0 < m*q := Nat.mul_pos hm hq
  rw [show 4*(m*q)+1 = 4*(m*q+1)-3 by omega]
  apply exact_of_good (KLift.full h f) (KLift.good h u)
    (KLift.good_transpose h v) (by omega)
  rw [Fintype.card_prod,c,Fintype.card_fin,show 4*(q+1)-4 = 4*q by omega,
    mul_left_comm m 4]
  omega

theorem pow_two_mul {q : ℕ} (a : IsRamsey (q+1) (4*q+1)) (hq : 0 < q) (k : ℕ) :
    IsRamsey (2^k*q+1) (4*(2^k*q)+1) := by
  obtain ⟨X,iX,H,C,c,b⟩ := Amicable.available_dyadic k
  exact tensor_hadamard a hq (H := H) ⟨b.had.sign,b.had.orth⟩ c (by positivity)

end Bip
end Book

/-!
# Symmetric lifts of even multiples of odd prime powers

Eight layers suffice for any conference graph. Tensoring by symmetric
Hadamard matrices preserves the conclusion, as well as the lower bound
for complete bipartite graphs in a complete host.
-/

namespace Book
namespace KLift
open Barrier Finset

/-- Words list entries by rows, low bit first. A set bit gives -1. -/
def H := Board.bits 8 0x7bb7cfd1a965e2fc
def C := Board.bits 8 0xaa559978b44b8766

set_option maxRecDepth 8000
set_option maxHeartbeats 3200000

theorem had : Hadamard H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · unfold Sign; decide +kernel
  · decide +kernel

theorem base : KFour.Balanced C := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · decide +kernel
  · unfold Sign; decide +kernel
  · decide +kernel
  · decide +kernel

theorem anti : ∀ i j, cross H C i j = 0 := by decide +kernel

theorem twice_conference {V : Type} [Fintype V] {P : V → V → ℤ} (hp : Conference P) :
    Witness (2 * Fintype.card V) := by
  classical
  have v := tensor_valid had.toSigned base.valid hp
  refine ⟨Fin 8 × V,inferInstance,tensor H C P,?_,⟨⟨v.1,?_⟩,?_,?_⟩⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    omega
  · intro i j
    by_cases e : i=j
    · subst j
      simpa [tensor,hp.diag] using base.sign i.1 i.1
    · exact v.2 _ _ e
  · rintro ⟨i,x⟩
    rw [tensor_row H C hp]
    exact base.rows i
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    rw [tensor_dot H C hp,anti,zero_mul,add_zero]
    by_cases e : i=j
    · subst j
      have n : x ≠ y := fun z => ne (by rw [z])
      have d : 0 ≤ dot H i i := sum_nonneg (fun _ _ => mul_self_nonneg _)
      rw [hp.corr _ _ n,ite_eq_right n]
      omega
    · rw [had.orth _ _ e,zero_mul,zero_add]
      split
      · exact base.nonpos _ _ e
      · exact le_rfl

theorem twice_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e)) :
    Witness (2*p^e) := by
  obtain ⟨k,hk⟩ := ho
  by_cases h : p^e % 4 = 1
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨F,fF,P,c,v⟩ := has_conference_of_prime_power p e he h
    rw [← c]
    exact twice_conference v
  · simpa using (skew_prime_power p e hp he (by omega)).pow_two_mul 1

theorem dyadic_prime_power (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e)) :
    Witness (2^(k+1)*p^e) := by
  rw [pow_succ,mul_assoc]
  exact (twice_prime_power p e hp he ho).pow_two_mul k

end KLift

namespace Bip

theorem dyadic_prime_power (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd (p^e)) :
    IsRamsey (2^k*p^e+1) (4*(2^k*p^e)+1) :=
  pow_two_mul (odd_prime_power p e hp he ho) (pow_pos hp.pos _) k

theorem all_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    IsRamsey (p^e+1) (4*p^e+1) := by
  rcases hp.eq_two_or_odd with rfl|h
  · exact (KLift.dyadic e).bip (by positivity)
  · exact odd_prime_power p e hp he (by rw [Nat.odd_iff,Nat.pow_mod,h,one_pow]; rfl)

end Bip
end Book

/-!
# A symmetric extension to n = 2q + 2

Over a field of order q ≡ 3 modulo 4, the reflected character array
D(x,y)=χ(x+y) has its zeros on a symmetric permutation P. Use
D ⊗ H + P ⊗ C in the large block, then attach four extra indices.
The two order-eight matrices H and C commute. Every off-diagonal
row product of the resulting array is -4 or 0, and all row sums vanish.
-/

namespace Book
namespace KNext
open Finset Reflected

/-- Entries are in row order, with the first entry at bit zero.
Set bits give -1. -/
def B := Board.bits 4 0x69a5
def Q (i : Fin 4) (j : Fin 8) := EvenPair.word 0xd1a91d9a (8*i.val+j.val)
def H := Board.bits 8 0x033048562e1d9a84
def C := Board.bits 8 0xc4b64f522cea7523

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem Bsymm : ∀ i j, B i j = B j i := by decide +kernel
theorem Hsymm : ∀ i j, H i j = H j i := by decide +kernel
theorem Csymm : ∀ i j, C i j = C j i := by decide +kernel
theorem Bsign : ∀ i j, Sign (B i j) := by unfold Sign; decide +kernel
theorem Qsign : ∀ i j, Sign (Q i j) := by unfold Sign; decide +kernel
theorem Hsign : ∀ i j, Sign (H i j) := by unfold Sign; decide +kernel
theorem Csign : ∀ i j, Sign (C i j) := by unfold Sign; decide +kernel

private theorem Brows : ∀ i, row B i = 0 := by decide +kernel
private theorem Qrows : ∀ i, ∑ k, Q i k = 0 := by decide +kernel
private theorem combined : ∀ i, (∑ k, Q k i) + row C i = 0 := by decide +kernel
private theorem Hdot : ∀ i j, dot H i j = if i = j then 8 else 0 := by decide +kernel
private theorem commute : ∀ i j, corr H C i j = corr C H i j := by decide +kernel
private theorem Bdot : ∀ i j, i ≠ j → dot B i j ≤ 0 := by decide +kernel
private theorem Qdot : ∀ i j, i ≠ j → (∑ k, Q i k * Q j k) = 0 := by decide +kernel
private theorem mixed : ∀ i j, (∑ k, B i k * Q k j) + (∑ k, Q i k * C j k) ≤ 0 :=
  by decide +kernel
private theorem within : ∀ i j, i ≠ j → (∑ k, Q k i * Q k j) + dot C i j ≤ 0 :=
  by decide +kernel
private theorem between : ∀ i j, (∑ k, Q k i * Q k j) ≤ dot H i j := by decide +kernel

private theorem block_dot (a b c d : ℤ) (i j : Fin 8) :
    (∑ k, (a * H i k + b * C i k) * (c * H j k + d * C j k)) =
      a * c * dot H i j + b * d * dot C i j + (a * d + b * c) * corr H C i j := by
  have hm : b * c * corr H C i j = b * c * corr C H i j := by rw [commute]
  rw [add_mul (a * d), hm]
  unfold dot corr
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

variable {F : Type} [Zero F] [Fintype F] [DecidableEq F] {e : ℤ} (p : Kernel F e)

private def R (x y : F) : ℤ := if p.rev x = y then 1 else 0

abbrev Points (F : Type) := Fin 4 ⊕ (F × Fin 8)

def mat : Points F → Points F → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr (_,j) => Q i j
  | .inr (_,i), .inl j => Q j i
  | .inr (x,i), .inr (y,j) => p.D x y * H i j + R p x y * C i j

theorem signed : Barrier.Signed (mat p) := by
  constructor
  · rintro (i|⟨x,i⟩) (j|⟨y,j⟩)
    · exact Bsymm i j
    · rfl
    · rfl
    · have eq : p.rev x = y ↔ p.rev y = x :=
        ⟨fun h => by subst y; exact p.inv x, fun h => by subst x; exact p.inv y⟩
      simp only [mat, R, p.symm x y, Hsymm i j, Csymm i j, eq]
  · rintro (i|⟨x,i⟩) (j|⟨y,j⟩)
    · exact Bsign i j
    · exact Qsign i j
    · exact Qsign j i
    · by_cases h : p.rev x = y
      · subst y
        simpa [mat, R, p.zero] using Csign i j
      · simpa [mat,R,h] using Amicable.prod_sign (p.full x y h) (Hsign i j)

private theorem cell_sum (x : F) (i k : Fin 8) :
    (∑ z, (p.D x z * H i k + R p x z * C i k)) = C i k := by
  have d : ∑ z, p.D x z = 0 := p.rows x
  have u : ∑ z, R p x z = 1 := by simp [R]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, d, u, zero_mul, one_mul, zero_add]

theorem rows (u : Points F) : row (mat p) u = 0 := by
  unfold row
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases u with i|⟨x,i⟩
  · have a : ∑ k, B i k = 0 := Brows i
    simp [mat, a, Qrows]
  · simp only [mat]
    rw [sum_comm]
    simp_rw [cell_sum]
    exact combined _

private theorem mixed_dot (i : Fin 4) (x : F) (j : Fin 8) :
    dot (mat p) (.inl i) (.inr (x,j)) ≤ 0 := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mat]
  rw [sum_comm]
  simp only [← mul_sum, cell_sum]
  exact mixed _ _

private theorem Rdot (x y : F) : dot (R p) x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [dot, R]
  · simp [dot, R, h, p.inv.injective.ne h]

theorem products (x y : F) (i j : Fin 8) :
    dot (mat p) (.inr (x,i)) (.inr (y,j)) =
      (∑ k, Q k i * Q k j) +
      (dot p.D x y * dot H i j + (if x = y then dot C i j else 0)) := by
  have a : (∑ z, p.D x z * R p y z) = p.D x (p.rev y) := by simp [R, mul_ite]
  have b : (∑ z, R p x z * p.D y z) = p.D y (p.rev x) := by simp [R, ite_mul]
  have g : dot (mat p) (.inr (x,i)) (.inr (y,j)) =
      (∑ k, Q k i * Q k j) + (dot p.D x y * dot H i j + dot (R p) x y * dot C i j) := by
    unfold dot
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [mat, block_dot, sum_add_distrib, ← sum_mul, a, b, p.cross, zero_mul, add_zero]
    rfl
  rw [g, Rdot]
  split <;> simp

theorem nonpos (u v : Points F) (ne : u ≠ v) : dot (mat p) u v ≤ 0 := by
  rcases u with i|⟨x,i⟩ <;> rcases v with j|⟨y,j⟩
  · have n : i ≠ j := fun e => ne (by rw [e])
    unfold dot
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    have z := Bdot _ _ n
    unfold dot at z
    simpa [mat,Qdot _ _ n] using z
  · exact mixed_dot p _ _ _
  · have z : dot (mat p) (.inr (x,i)) (.inl j) = dot (mat p) (.inl j) (.inr (x,i)) :=
      sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [z]
    exact mixed_dot p _ _ _
  · rw [products]
    by_cases e : x=y
    · subst y
      have n : i ≠ j := fun h => ne (by rw [h])
      simpa [Hdot,n] using within _ _ n
    · rw [p.orth _ _ e,ite_eq_right e]
      have := between i j
      omega

theorem checked : KFour.Balanced (mat p) := ⟨signed p, rows p, nonpos p⟩

end KNext

theorem KLift.skew_next (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    KLift.Witness (2*p^e+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  let f := Reflected.paleyKernel (F := GaloisField p e) (by rw [card]; exact hq)
  refine ⟨KNext.Points (GaloisField p e),inferInstance,KNext.mat f,?_,KNext.checked f⟩
  unfold KNext.Points
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card]
  omega

end Book

/-!
# From a skew conference matrix of order n to a bipartite colouring

Normalize at one row and remove its index. The resulting skew core D
has row sums zero and distinct row products -1. The sign array
D ⊗ H + I ⊗ C uses the same two commuting blocks as Book.KFour.
No reflection of D is needed for the bipartite host.
-/

namespace Book.BipSkew
open Finset Amicable KFour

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

section Array

variable {V : Type} [Fintype V] {D : V → V → ℤ}

theorem Core.transpose (h : Core D) : Core (Bip.tr D) := by
  refine ⟨h.diag,fun i j ne => h.sign j i ne.symm,fun i j => h.skew j i,?_,?_⟩
  · intro x
    have z : ∑ y, D x y = 0 := h.rows x
    simp only [row, Bip.tr, h.skew _ x, sum_neg_distrib, z, neg_zero]
  · intro x y e
    have z := h.corr x y e
    simpa only [dot, Bip.tr, h.skew _ x, h.skew _ y, neg_mul_neg] using z

variable [DecidableEq V]

def array (D : V → V → ℤ) (u v : V × Fin 4) :=
  D u.1 v.1 * H u.2 v.2 + if u.1 = v.1 then C u.2 v.2 else 0

omit [Fintype V] in
theorem transpose (D : V → V → ℤ) : Bip.tr (array D) = array (Bip.tr D) := by
  funext u v
  simp only [Bip.tr,array,Hsymm v.2 u.2,Csymm v.2 u.2,eq_comm (a := v.1) (b := u.1)]

theorem full (h : Core D) : Bip.Full (array D) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y
  · subst y
    simpa [array,h.diag] using Csign i j
  · simpa [array,e] using prod_sign (h.sign x y e) (Hsign i j)

private theorem array_rows (h : Core D) (x : V) (i : Fin 4) : row (array D) (x,i) = 0 := by
  have e : ∑ z, D x z = 0 := h.rows x
  have c : ∑ k, C i k = 0 := Crows i
  unfold row
  rw [Fintype.sum_prod_type,sum_comm]
  simp [array,sum_add_distrib,← sum_mul,e,c]

private theorem products (h : Core D) (x y : V) (i j : Fin 4) :
    dot (array D) (x,i) (y,j) = dot D x y * dot H i j + if x=y then dot C i j else 0 := by
  have each (k : Fin 4) :
      (∑ z, array D (x,i) (z,k) * array D (y,j) (z,k)) =
        dot D x y * (H i k * H j k) +
        D x y * (H i k * C j k) + D y x * (C i k * H j k) +
        (if x=y then C i k * C j k else 0) := by
    have e : (∑ z, (D x z * H i k) * (D y z * H j k)) =
        dot D x y * (H i k * H j k) := by
      unfold dot
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    simp only [array, add_mul, mul_add, sum_add_distrib, e]
    by_cases n : x=y
    · subst y
      simp [mul_ite,ite_mul]
      ring
    · simp [mul_ite,ite_mul,n]
      ring
  have c : D x y * Reflected.corr H C i j + D y x * Reflected.corr C H i j = 0 := by
    rw [KFour.commute, h.skew x y]
    ring
  unfold dot
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [each, sum_add_distrib, ← mul_sum]
  unfold Reflected.corr at c
  rw [add_assoc _ (D x y * _),c,add_zero]
  by_cases e : x=y <;> simp [e,dot]

theorem good (h : Core D) : Bip.Good (array D) := by
  refine ⟨fun ⟨x,i⟩ => array_rows h x i, ?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ ne
  rw [products h, Hdot]
  by_cases e : x=y
  · subst y
    have n : i ≠ j := fun a => ne (by rw [a])
    simpa [n] using Cdot i j n
  · rw [h.corr _ _ e, ite_eq_right e]
    split <;> decide

end Array

theorem exact_value {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : Conference S) {n : ℕ} (hn : 2 ≤ n) (card : Fintype.card X = n) :
    Bip.IsRamsey n (4*n-3) := by
  classical
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have d := core b h
  refine Bip.exact_of_good (full d) (good d) ?_ hn ?_
  · rw [transpose]
    exact good d.transpose
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      card_erase_of_mem (mem_univ b), card_univ]
    omega

end Book.BipSkew

namespace Book.Bip

theorem of_skew {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : BipSkew.Conference S) {n : ℕ} (hn : 2 ≤ n) (card : Fintype.card X = n) :
    IsRamsey n (4*n-3) := BipSkew.exact_value h hn card

theorem of_amicable {n : ℕ} (a : Amicable.Available n) (hn : 2 ≤ n) :
    IsRamsey n (4*n-3) := by
  obtain ⟨X,iX,H,S,c,h⟩ := a
  exact of_skew (S := S) ⟨h.diag,h.sign,h.skew,h.orth⟩ hn c

theorem twice_skew_prime_power (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) :
    IsRamsey (2^k*(p^e+1)) (4*(2^k*(p^e+1))-3) := by
  have z : 1 ≤ 2^k := by exact pow_pos (by decide : 0 < (2:ℕ)) k
  have big := Nat.mul_le_mul_right (p^e+1) z
  exact of_amicable ((Amicable.available_paley p e hp he hq).pow_two_mul k) (by omega)

theorem dyadic_order (k : ℕ) (hk : k ≠ 0) : IsRamsey (2^k) (4*2^k-3) := by
  have h : k < 2^k := Nat.lt_pow_self (by decide)
  exact of_amicable (Amicable.available_dyadic k) (by omega)

end Book.Bip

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

/-!
# Skew conference certificates at orders 36, 52 and 76

These are small Goethals–Seidel arrays from good matrices. In each
quadrant of the 4-by-4 layout every row is a cyclic shift of the first.
The direction changes between diagonal and off-diagonal squares.
We verify all rows of the resulting matrix, independently of the search.
-/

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

def words36 : Fin 36 → ℕ := make 9 #[
  0x10000000101010000, 0x10001010101000100, 0x1000001000000, 0x10100000000010100,
  0x100000000010001, 0x10000000101010000, 0x1010101000001, 0x1000001000000,
  0x10100010100010101, 0x10100000000010100, 0x10000000101010000, 0x100000000010001,
  0x1010101000001, 0x10100010100010101, 0x10001010101000100, 0x10000000101010000]

theorem checked36 : BipSkew.Conference (Wide.entry words36) := by
  apply Wide.verify_skew <;> decide +kernel

def words52 : Fin 52 → ℕ := make 13 #[
  0x1000000000001010101010000, 0x1010000000101000000010100, 0x100010000010001000000, 0x1000000010000010000000100,
  0x101010000010101000001, 0x1000000000001010101010000, 0x10101000101000101010001, 0x100010000010001000000,
  0x1010001000101000100010101, 0x1000000010000010000000100, 0x1000000000001010101010000, 0x101010000010101000001,
  0x10101000101000101010001, 0x1010001000101000100010101, 0x1010000000101000000010100, 0x1000000000001010101010000]

theorem checked52 : BipSkew.Conference (Wide.entry words52) := by
  apply Wide.verify_skew <;> decide +kernel

def words76 : Fin 76 → ℕ := make 19 #[
  0x1000100000000000001010101010100010000, 0x10101000001000101000100000101010000, 0x1000101010001010000010100010101000100, 0x1000001010000000000000000010100000100,
  0x1000000010100010000010001010000000101, 0x1000100000000000001010101010100010000, 0x10100000101010101010101000001010001, 0x1000101010001010000010100010101000100,
  0x10000000100000101000001000000010001, 0x1000001010000000000000000010100000100, 0x1000100000000000001010101010100010000, 0x1000000010100010000010001010000000101,
  0x10100000101010101010101000001010001, 0x10000000100000101000001000000010001, 0x10101000001000101000100000101010000, 0x1000100000000000001010101010100010000]

theorem checked76 : BipSkew.Conference (Wide.entry words76) := by
  apply Wide.verify_skew <;> decide +kernel

end GoodBlocks

namespace Bip

theorem value_36 : IsRamsey 36 141 :=
  of_skew GoodBlocks.checked36 (by decide) (by decide)

theorem value_52 : IsRamsey 52 205 :=
  of_skew GoodBlocks.checked52 (by decide) (by decide)

theorem value_76 : IsRamsey 76 301 :=
  of_skew GoodBlocks.checked76 (by decide) (by decide)

end Bip
end Book

/-!
# Two possibly different induced subgraphs of a conference graph

The two sides need not be negatives of one another under a bijection.
For each of the eight layers a bit selects a side. The four by four
supports of H,C stay on one side while V goes across. Only products
on these supports are needed. This removes the signed reflection
assumption in the bipartite construction.
-/

namespace Book.BipEight
open Finset Amicable

structure Sides (R : Type) [Fintype R] where
  A : Bool → R → R → ℤ
  E : Bool → R → R → ℤ
  symA : ∀ s x y, A s x y = A s y x
  symE : ∀ s x y, E s x y = E (!s) y x
  diag : ∀ s x, A s x x = 0
  fullA : ∀ s x y, x ≠ y → Sign (A s x y)
  fullE : ∀ s x y, Sign (E s x y)
  rowA : ∀ s x, row (A s) x = -1
  rowE : ∀ s x, row (E s) x = 0
  orth : ∀ s x y, x ≠ y → dot (A s) x y + dot (E s) x y = -2
  mix : ∀ s x y, gram (A s) (E (!s)) x y = gram (E s) (A (!s)) x y

namespace Sides

structure Support (l : Layers) (r c : Fin 8 → Bool) : Prop where
  v : ∀ i j, r i = c j → l.V i j = 0
  h : ∀ i j, r i ≠ c j → l.H i j = 0
  same1 : ∀ i j, r i = r j → gram l.H l.V i j = 0
  same2 : ∀ i j, r i = r j → gram l.C l.V i j = 0
  other1 : ∀ i j, r i ≠ r j → gram l.C l.H i j = 0

def rSide (i : Fin 8) := decide (i.val < 3 ∨ i.val = 7)
def cSide (i : Fin 8) := decide (4 ≤ i.val)

theorem rc : Support blocks rSide cSide := by constructor <;> decide +kernel
theorem cr : Support blocks.dual cSide rSide := by constructor <;> decide +kernel

variable {l : Layers} {r c : Fin 8 → Bool}
open Layers

private theorem getBit {z : ℤ} (h : Sign z) : ∃ b, s b = z := by
  rcases h with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

set_option maxHeartbeats 400000 in
private theorem piece (h : l.Checks) (a b c d e f : ℤ) (i j : Fin 8) :
    (∑ k, l.cell a b c i k * l.cell d e f j k) =
    (a*d + b*e) * dot l.H i j + (a*e - b*d) * gram l.H l.V i j +
    (a*f) * gram l.H l.C i j + (c*d) * gram l.C l.H i j +
    (b*f) * gram l.V l.C i j + (c*e) * gram l.C l.V i j +
    (c*f) * dot l.C i j := by
  have n : b*e * dot l.H i j = b*e * dot l.V i j := by rw [h.norm]
  have m : -(b*d * gram l.H l.V i j) = b*d * gram l.V l.H i j := by
    rw [h.anti,mul_neg]
  rw [add_mul (a*d), sub_mul (a*e), n, sub_eq_add_neg, m]
  unfold dot gram
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by unfold cell; ring)

variable {R : Type} [Fintype R] [DecidableEq R]

private def unitAt (x y : R) : ℤ := if x = y then 1 else 0

def joined (l : Layers) (r : Fin 8 → Bool) (p : Sides R) :
    Fin 4 ⊕ (R × Fin 8) → Fin 4 ⊕ (R × Fin 8) → ℤ
  | .inl i, .inl j => l.B i j
  | .inl i, .inr (_,j) => l.Q i j
  | .inr (_,i), .inl j => l.T j i
  | .inr (x,i), .inr (y,j) => l.cell (p.A (r i) x y) (p.E (r i) x y) (unitAt x y) i j

theorem transpose (p : Sides R) (d : Support l r c) :
    Bip.tr (joined l r p) = joined l.dual c p := by
  funext u v
  rcases u with i|⟨x,i⟩ <;> rcases v with j|⟨y,j⟩
  · rfl
  · rfl
  · rfl
  · simp only [Bip.tr, joined, dual, cell, unitAt, eq_comm (a := y) (b := x)]
    by_cases z : r j = c i
    · rw [d.v _ _ z,z,p.symA (c i) y x]
      ring
    · have t : (!(r j)) = c i := by cases a : r j <;> cases b : c i <;> simp_all
      rw [d.h _ _ z,p.symE (r j) y x,t]
      ring

variable (p : Sides R)

theorem full (h : l.Checks) : Bip.Full (joined l r p) := by
  rintro (i|⟨x,i⟩) (j|⟨y,j⟩)
  · exact h.fullB i j
  · exact h.fullQ i j
  · exact h.fullT j i
  · obtain ⟨b,hb⟩ := getBit (p.fullE (r i) x y)
    by_cases e : x = y
    · subst y
      simpa [joined, unitAt, p.diag, ← hb] using h.full0 i j b
    · obtain ⟨a,ha⟩ := getBit (p.fullA (r i) x y e)
      simpa [joined, unitAt, e, ← ha, ← hb] using h.full i j a b

private theorem sum_cell (l : Layers) (r : Fin 8 → Bool) (x : R) (i k : Fin 8) :
    (∑ z, l.cell (p.A (r i) x z) (p.E (r i) x z) (unitAt x z) i k) = l.C i k - l.H i k := by
  have a : ∑ z, p.A (r i) x z = -1 := p.rowA _ _
  have b : ∑ z, p.E (r i) x z = 0 := p.rowE _ _
  have t : ∑ z, unitAt x z = 1 := by simp [unitAt]
  simp only [cell, sum_add_distrib, ← sum_mul, a, b, t]
  ring

theorem rows (r : Fin 8 → Bool) (h : l.Checks) (u : Fin 4 ⊕ (R × Fin 8)) : row (joined l r p) u = 0 := by
  unfold row
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases u with i|⟨x,i⟩
  · have a : ∑ k, l.B i k = 0 := h.rowB i
    simp [joined, a, h.rowQ]
  · simp only [joined]
    rw [sum_comm]
    simp_rw [sum_cell p l r]
    exact h.rowT _

private theorem mixed_dot (r : Fin 8 → Bool) (h : l.Checks) (i : Fin 4) (x : R) (j : Fin 8) :
    dot (joined l r p) (.inl i) (.inr (x,j)) ≤ 0 := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [joined]
  rw [sum_comm]
  simp only [← mul_sum, sum_cell p l r]
  exact h.mixed _ _

private theorem prod_unit (D : R → R → ℤ) (x y : R) :
    (∑ z, D x z * unitAt y z) = D x y := by simp [unitAt, mul_ite]

private theorem unit_prod (D : R → R → ℤ) (x y : R) :
    (∑ z, unitAt x z * D y z) = D y x := by simp [unitAt, ite_mul]


private theorem products (h : l.Checks) (d : Support l r c) (x y : R) (i j : Fin 8) :
    dot (joined l r p) (.inr (x,i)) (.inr (y,j)) =
      (dot (p.A (r i)) x y + dot (p.E (r i)) x y) * dot l.H i j +
      l.remnant (p.A (r i) x y) (p.E (r i) x y) (unitAt x y) i j := by
  unfold dot remnant
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [joined, piece h, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    prod_unit, unit_prod]
  by_cases same : r i = r j
  · rw [d.same1 _ _ same,d.same2 _ _ same,← same,p.symA (r i) y x]
    unfold dot
    ring
  · have other : r j = (!(r i)) := by
      cases hi : r i <;> cases hj : r j <;> simp_all
    have q :
        (∑ z, p.A (r i) x z * p.E (!(r i)) y z) -
          (∑ z, p.E (r i) x z * p.A (!(r i)) y z) = 0 :=
      sub_eq_zero.mpr (p.mix _ _ _)
    have e : i ≠ j := fun a => same (by rw [a])
    have ee := p.symE (r i) x y
    rw [d.other1 _ _ same,other,q,← ee]
    have hh : (∑ k, l.H i k * l.H j k) = 0 := h.orth _ _ e
    simp only [hh,dot]
    ring

private theorem nonpos (h : l.Checks) (d : Support l r c) (x y : R) (i j : Fin 8)
    (hne : (x,i) ≠ (y,j)) : dot (joined l r p) (.inr (x,i)) (.inr (y,j)) ≤ 0 := by
  rw [products p h d]
  obtain ⟨b,hb⟩ := getBit (p.fullE (r i) x y)
  by_cases e : x = y
  · subst y
    have hij : i ≠ j := fun he => hne (by rw [he])
    simpa [unitAt, h.orth _ _ hij, p.diag, ← hb] using h.same i j hij b
  · obtain ⟨a,ha⟩ := getBit (p.fullA (r i) x y e)
    rw [p.orth _ _ _ e, ← ha, ← hb, unitAt, ite_eq_right e]
    have := h.diff i j a b
    omega

theorem good (h : l.Checks) (d : Support l r c) : Bip.Good (joined l r p) := by
  refine ⟨rows p r h, ?_⟩
  rintro (i|⟨x,i⟩) (j|⟨y,j⟩) hne
  · have hij : i ≠ j := fun e => hne (by rw [e])
    unfold dot
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [joined]
    exact add_nonpos (h.corner _ _ hij) (sum_nonpos (fun _ _ => h.extra _ _ hij))
  · exact mixed_dot p r h _ _ _
  · have z : dot (joined l r p) (.inr (x,i)) (.inl j) =
        dot (joined l r p) (.inl j) (.inr (x,i)) := by
      unfold dot
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [z]
    exact mixed_dot p r h _ _ _
  · exact nonpos p h d x y i j (fun e => hne (congrArg Sum.inr e))

include p in
theorem exact_value {n : ℕ} (hn : 2 ≤ n) (card : 2*Fintype.card R + 2 = n) :
    Bip.IsRamsey n (4*n-3) := by
  have q := good p rows_ok rc
  have b : Bip.Good (Bip.tr (joined blocks rSide p)) := by
    rw [transpose p rc]
    exact good p columns_ok cr
  apply Bip.exact_of_good (full p rows_ok) q b hn
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

end Sides
end Book.BipEight

/-!
# One conference graph, two bipartite Ramsey numbers

Splitting at a vertex produces the two sides required by the eight-layer
construction. The order is the order of the graph plus one, as opposed to
the different order in the classical vertex deletion argument.
-/

namespace Book
namespace BipEight
open Finset Amicable

variable {V : Type} [Fintype V] {P : V → V → ℤ} (h : Conference P) (b : V)

private abbrev Fibre (P : V → V → ℤ) (b : V) (a : Bool) := {x : V // P b x = s a}

include h in
private theorem fibre_card (a : Bool) :
    2 * Fintype.card (Fibre P b a) + 1 = Fintype.card V := by
  classical
  have elem (x : V) :
      2 * (if P b x = s a then (1:ℤ) else 0) =
        1 + s a * P b x - (if x=b then 1 else 0) := by
    by_cases e : x=b
    · subst x
      cases a <;> simp [s,h.diag]
    rcases h.valid.2 b x (Ne.symm e) with r|r <;>
      cases a <;> norm_num [r,s,e]
  have sum := sum_congr (s₁ := univ) rfl (fun x _ => elem x)
  have r : ∑ x, P b x = 0 := h.balanced _
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,r,sum_const,card_univ,
    sum_ite_eq',mem_univ,↓reduceIte,nsmul_eq_mul,mul_one,mul_zero,add_zero] at sum
  have c : (∑ x, if P b x = s a then (1:ℤ) else 0) = Fintype.card (Fibre P b a) := by
    rw [← sum_filter]
    simp [Fibre,Fintype.card_subtype]
  rw [c] at sum
  omega

private abbrev HalfV (V : Type) [Fintype V] := Fin (Fintype.card V / 2)

noncomputable section

private def sideEquiv (h : Conference P) (a : Bool) : HalfV V ≃ Fibre P b a :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    have := fibre_card h b a
    omega)

private def pt (h : Conference P) (a : Bool) (i : HalfV V) : V :=
  (sideEquiv b h a i).val

private theorem edge (a : Bool) (i : HalfV V) : P b (pt b h a i) = s a :=
  (sideEquiv b h a i).property

private theorem pt_ne (a : Bool) (i : HalfV V) : pt b h a i ≠ b := by
  intro e
  have z := edge h b a i
  rw [e,h.diag] at z
  cases a <;> simp [s] at z

private theorem diff (a : Bool) (i j : HalfV V) : pt b h a i ≠ pt b h (!a) j := by
  intro e
  have z := edge h b a i
  rw [e,edge h b (!a) j] at z
  cases a <;> simp [s] at z

private theorem inj (a : Bool) : Function.Injective (pt b h a) :=
  fun _ _ eq => (sideEquiv b h a).injective (Subtype.ext eq)

private theorem sum_sides (a : Bool) (f : V → ℤ) :
    (∑ x, f x) = f b + (∑ i, f (pt b h a i)) + ∑ i, f (pt b h (!a) i) := by
  classical
  let g : Option (HalfV V) ⊕ HalfV V → V := Sum.elim (fun x =>
      match x with
      | none => b
      | some i => pt b h a i) (pt b h (!a))
  have one : Function.Injective g := by
    rintro (i|j) (z|k)
    · cases i <;> cases z
      · simp
      · exact fun e => False.elim (pt_ne h b a _ e.symm)
      · exact fun e => False.elim (pt_ne h b a _ e)
      · exact fun e => congrArg Sum.inl (congrArg some (inj h b a e))
    · cases i
      · exact fun e => False.elim (pt_ne h b (!a) _ e.symm)
      · exact fun e => False.elim (diff h b a _ _ e)
    · cases z
      · exact fun e => False.elim (pt_ne h b (!a) _ e)
      · exact fun e => False.elim (diff h b a _ _ e.symm)
    · exact fun e => congrArg Sum.inr (inj h b (!a) e)
  have sz : Fintype.card (Option (HalfV V) ⊕ HalfV V) = Fintype.card V := by
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    have := fibre_card h b a
    omega
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨one,sz⟩)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type,Fintype.sum_option]
  rfl

private theorem row_sides (a : Bool) (i : HalfV V) :
    (∑ j, P (pt b h a i) (pt b h a j)) = -s a ∧
      (∑ j, P (pt b h a i) (pt b h (!a) j)) = 0 := by
  have x := h.balanced (pt b h a i)
  have y := h.corr (pt b h a i) b (pt_ne h b a i)
  unfold row at x
  unfold dot at y
  rw [sum_sides h b a] at x y
  rw [h.valid.1 _ b,edge h b a i] at x
  simp only [h.diag,mul_zero,zero_add,edge h b a,edge h b (!a),← sum_mul] at y
  cases a <;> norm_num [s] at x y ⊢ <;> omega

private def split (h : Conference P) (b : V) : Sides (HalfV V) where
  A a i j := s a * P (pt b h a i) (pt b h a j)
  E a i j := P (pt b h a i) (pt b h (!a) j)
  symA a i j := by rw [h.valid.1]
  symE a i j := by rw [Bool.not_not,h.valid.1]
  diag a i := by rw [h.diag,mul_zero]
  fullA a i j ne := prod_sign (by cases a <;> simp [s,Sign])
      (h.valid.2 _ _ ((inj h b a).ne ne))
  fullE a i j := h.valid.2 _ _ (diff h b a i j)
  rowA a i := by
    unfold row
    rw [← mul_sum,(row_sides h b a i).1]
    cases a <;> decide
  rowE a i := (row_sides h b a i).2
  orth a i j ne := by
    have z := h.corr _ _ ((inj h b a).ne ne)
    unfold dot at z ⊢
    rw [sum_sides h b a, h.valid.1 _ b,h.valid.1 (pt b h a j) b,
      edge h b a i,edge h b a j] at z
    cases a <;> simp only [s,Bool.false_eq_true,↓reduceIte,
      one_mul,neg_mul,mul_neg,neg_neg] at z ⊢ <;> omega
  mix a i j := by
    have z := h.corr _ _ (diff h b a i j)
    unfold dot at z
    rw [sum_sides h b a, h.valid.1 _ b,h.valid.1 (pt b h (!a) j) b,
      edge h b a i,edge h b (!a) j] at z
    unfold gram
    rw [Bool.not_not]
    cases a <;> simp only [s,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,
      one_mul,neg_mul,mul_neg,sum_neg_distrib] at z ⊢ <;> omega

include h in
theorem plus_one (hp : 0 < Fintype.card V) :
    Bip.IsRamsey (Fintype.card V + 1) (4*Fintype.card V + 1) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hp
  have := fibre_card h p true
  rw [show 4*Fintype.card V + 1 = 4*(Fintype.card V + 1)-3 by omega]
  apply (split h p).exact_value (by omega)
  rw [Fintype.card_fin]
  omega

end
end BipEight

theorem Bip.from_conference_order {V : Type} [Fintype V] {P : V → V → ℤ} (h : Conference P)
    (hp : 0 < Fintype.card V) :
    Bip.IsRamsey (Fintype.card V + 1) (4*Fintype.card V + 1) := BipEight.plus_one h hp

end Book

/-!
# The Gritsenko graph

O. Gritsenko, On strongly regular graph with parameters (65; 32; 15; 16),
arXiv:2102.05432. We expanded the two permutation generators and edge
orbit representatives from SageMath's GritsenkoGraph. Adjacency is +1.
-/
namespace Book
namespace Gritsenko

def words : Array ℕ := #[
  0x101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000,
  0x101010001000000010001000100000101000100010001000100010101000101010001010100010000000101010101000100000000000000010101000000,
  0x10001010100000001000100010000000101010001000100010001000101010001010100010101000000010001010101010000000000000001000101000000,
  0x1010100010000000101000001000001010001010001000001000101010000010100010101000100000001010100010001000000000000000101010000010100,
  0x100010101000000010000010100000001010100000100010100010001010000010101000101010000000100010101000100000000000000010001010000010100,
  0x101010000000001010001000000010000010100000101000001010100000101010001010001000000010101010001010000000000000001010100000101000100,
  0x101000100000100000100010000000101000001010000010100010100000101000101010100000001000101000101010000000000000100010100000101010000,
  0x1000001000001000100000001010101000100010001000101000001010001010101000000010001010100010101000000000000010101000001010001000000,
  0x100000000010100010000000100010100010001000100010101000001010100010100010000000101010001010100010000000001000101000001010100000000,
  0x10000010001000000010101010000010100010001010000010100010100000100000100010101000101000101010000010001010000010100010000000000,
  0x101000100000001000101000101000001000101010000010101000001010000000001010100010101010001010000000101010000010101000000000000,
  0x100000100010000000101010100000000010100010100000101000101000001000001000101010001010001010100010100010100000101000100000000000000,
  0x1010001000000010001010001000001000001010100000101010000010100000000010101000101010100010101000001010100000101010000000000000000,
  0x100010000000001010100010000000101000101000001010001000101000100010001010100010101000101010000000101000001010100000000000000000100,
  0x1000100000100010101000000010000010101000001010100010000010001000101010001010100010101000100000101000001010001000000000000010000,
  0x1000001000101010000000100000101010000010101000100000100010100010101000101010001010001000000010000010101000000000000000001010100,
  0x100000000010101000100000001010001010000010100010001010001000001010100010101000101010100000001000000010100010000000000000100010100,
  0x100010101000101010100000100000100000101000000010001010100000000010101000001010100000000000001000000010101010001010001010100,
  0x10001000101010001010001010000000001010000010000000101010001000001000101000001010001000000000100000001000101000101010100010100,
  0x1000101010001010100010001000000010001000100000100010101000000010001010000010101000000000000000000010001010001010101000101000100,
  0x100010001010100010101000100000001000100010000000001010100010000000101010000010100010000000000000000000101010100010100010101010000,
  0x100010101000101000101000000010000010001000000010101000100000100010100000101010000000000000001000001010100010101010001010001000000,
  0x1010100010101010000010000000101000100000001000101010000000001010100000101000100000000000000010100010101000101000101010100000000,
  0x101010001010100000100000001000100010000000101010100000000010001000001010100000000000000010001010101010001010100010100010000000100,
  0x101000101010001010000000100010001000000010001010001000001000100000001010001000000000000000101010101000101010001010101000000010000,
  0x1010100010100000001000001010100000100010100010000000101000100010101000000000000000100010100000100010101000101010000000001010100,
  0x100010101000001000000010100010100000001010101000000010000010001010100010000000000000001010100000001010100010101000100000100010100,
  0x101000101000000010001000101000100010101010000000001010001000000000100000000000001000101000001010101010001010100000000010101000100,
  0x101010000010000000100010101010001000101000100000100000100010000010000000000000000010101000001010101000101010001000001000101010000,
  0x1010000000001000101010100010101010001000000010001010000000001000000000000010001010000010100010100010101000000010001010001010100,
  0x100000100000100010001010001010101010100000001000100000100000100000000000000000101010000010101000001010100010000000101010100010100,
  0x100000000010001010101000101000101000000010000010100000000010101000000000001010100000101010000000101010000000001010101000101000100,
  0x1000001000100010100010101010000010000000101000001000001000101000000000100010100000101000100000101000100000100010100010101010000,
  0x1000000010000010001010100000000000001010101010101000100000100010100010000010000010100000001000100010000010100000101010000010101,
  0x100000001000000000101010001000000000100010101010101010000000001010101000000000101000001000000010001000101000001010001010000010101,
  0x100000100010100010000010001000101010101010001000001000000000100000100010000010000010001010001010001000001010100000101000101,
  0x10000000001010101000000000100010101010101010100000000010000010000000001000101000000000101010100000100010100010100000101010001,
  0x1000000010101010000000100000001010101010100010000010000000001000001000100000100000001010101000001000100010101000001010001000101,
  0x100000001000101000100000001000001010101010101000000000100000100000000010001010000000100010100010100010001000101000001010100010001,
  0x101010100000000010000010001010101010000000100000000010101010000010001000001000101010000000100000101010000010100010001000101,
  0x10001010001000001000000000101010101000100000001000001000101000101000100000000010101000100000001010001010000010101000100010001,
  0x1010101000000000100000100000001010100000001000000000101010101000100010000000101010001000001000100010100000101010001000100000101,
  0x100010100010000010000000001000001010001000000010000010001010101010001000000010001010100000000010001010100000101000100010001010001,
  0x101000100000001000001000000010001000000010000000100010101010101010000000100010100010000000100010101000001010100010000010100000101,
  0x101010000000100000000010000000100010000000100000001010101010101000100000001010101000000010001000101000001010001000101000001010001,
  0x100000000010000010000000001010100000100000001000101010101010001000000010101010000000001000101000000010101000100010001000001010101,
  0x1000001000000000100000100010100000001000000010101010101010100000001000101000100000100010000010000010100010001000100010100010101,
  0x10000000100000000010101000101000000010001010101010101000000010001010001000000010001000100000101010000010001010000010101000001,
  0x100000001000001000101010000010000000101010101010100010000000101010100000001000100010000000101000101000100000101000101000001,
  0x101010000000101000000010101010000010101010000000100000001000000000101010001010100010100000000010001000100000100010101000000000101,
  0x101000100000101000001000101000101000101000100000001000000010000010001010100010101000001000001000100010000000001010100010000010001,
  0x100000001010000000101010100010101010001000001000000010000000100010101000101000100010000000101000100000001000101000100000001000101,
  0x1000001010000010001010001010101010100000000010000000100000001010100010101010001000000010000010001000000010101010000000100010001,
  0x10100000100010101000101000100010000010000000001000000010101010001010100010000000100000101010000000101010001000001000100000101,
  0x10100000001010100010101010001000000000100000100000001000101000101010001000100000001010001010000010001010100000000010001010001,
  0x101000001000101010001010001000000000100000000010000010001010100010100010100000000010001010100010100010100010000000101000001000001,
  0x101000000010101000101010100000000000001000001000000000101010001010101000001000001000100010101000001010101000000010000010100000001,
  0x10001010100010101000000010101000000000100000100010101000000000100010000010001000101000101010101000100000001000100010000000101,
  0x101010001010100010000010100010000010000000001010100010000010001000000000100010101010001010101010000000100010001000000010001,
  0x100010101000101010000000101000000000001000001000101000100000001000100000100000101010100010100010100000000010001010000000001010101,
  0x1010100010101000100000101000000000100000000010101010000000100010000000001010001010001010101000001000001000100000100000100010101,
  0x101010001010100000001010000010001000000000101010001000000010000000001000001010101000101000100010000010000010100000001000101000101,
  0x101000101010001000001010000000100010000010001010100000001000000000000010100010100010101010001000000000101000001000000010101010001,
  0x100010101000000010100000100010100000100010100010000000100000001010000010101000101010100000100000001010001000000000101010001000001,
  0x1010100010000010100000001010100000001010101000000010000000100000101000101010001010001010000000100000100010000010001010100000001]

def rows (i : Fin 65) : ℕ := words[i.val]'(by exact i.isLt)

set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

theorem checked : Conference (Wide.entry rows) := by
  apply Wide.verify <;> decide +kernel

end Gritsenko

theorem KTwo.value_17 : KTwo.IsRamsey 17 66 :=
  KTwo.of_conference Gritsenko.checked (by decide) (by decide)

theorem Bip.value_17 : Bip.IsRamsey 17 65 :=
  Bip.of_conference Gritsenko.checked (by decide) (by decide)

theorem Bip.value_66 : Bip.IsRamsey 66 261 :=
  Bip.from_conference_order Gritsenko.checked (by decide)

theorem Bip.value_86 : Bip.IsRamsey 86 341 :=
  Bip.from_conference_order Verma85.checked (by decide)

end Book

/-!
# Twenty-four layers

The pair gives n = 6q+1 for every positive conference graph order q.
Write an array in the form [[X+Y,X-Y],[X-Y,X+Y]]. In this description
the first matrix below uses two symmetric weighing matrices P,Q of
order 12 and weight 6 with complementary supports. The second uses
two symmetric arrays S,D with complementary supports and squares
5I - diag(J₃,J₃,J₃,J₃) and 9I - diag(J₃,J₃,J₃,J₃), respectively.
The two anticommutation identities are PS+SP=0 and QD+DQ=0.

The resulting second matrix has row products -8 for opposite partners
and -4 on each triple. The remaining off-diagonal products vanish.
The checks below work directly with the 24 by 24 matrices.
-/

namespace Book
namespace TwentyFour
open Barrier Anticommuting

def H := Board.bits 24 0xcb8331a641e15522d7ee0e9ddb15cbf51b2567b422d7cc498f78177b697dbdc67afeb0f8330cb41e1a622d1550e97ee15cddb1b2bf5b42567cc42d778198f69777bc67dbdb0fafe
def C := Board.bits 24 0x66085ea904add083332f430356a4859998469a661e555a2d2cbc33134cf30aab6d05979e85e6604ada90333d083032f448556a84699961e9a6a2d555c332cbcf3134b6d0aa79e059

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem H_had : Hadamard H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

theorem C_signed : Signed C := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel

theorem C_rows : ∀ i, row C i = 2 + 2 * C i i := by decide +kernel

theorem C_dot : ∀ i j : Fin 24, dot C i j =
    if i = j then 24 else if i.val % 12 = j.val % 12 then -8
    else if i.val / 3 = j.val / 3 then -4 else 0 := by
  decide +kernel

theorem anti : ∀ i j, cross H C i j = 0 := by decide +kernel

theorem checked : Pair H C where
  had := H_had
  valid := ⟨C_signed.symm, fun i j _ => C_signed.sign i j⟩
  rows := C_rows
  anti := anti
  products := by
    intro i j hij
    rw [C_dot, ite_eq_right hij]
    split_ifs <;> decide

end TwentyFour

theorem twentyfour_conference {V : Type} [Fintype V] {P : V → V → ℤ}
    (hp : Conference P) (hq : 0 < Fintype.card V) :
    IsBookRamsey (6 * Fintype.card V - 1) (6 * Fintype.card V + 1)
      (24 * Fintype.card V + 1) := by
  have hr := Anticommuting.exact_value (n := 6 * Fintype.card V + 1)
    TwentyFour.checked hp (by rw [Fintype.card_fin]; omega) (by omega) (by omega)
  rwa [show 6 * Fintype.card V + 1 - 2 = 6 * Fintype.card V - 1 by omega,
       show 4 * (6 * Fintype.card V + 1) - 3 = 24 * Fintype.card V + 1 by omega] at hr

theorem twentyfour_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p ^ e % 4 = 1) :
    IsBookRamsey (6 * p ^ e - 1) (6 * p ^ e + 1) (24 * p ^ e + 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, fF, X, hc, hX⟩ := has_conference_of_prime_power p e he hq
  rw [← hc]
  exact twentyfour_conference hX (by rw [hc]; exact pow_pos hp.pos _)

theorem value_245_247 : IsBookRamsey 245 247 985 :=
  twentyfour_prime_power 41 1 (by decide) (by decide) (by decide)

end Book

namespace Book

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem gap_two_odd_through_265 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 265) (ho : Odd n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  obtain ⟨k,hk⟩ := ho
  by_cases sm : n ≤ 63
  · exact gap_two_interval n lo sm (by omega)
  have a : 32 ≤ k := by omega
  have b : k ≤ 132 := by omega
  subst n
  interval_cases k
  · exact skew_prime_power 31 1 (by decide) (by decide) (by decide)
  · exact szekeres 67 1 (by decide) (by decide) (by decide)
  · exact value_67_69
  · exact szekeres 71 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 71 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 73 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 37 1 (by decide) (by decide) (by decide) (n := 77) (by decide) (by decide) (by decide)
  · exact szekeres 79 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 79 1 (by decide) (by decide) (by decide)
  · exact szekeres 83 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 83 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 43 1 (by decide) (by decide) (by decide)
  · exact value_87_89
  · exact odd_prime_power 89 1 (by decide) (by decide) (by decide)
  · exact value_91_93
  · exact value_93_95
  · exact skew_prime_power 47 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 97 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 7 2 (by decide) (by decide) (by decide) (n := 101) (by decide) (by decide) (by decide)
  · exact szekeres 103 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 103 1 (by decide) (by decide) (by decide)
  · exact szekeres 107 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 107 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 109 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available16 13 1 (by decide) (by decide) (by decide) (n := 113) (by decide) (by decide) (by decide)
  · exact odd_prime_power 113 1 (by decide) (by decide) (by decide)
  · exact (Amicable.available_dyadic 1).power (by decide) 29 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 59 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 59 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 11 2 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 61 1 (by decide) (by decide) (by decide) (n := 125) (by decide) (by decide) (by decide)
  · exact szekeres 127 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 127 1 (by decide) (by decide) (by decide)
  · exact szekeres 131 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 131 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 67 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 67 1 (by decide) (by decide) (by decide)
  · exact szekeres 139 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 139 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 71 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 71 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 73 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 73 1 (by decide) (by decide) (by decide) (n := 149) (by decide) (by decide) (by decide)
  · exact szekeres 151 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 151 1 (by decide) (by decide) (by decide)
  · exact value_153_155
  · exact Board.tile_prime_power Board.available12 5 2 (by decide) (by decide) (by decide) (n := 157) (by decide) (by decide) (by decide)
  · exact odd_prime_power 157 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 79 1 (by decide) (by decide) (by decide)
  · exact szekeres 163 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 163 1 (by decide) (by decide) (by decide)
  · exact szekeres 167 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 167 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 13 2 (by decide) (by decide) (by decide)
  · exact value_171_173
  · exact odd_prime_power 173 1 (by decide) (by decide) (by decide)
  · exact amicable_skew 43 1 1 (by decide) (by decide) (by decide)
  · exact szekeres 179 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 179 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 181 1 (by decide) (by decide) (by decide)
  · exact value_183_185
  · exact value_185_187
  · exact value_187_189
  · exact szekeres 191 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 191 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 193 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 97 1 (by decide) (by decide) (by decide) (n := 197) (by decide) (by decide) (by decide)
  · exact szekeres 199 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 199 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 101 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 101 1 (by decide) (by decide) (by decide) (n := 205) (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 103 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 103 1 (by decide) (by decide) (by decide)
  · exact szekeres 211 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 211 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 107 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 107 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 109 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 109 1 (by decide) (by decide) (by decide) (n := 221) (by decide) (by decide) (by decide)
  · exact szekeres 223 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 223 1 (by decide) (by decide) (by decide)
  · exact szekeres 227 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 227 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 229 1 (by decide) (by decide) (by decide)
  · exact amicable_prime_powers 3 1 29 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact odd_prime_power 233 1 (by decide) (by decide) (by decide)
  · exact value_235_237
  · exact szekeres 239 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 239 1 (by decide) (by decide) (by decide)
  · exact szekeres 3 5 (by decide) (by decide) (by decide)
  · exact odd_prime_power 3 5 (by decide) (by decide) (by decide)
  · exact value_245_247
  · exact design_prime_power 31 1 (by decide) (by decide) (by decide)
  · exact szekeres 251 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 251 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 127 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 127 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 257 1 (by decide) (by decide) (by decide)
  · exact odd_pair_prime_powers 5 2 5 1 (by decide) (by decide) ⟨12,rfl⟩ (by decide) (by decide) (by decide)
  · exact szekeres 263 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 263 1 (by decide) (by decide) (by decide)

end Book

/-!
# Three applications of the same signed designs

In all cases the row sum of the full array is zero and the diagonal is
negative. Transfer.three_iff explains the agreement of the three
avoidance properties. The ordinary upper bound requires a separate
arithmetic obstruction at order 4n−3.
-/

namespace Book
open Finset

theorem Walsh.Kit.bipartite {G I X : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    [Fintype X] {A : I → I → ℤ} {f : I → G} {v : I → X → ℤ}
    (h : Walsh.Kit A f v) {n : ℕ} (card : Fintype.card G * Fintype.card X + 4 = 4*n)
    (hn : 2 ≤ n) : Bip.IsRamsey n (4*n-3) := by
  classical
  exact Bip.regular h.valid h.diag h.rows h.nonpos hn (by rw [Fintype.card_prod,card])

theorem KTwo.value_189 : KTwo.IsRamsey 189 753 :=
  ⟨KTwo.nonsquare_upper 189 (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide)),
    KTwo.lower_189⟩

theorem Bip.value_189 : Bip.IsRamsey 189 753 :=
  Walsh.Case189.checked.bipartite (by simp) (by decide)

theorem triple_189 : IsBookRamsey 187 189 753 ∧ KTwo.IsRamsey 189 753 ∧ Bip.IsRamsey 189 753 :=
  ⟨value_187_189,KTwo.value_189,Bip.value_189⟩

theorem triple_60 :
    IsBookRamsey 58 60 237 ∧ KTwo.IsRamsey 60 237 ∧ Bip.IsRamsey 60 237 :=
  ⟨value_58_60,KTwo.value_60,Bip.value_60⟩

namespace Tile

theorem bipartite {T C X : Type} [Fintype T] [Fintype C] [Fintype X]
    {r : ℕ} {W : C → T → T → ℤ} (h : Tiling r W) {H : X → X → ℤ}
    (g : Design.Hadamard H) (hx : 2 ≤ Fintype.card X)
    (hs : Fintype.card T = (Fintype.card X - 2) * r + 1)
    {n : ℕ} (hc : Fintype.card T * Fintype.card X + 4 = 4*n) (hn : 2 ≤ n) :
    Bip.IsRamsey n (4*n-3) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have frame := Design.frame g p
  obtain ⟨v, hv⟩ := labels_exist h frame (by
    intro x
    have eq := active_card h x
    rw [hs, Nat.add_right_cancel_iff, Nat.mul_left_inj h.pos.ne'] at eq
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ p), card_univ]
    omega)
  exact Bip.regular (valid h hv) (diag h hv) (rows hv) (nonpos h hv) hn
    (by rw [Fintype.card_prod,hc])

end Tile

theorem tile_bipartite_host {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 4 ≤ u) (hc : Fintype.card X = 4*u) :
    let n := u*(16*u-7)+1
    Bip.IsRamsey n (4*n-3) := by
  obtain ⟨Y,C,_,_,W,hy,g⟩ := Tile.shape_large u hu
  have size : Fintype.card (Tile.Join.Points (Fin 4) Y) = 16*u-7 := by
    simp only [Tile.Join.Points, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hy]
    omega
  apply Tile.bipartite g h (by omega)
  · omega
  · rw [size, hc]
    ring
  · exact (show 2 ≤ 4 by decide).trans (Tile.parameters hu).1

theorem tile_bipartite_pp (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4=3) (hl : 15 ≤ p^e) :
    let u := (p^e+1)/4
    let n := u*(16*u-7)+1
    Bip.IsRamsey n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  exact tile_bipartite_host (Design.paley_hadamard (F := GaloisField p e)
    (by rw [card]; exact hq)) (by omega) (by rw [Fintype.card_option,card]; omega)

theorem Bip.value_366 : Bip.IsRamsey 366 1461 :=
  tile_bipartite_pp 19 1 (by decide) (by decide) (by decide) (by decide)

theorem triple_366 :
    IsBookRamsey 364 366 1461 ∧ KTwo.IsRamsey 366 1461 ∧ Bip.IsRamsey 366 1461 :=
  ⟨value_364_366,KTwo.value_366,Bip.value_366⟩

end Book

/-!
# A continuous initial segment for the bipartite Ramsey problem
-/

namespace Book.Bip
set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem through_77 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 77) :
    IsRamsey n (4*n-3) := by
  interval_cases n
  · exact KLift.one.bip (by decide)
  · exact all_prime_power 2 1 (by decide) (by decide)
  · exact all_prime_power 3 1 (by decide) (by decide)
  · exact all_prime_power 2 2 (by decide) (by decide)
  · exact value_6
  · exact dyadic_prime_power 3 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 7 1 (by decide) (by decide)
  · exact all_prime_power 2 3 (by decide) (by decide)
  · exact all_prime_power 3 2 (by decide) (by decide)
  · exact dyadic_prime_power 5 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_12
  · exact dyadic_prime_power 3 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 13 1 (by decide) (by decide)
  · exact dyadic_prime_power 7 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact of_prime_order 61 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_17
  · exact value_18
  · exact dyadic_prime_power 3 2 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 19 1 (by decide) (by decide)
  · exact dyadic_prime_power 5 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_22
  · exact dyadic_prime_power 11 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 23 1 (by decide) (by decide)
  · exact dyadic_prime_power 3 1 3 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 5 2 (by decide) (by decide)
  · exact dyadic_prime_power 13 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 3 3 (by decide) (by decide)
  · exact dyadic_prime_power 7 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 29 1 (by decide) (by decide)
  · exact of_prime_order 11 2 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 31 1 (by decide) (by decide)
  · exact all_prime_power 2 5 (by decide) (by decide)
  · exact value_34
  · exact dyadic_prime_power 17 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_36
  · exact dyadic_prime_power 3 2 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 37 1 (by decide) (by decide)
  · exact dyadic_prime_power 19 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact of_prime_order 157 1 (by decide) (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 5 1 3 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_42
  · exact of_prime_order 13 2 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 43 1 (by decide) (by decide)
  · exact dyadic_prime_power 11 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact of_prime_order 181 1 (by decide) (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 23 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 47 1 (by decide) (by decide)
  · exact dyadic_prime_power 3 1 4 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 7 2 (by decide) (by decide)
  · exact dyadic_prime_power 5 2 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_52
  · exact dyadic_prime_power 13 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_54
  · exact dyadic_prime_power 3 3 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact twice_skew_prime_power 3 3 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 7 1 3 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact of_prime_order 229 1 (by decide) (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 29 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_60
  · exact of_prime_order 241 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 61 1 (by decide) (by decide)
  · exact dyadic_prime_power 31 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact twice_skew_prime_power 31 1 1 (by decide) (by decide) (by decide)
  · exact all_prime_power 2 6 (by decide) (by decide)
  · exact value_66
  · exact pow_two_mul (q := 33) value_34 (by decide) 1
  · exact all_prime_power 67 1 (by decide) (by decide)
  · exact dyadic_prime_power 17 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact of_prime_order 277 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 281 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 71 1 (by decide) (by decide)
  · exact dyadic_prime_power 3 2 3 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact all_prime_power 73 1 (by decide) (by decide)
  · exact dyadic_prime_power 37 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact value_76
  · exact dyadic_prime_power 19 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)

end Book.Bip

/-!
# Balanced pairs with one-sided periodic correlation

Over an arbitrary finite abelian group, take two balanced sign sequences
A and B. If their periodic autocorrelations add to a nonpositive number
off the identity, the two-layer matrix works in both orientations for a
bipartite Ramsey lower bound. Neither sequence needs reflection symmetry.
-/

namespace Book.Bip.Pair
open Finset Double
variable {G : Type} [Fintype G] [AddCommGroup G] {A B : G → ℤ}

theorem good (ha : ∑ z, A z = 0) (hb : ∑ z, B z = 0)
    (bound : ∀ d, d ≠ 0 → Double.corr A B d ≤ 0) : Good (K A B) where
  off := dot_le_of bound
  rows := by
    rintro ⟨i,x⟩
    unfold row
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases i
    · change (∑ z, B (z-x)) + (∑ z, A (z-x)) = 0
      rw [show (∑ z, B (z-x)) = 0 from ((Equiv.subRight x).sum_comp B).trans hb,
        show (∑ z, A (z-x)) = 0 from ((Equiv.subRight x).sum_comp A).trans ha, zero_add]
    · change (∑ z, -A (x-z)) + (∑ z, B (x-z)) = 0
      rw [sum_neg_distrib, show (∑ z, A (x-z)) = 0 from ((Equiv.subLeft x).sum_comp A).trans ha,
        show (∑ z, B (x-z)) = 0 from ((Equiv.subLeft x).sum_comp B).trans hb,
        neg_zero, zero_add]

theorem reverse_corr (A B : G → ℤ) (d : G) :
    Double.corr (fun x => A (-x)) B d = Double.corr A B d := by
  unfold Double.corr
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subLeft (-d)) (fun z => A z * A (z+d))]
  apply sum_congr rfl
  intro z _
  change A (-z) * A (-(z+d)) = A (-d-z) * A (-d-z+d)
  rw [show -d-z = -(z+d) by abel, show -(z+d)+d = -z by abel, mul_comm]

theorem exact_value (sa : ∀ x, Sign (A x)) (sb : ∀ x, Sign (B x))
    (ha : ∑ z, A z = 0) (hb : ∑ z, B z = 0)
    (bound : ∀ d, d ≠ 0 → Double.corr A B d ≤ 0)
    {n : ℕ} (hn : 2 ≤ n) (size : Fintype.card G + 2 = 2*n) :
    IsRamsey n (4*n-3) := by
  have full : Full (K A B) := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j
    · exact sa _
    · exact sb _
    · exact sb _
    · change Sign (-A (x-y))
      rcases sa (x-y) with u|u <;> simp [Sign,u]
  refine exact_of_good full (good ha hb bound) ?_ hn ?_
  · have eq : tr (K A B) = K (fun x => A (-x)) B := by
      funext ⟨i,x⟩ ⟨j,y⟩
      cases i <;> cases j <;> simp [tr,K,neg_sub]
    rw [eq]
    apply good _ hb
    · intro d hd
      rw [reverse_corr]
      exact bound d hd
    · exact (Equiv.sum_comp (Equiv.neg G) A).trans ha
  · rw [Fintype.card_prod, Fintype.card_bool]
    omega

abbrev Check (idx : G → ℕ) (a b : ℕ) : Prop :=
  let A : G → ℤ := fun x => EvenPair.word a (idx x)
  let B : G → ℤ := fun x => EvenPair.word b (idx x)
  (∑ z, A z) = 0 ∧ (∑ z, B z) = 0 ∧
    (∀ d, d ≠ 0 → Double.corr A B d ≤ 0)

theorem of_index (n : ℕ) (idx : G → ℕ) (a b : ℕ) (h : Check idx a b)
    (hm : Fintype.card G + 2 = 2*n) (hn : 2 ≤ n) : IsRamsey n (4*n-3) := by
  rcases h with ⟨ha,hb,hc⟩
  have s (w : ℕ) (z : G) : Sign (EvenPair.word w (idx z)) := by
    unfold EvenPair.word Sign
    split <;> simp
  exact exact_value (s a) (s b) ha hb hc hn hm

theorem of_words (n m : ℕ) [NeZero m] (a b : ℕ)
    (h : Check (@Fin.val m) a b) (hm : m+2 = 2*n) (hn : 2 ≤ n) :
    IsRamsey n (4*n-3) :=
  of_index n (@Fin.val m) a b h (by rwa [Fintype.card_fin]) hn

end Book.Bip.Pair

/-!
# Two balanced cyclic pairs

Each hexadecimal word encodes one sign sequence, from the lowest bit
upwards. The matrices have order 308 and 580. None of the tests assume
the correctness of the external search for these four integers.
-/
namespace Book.Bip

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000

theorem value_78 : IsRamsey 78 309 :=
  Pair.of_words 78 154
    0x104f3c1351b978623172da888a5f06fdef493ae
    0x30e6beb17b21728298f2788a027526d46febb86
    (by decide +kernel) (by decide) (by decide)

theorem value_146 : IsRamsey 146 581 :=
  Pair.of_words 146 290
    0xf7470681eaa8d1065bb11c969026822eee1faf24a4ca9227d6e2a7237cc7ad7d9b6b887e
    0x157e5a6af602c922eff8c12b770625e060c1f7b2da878dacdc46a251118e70b9d619791fe
    (by decide +kernel) (by decide) (by decide)

end Book.Bip

/-!
# A pair for 134
-/
namespace Book.Bip
set_option maxRecDepth 25000 in
set_option maxHeartbeats 15000000 in
theorem value_134 : IsRamsey 134 533 :=
  Pair.of_words 134 266
    0x39b5998a5a4567e8eb93a471925d8195d7d1149cf719b8304bf4ef074305cad027e
    0x3d7eb08fb5d1d1be0264ab778a44c712c29416e395c37b600ea0d6860b2c99d7e7e
    (by decide +kernel) (by decide) (by decide)

end Book.Bip

/-!
# Two further skew conference matrices

The four cyclic seeds come from a search over good matrices. The proof
checks the signs, the skew relation and all the orthogonality equations.
-/
namespace Book.GoodBlocks
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def words92 : Fin 92 → ℕ := make 23 #[
  0x101000101000001010101000000000101000001000000, 0x101000001000100010001010001000100010000010100, 0x101000100010100000000000000000101000100010100, 0x101010000000101010101010101010100000001010100,
  0x10100010001000100000100010001000101000001, 0x101000101000001010101000000000101000001000000, 0x101010000000000000000000001010100000001, 0x101000100010100000000000000000101000100010100,
  0x10001000001010101010101010000010001000001, 0x101010000000101010101010101010100000001010100, 0x101000101000001010101000000000101000001000000, 0x10100010001000100000100010001000101000001,
  0x101010000000000000000000001010100000001, 0x10001000001010101010101010000010001000001, 0x101000001000100010001010001000100010000010100, 0x101000101000001010101000000000101000001000000]

theorem checked92 : BipSkew.Conference (Wide.entry words92) := by
  apply Wide.verify_skew <;> decide +kernel

def words124 : Fin 124 → ℕ := make 31 #[
  0x101000100000101010101010100000000000000010100010000010100, 0x1000101000100010101000101000101010001000101000100000000, 0x1000001010000010100010101000000000101010001010000010100000100, 0x100010001000000000101000000000101000000000100010001000000,
  0x1010100010000010001000000010000010000000100010000010001010101, 0x101000100000101010101010100000000000000010100010000010100, 0x1010001000100010101010000010101010000010101010001000100010101, 0x1000001010000010100010101000000000101010001010000010100000100,
  0x10100000101000001000000010101010000000100000101000001010001, 0x100010001000000000101000000000101000000000100010001000000, 0x101000100000101010101010100000000000000010100010000010100, 0x1010100010000010001000000010000010000000100010000010001010101,
  0x1010001000100010101010000010101010000010101010001000100010101, 0x10100000101000001000000010101010000000100000101000001010001, 0x1000101000100010101000101000101010001000101000100000000, 0x101000100000101010101010100000000000000010100010000010100]

theorem checked124 : BipSkew.Conference (Wide.entry words124) := by
  apply Wide.verify_skew <;> decide +kernel

end Book.GoodBlocks

namespace Book.Bip

theorem value_92 : IsRamsey 92 365 :=
  of_skew GoodBlocks.checked92 (by decide) (by decide)

theorem value_124 : IsRamsey 124 493 :=
  of_skew GoodBlocks.checked124 (by decide) (by decide)

end Book.Bip

namespace Book.Bip

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem through_129 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 129) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 77
  · exact through_77 n lo small
  have hh : 78 ≤ n := by omega
  interval_cases n
  · exact value_78
  · exact of_prime_order 313 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 79 1 (by decide) (by decide)
  · exact pow_two_mul (q := 40) (through_77 41 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 3 4 (by decide) (by decide)
  · exact pow_two_mul (q := 41) (through_77 42 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 83 1 (by decide) (by decide)
  · exact of_prime_order 337 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_86
  · exact pow_two_mul (q := 43) (through_77 44 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 349 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 353 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 89 1 (by decide) (by decide)
  · exact of_prime_order 19 2 (by decide) (by decide) (by decide) (by decide)
  · exact value_92
  · exact pow_two_mul (q := 46) (through_77 47 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 373 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 47) (through_77 48 (by decide) (by decide)) (by decide) 1
  · exact value_96
  · exact pow_two_mul (q := 48) (through_77 49 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 97 1 (by decide) (by decide)
  · exact pow_two_mul (q := 49) (through_77 50 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 397 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 401 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 101 1 (by decide) (by decide)
  · exact of_prime_order 409 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 103 1 (by decide) (by decide)
  · exact pow_two_mul (q := 52) (through_77 53 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 421 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 53) (through_77 54 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 107 1 (by decide) (by decide)
  · exact of_prime_order 433 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 109 1 (by decide) (by decide)
  · exact pow_two_mul (q := 55) (through_77 56 (by decide) (by decide)) (by decide) 1
  · exact twice_skew_prime_power 3 3 2 (by decide) (by decide) (by decide)
  · exact of_prime_order 449 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 113 1 (by decide) (by decide)
  · exact of_prime_order 457 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 461 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 58) (through_77 59 (by decide) (by decide)) (by decide) 1
  · exact from_conference_order Ridge117.conference (by decide)
  · exact pow_two_mul (q := 59) (through_77 60 (by decide) (by decide)) (by decide) 1
  · exact twice_skew_prime_power 59 1 1 (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 60) (through_77 61 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 11 2 (by decide) (by decide)
  · exact pow_two_mul (q := 61) (through_77 62 (by decide) (by decide)) (by decide) 1
  · exact value_124
  · exact pow_two_mul (q := 62) (through_77 63 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 5 3 (by decide) (by decide)
  · exact pow_two_mul (q := 63) (through_77 64 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 127 1 (by decide) (by decide)
  · exact all_prime_power 2 7 (by decide) (by decide)

end Book.Bip

/-!
# A four-orbit construction for the ordinary Ramsey problem

A simultaneous translation fixes all entries. It therefore suffices to
check row sums in one fibre and row products at each relative displacement.
The order-68 example is also invariant under multiplying the displacement by 4.
-/

namespace Book
namespace KOrbit
open Finset

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def matrix (a : I → I → G → ℤ) (u v : I × G) : ℤ :=
  a u.1 v.1 (v.2 - u.2)

theorem balanced (a : I → I → G → ℤ)
    (full : ∀ i j t, Sign (a i j t))
    (symm : ∀ i j t, a i j t = a j i (-t))
    (rows : ∀ i, ∑ k, ∑ t, a i k t = 0)
    (prod : ∀ i j d, i ≠ j ∨ d ≠ 0 →
      (∑ k, ∑ t, a i k t * a j k (t + d)) ≤ 0) :
    KFour.Balanced (matrix a) := by
  refine ⟨⟨?_, fun _ _ => full _ _ _⟩,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    exact (symm i j (y-x)).trans (by rw [neg_sub]; rfl)
  · rintro ⟨i,x⟩
    unfold row
    rw [Fintype.sum_prod_type]
    exact Eq.trans (sum_congr rfl (fun k _ => (Equiv.subRight x).sum_comp (a i k))) (rows i)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have diff : i ≠ j ∨ x - y ≠ 0 := by
      by_cases e : i = j
      · exact Or.inr (fun f => h (by rw [e, sub_eq_zero.mp f]))
      · exact Or.inl e
    unfold dot
    rw [Fintype.sum_prod_type]
    apply le_of_eq_of_le _ (prod i j (x-y) diff)
    apply sum_congr rfl
    intro k _
    rw [← (Equiv.subRight x).sum_comp (fun t => a i k t * a j k (t + (x-y)))]
    apply sum_congr rfl
    intro z _
    change a i k (z-x) * a j k (z-y) = a i k (z-x) * a j k (z-x+(x-y))
    rw [show z-x+(x-y) = z-y by abel]

/-- In each 4-by-4 block the least significant bit is the top left.
The block at displacement t occupies bits 16t through 16t + 15. -/
def entry (i j : Fin 4) (t : Fin 17) : ℤ :=
  EvenPair.word 0x902827f65c1b90285c1bebc5ebc527f627f6ebc5ebc55c1b90285c1b27f69028ca53
    (16*t.val + 4*i.val + j.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked : KFour.Balanced (matrix entry) :=
  balanced entry (by unfold Sign; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end KOrbit

theorem KLift.seventeen : KLift.Witness 17 :=
  ⟨Fin 4 × Fin 17, inferInstance, KOrbit.matrix KOrbit.entry,
    by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin], KOrbit.checked⟩

theorem KTwo.value_18 : KTwo.IsRamsey 18 69 :=
  KLift.seventeen.nonsquare (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

end Book

/-!
# A symmetric colouring from two unrelated matrices of the same order

Let D be the normalized core of a skew conference matrix of order q+1
and X the core of a symmetric Hadamard matrix of the same order.
The following two symmetric arrays have disjoint complementary supports.

  P = [[0,D],[Dᵀ,0]]         N = [[X,I],[I,−X]]

P has zero row sums. Their squares are qI − diag(J,J) and
(q+2)I − diag(J,J) respectively. In L(P,N) the off-diagonal row
products are all 0 or −4. No compatibility between D and X is needed.
-/

namespace Book
namespace KCross
open Finset Amicable BipSkew

variable {V : Type} [Fintype V] {D X : V → V → ℤ}

/-- Only the symmetry, signs and off-diagonal row products of X are used. -/
structure Companion (X : V → V → ℤ) : Prop extends Barrier.Signed X where
  corr : ∀ i j, i ≠ j → dot X i j = -1

section Delete

variable {Y : Type} [Fintype Y] [DecidableEq Y] {H : Y → Y → ℤ} (b : Y)

def cut (H : Y → Y → ℤ) (x y : Rest b) : ℤ := H x b * H y b * H x y

theorem companion (h : Barrier.Hadamard H) : Companion (cut b H) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    unfold cut
    rw [mul_comm (H i b) (H j b), h.symm i j]
  · exact fun i j => prod_sign (prod_sign (h.sign i b) (h.sign j b)) (h.sign i j)
  intro x y ne
  have d := h.orth (x : Y) y (fun e => ne (Subtype.ext e))
  have total (f : Y → ℤ) : ∑ i, f i = (∑ i : Rest b, f i) + f b := by
    rw [← sum_erase_add univ f (mem_univ b), ← sum_attach (univ.erase b) f]
    rfl
  unfold dot at d
  rw [total] at d
  have eq : (∑ i : Rest b, H x i * H y i) = -(H x b * H y b) :=
    eq_neg_of_add_eq_zero_left d
  calc
    dot (cut b H) x y = (H x b * H y b) * ∑ i : Rest b, H x i * H y i := by
      unfold dot cut
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rcases h.sign i b with e|e <;> rw [e] <;> ring
    _ = -1 := by rw [eq,mul_neg,square_sign (prod_sign (h.sign x b) (h.sign y b))]

end Delete

theorem Companion.reindex {W : Type} [Fintype W] (h : Companion X) (e : W ≃ V) :
    Companion (fun i j => X (e i) (e j)) := by
  refine ⟨⟨fun _ _ => h.symm _ _, fun _ _ => h.sign _ _⟩, ?_⟩
  intro i j n
  exact (e.sum_comp (fun k => X (e i) k * X (e j) k)).trans
    (h.corr _ _ (e.injective.ne n))

section Array

variable [DecidableEq V]

def unit (x y : V) : ℤ := if x = y then 1 else 0

def off (D : V → V → ℤ) := blocks 0 D (Bip.tr D) 0
def main (X : V → V → ℤ) := blocks X unit unit (-X)
def array (D X : V → V → ℤ) := combine (off D) (main X)

private theorem signed (d : Core D) (h : Companion X) : Barrier.Signed (array D X) := by
  have left (u v : V × Bool) : off D u v = off D v u := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b <;> rfl
  have right (u v : V × Bool) : main X u v = main X v u := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b <;> simp [main,blocks,h.symm i j,unit,eq_comm]
  have disjoint (u v : V × Bool) : Separate (off D u v) (main X u v) := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b
    · exact Or.inr ⟨rfl,h.sign i j⟩
    · by_cases e : i=j
      · subst j
        exact Or.inr ⟨d.diag i,Or.inr (ite_eq_left rfl)⟩
      · exact Or.inl ⟨d.sign i j e,ite_eq_right e⟩
    · by_cases e : i=j
      · subst j
        exact Or.inr ⟨d.diag i,Or.inr (ite_eq_left rfl)⟩
      · exact Or.inl ⟨d.sign j i (Ne.symm e),ite_eq_right e⟩
    · exact Or.inr ⟨rfl,neg_sign (h.sign i j)⟩
  constructor
  · intro u v
    simp only [array,combine,left u.1 v.1,right u.1 v.1,eq_comm (a := u.2) (b := v.2)]
  · intro u v
    rcases disjoint u.1 v.1 with ⟨hs,hz⟩|⟨hz,hs⟩
    · simpa [array,combine,hz] using hs
    · simp only [array,combine,hz,zero_add]
      split
      · exact hs
      · exact neg_sign hs

omit [DecidableEq V] in
private theorem off_rows (d : Core D) (u : V × Bool) : row (off D) u = 0 := by
  have z (x : V) : row (0 : V → V → ℤ) x = 0 := by simp [row]
  rcases u with ⟨x,a⟩
  cases a <;> simp [off,blocks_row,d.rows,d.transpose.rows,z]

private theorem core_gram (d : Core D) (x y : V) :
    gram D D x y = if x = y then (Fintype.card V : ℤ) - 1 else -1 := by
  by_cases e : x=y
  · subst y
    have term (j : V) : D x j * D x j = 1 - if x=j then 1 else 0 := by
      by_cases a : x=j
      · simp [a,d.diag]
      · simp [a,square_sign (d.sign _ _ a)]
    simp [gram,term,sum_sub_distrib]
  · rw [ite_eq_right e]
    exact d.corr _ _ e

private theorem x_gram (h : Companion X) (x y : V) :
    gram X X x y = if x = y then (Fintype.card V : ℤ) else -1 := by
  by_cases e : x=y
  · subst y
    simp [gram,square_sign (h.sign _ _)]
  · rw [ite_eq_right e]
    exact h.corr _ _ e

private theorem unit_left (A : V → V → ℤ) (x y : V) :
    gram unit A x y = A y x := by simp [gram,unit,ite_mul]

private theorem unit_right (A : V → V → ℤ) (x y : V) :
    gram A unit x y = A x y := by simp [gram,unit,mul_ite]

theorem off_gram (d : Core D) (x y : V) (a b : Bool) :
    gram (off D) (off D) (x,a) (y,b) =
      if a=b then (if x=y then (Fintype.card V : ℤ)-1 else -1) else 0 := by
  cases a <;> cases b <;> simp [off,blocks_gram,gram_zero_left,gram_zero_right,
    core_gram d,core_gram d.transpose]

theorem main_gram (h : Companion X) (x y : V) (a b : Bool) :
    gram (main X) (main X) (x,a) (y,b) =
      if a=b then (if x=y then (Fintype.card V : ℤ)+1 else -1) else 0 := by
  cases a <;> cases b <;> by_cases e : x=y <;>
    simp [main,blocks_gram,gram_neg_left,gram_neg_right,
      unit_left,unit_right,x_gram h,unit,h.symm y x,e,Ne.symm,add_comm]

theorem balanced (d : Core D) (h : Companion X) : KFour.Balanced (array D X) := by
  refine ⟨signed d h,?_,?_⟩
  · intro u
    rw [array,combine_row,off_rows d,mul_zero]
  · rintro ⟨⟨x,a⟩,s⟩ ⟨⟨y,b⟩,t⟩ ne
    change gram (array D X) (array D X) ((x,a),s) ((y,b),t) ≤ 0
    rw [array,combine_gram,off_gram d,main_gram h]
    by_cases p : a=b
    · subst b
      by_cases q : x=y
      · subst y
        have e : s ≠ t := fun h => ne (by rw [h])
        simp only [↓reduceIte,ite_eq_right e]
        omega
      · simp only [↓reduceIte,ite_eq_right q]
        split <;> decide
    · simp [p]

end Array
end KCross

namespace KLift
open BipSkew KCross Finset

/-- Both input matrices can have arbitrary finite index types. -/
theorem of_skew_symmetric {I J : Type} [Fintype I] [Fintype J] {S : I → I → ℤ}
    {H : J → J → ℤ} (s : BipSkew.Conference S) (h : Barrier.Hadamard H)
    {q : ℕ} (si : Fintype.card I = q+1) (sj : Fintype.card J = q+1) :
    Witness q := by
  classical
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have ci : Fintype.card (Rest b) = q := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ b),card_univ,si,Nat.add_sub_cancel]
  have cj : Fintype.card (Rest c) = q := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ c),card_univ,sj,Nat.add_sub_cancel]
  obtain ⟨e⟩ := Fintype.card_eq.mp (ci.trans cj.symm)
  refine ⟨(Rest b × Bool) × Bool, inferInstance, _, ?_,
    KCross.balanced (core b s) ((companion c h).reindex e)⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,ci]
  omega

theorem of_amicable {q : ℕ} (a : Amicable.Available (q+1)) : Witness q := by
  obtain ⟨I,iI,H,S,c,h⟩ := a
  exact of_skew_symmetric (S := S) ⟨h.diag,h.sign,h.skew,h.orth⟩ h.had c c

end KLift
end Book

/-!
# Applying the two-core construction at orders 36, 52 and 76

The symmetric Hadamard input comes from a bordered conference graph
by the Paley type II construction. The skew input is a separate certificate.
-/

namespace Book
namespace KCross
open Finset Amicable

variable {T : Type} [Fintype T] [DecidableEq T] {B : T → T → ℤ}

/-- The usual two-by-two replacement of a symmetric conference matrix. -/
def twice (B : T → T → ℤ) (u v : T × Bool) : ℤ :=
  B u.1 v.1 * F u.2 v.2 + if u.1 = v.1 then G u.2 v.2 else 0

theorem twice_had (h : Board.Border B) : Barrier.Hadamard (twice B) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u v
    simp only [twice,h.valid.1 u.1 v.1,F_symm u.2 v.2,G_symm u.2 v.2,
      eq_comm (a := u.1) (b := v.1)]
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i=j
    · subst j
      simpa [twice,h.diag] using G_sign a b
    · simpa [twice,e] using prod_sign (h.valid.2 _ _ e) (F_sign a b)
  rintro ⟨i,a⟩ ⟨j,b⟩ ne
  have each (c : Bool) :
      (∑ k, twice B (i,a) (k,c) * twice B (j,b) (k,c)) =
      dot B i j * (F a c * F b c) + B i j * (F a c * G b c) +
      B j i * (G a c * F b c) + (if i=j then G a c * G b c else 0) := by
    have m : (∑ k, B i k * F a c * (B j k * F b c)) =
        dot B i j * (F a c * F b c) := by
      unfold dot
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    simp only [twice,add_mul,mul_add,sum_add_distrib,m]
    by_cases e : i=j
    · subst j
      simp [ite_mul,mul_ite]
      ring
    · simp [ite_mul,mul_ite,e]
      ring
  unfold dot
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [each,sum_add_distrib,← mul_sum]
  have cancel : (∑ c, F a c * G b c) + (∑ c, G a c * F b c) = 0 := FG a b
  rw [h.valid.1 j i,add_assoc (dot B i j * _) (B i j * _),← mul_add,cancel,mul_zero,add_zero]
  by_cases e : i=j
  · subst j
    have n : a ≠ b := fun g => ne (by rw [g])
    have f : (∑ c, F a c * F b c) = 0 := (F_dot a b).trans (ite_eq_right n)
    have g : (∑ c, G a c * G b c) = 0 := (G_dot a b).trans (ite_eq_right n)
    simp only [↓reduceIte,f,g,mul_zero,add_zero]
  · simp [e,h.orth _ _ e]

end KCross

namespace KLift

theorem skew_and_conference {I J : Type} [Fintype I] [Fintype J] {S : I → I → ℤ}
    {A : J → J → ℤ} (s : BipSkew.Conference S) (a : Conference A)
    {q : ℕ} (si : Fintype.card I = q+1) (sj : 2*(Fintype.card J+1) = q+1)
    (hj : 0 < Fintype.card J) : Witness q := by
  classical
  apply of_skew_symmetric s (KCross.twice_had (Board.border_ok a hj)) si
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_bool,mul_comm,sj]

theorem skew_and_paley {I : Type} [Fintype I] {S : I → I → ℤ}
    (s : BipSkew.Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (si : Fintype.card I = 2*(p^e+1)) :
    Witness (2*p^e+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  exact skew_and_conference s
    (paley_conference (F := GaloisField p e) (by rw [card]; exact hq))
    (by omega) (by omega) Fintype.card_pos

theorem thirtyfive : Witness 35 :=
  skew_and_paley GoodBlocks.checked36 17 1 (by decide) (by decide) (by decide) (by decide)

theorem fiftyone : Witness 51 :=
  skew_and_paley GoodBlocks.checked52 5 2 (by decide) (by decide) (by decide) (by decide)

theorem seventyfive : Witness 75 :=
  skew_and_paley GoodBlocks.checked76 37 1 (by decide) (by decide) (by decide) (by decide)

end KLift

namespace KTwo

theorem value_36 : IsRamsey 36 141 :=
  KLift.thirtyfive.nonsquare (by decide)
    (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

theorem lower_52 : ∀ m, m < 205 → ¬Forces m 52 := KLift.fiftyone.lower

theorem value_76 : IsRamsey 76 301 :=
  KLift.seventyfive.nonsquare (by decide)
    (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide))

end KTwo
end Book

/-!
# Two additional orders via symmetric propus matrices

For the symmetric input we use the first difference families listed
for (23;9,10,10,8;14) and (31;13,14,14,11;21) in
"Construction of symmetric Hadamard matrices", arXiv:1708.05098,
pp. 14 and 16. The skew input comes independently from Book.MoreBlocks.
The kernel checks every row against every other row of each matrix.
-/

namespace Book
namespace KPropus
open Wide

/-- Each byte is 0 or 1. A 1 gives a negative sign. -/
def mat {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) := bitSign (w i) j

theorem verify {n : ℕ} (w : Fin n → ℕ) (small : n < 255)
    (size : ∀ i, w i >>> (8*n) = 0)
    (bin : ∀ i j : Fin n, digit (w i) j.val ≤ 1)
    (symm : ∀ i j, digit (w i) j.val = digit (w j) i.val)
    (dist : ∀ i j, i ≠ j → 2*((w i ^^^ w j)%255) = n) :
    Barrier.Hadamard (mat w) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    unfold mat bitSign
    rw [symm i j]
  · intro i j
    have := bin i j
    unfold mat bitSign Sign
    omega
  · intro i j e
    have a := bitSign_gram small (size i) (size j) (bin i) (bin j)
    have b := dist i j e
    unfold dot mat
    omega

private def turn (v a z : ℕ) :=
  ((z + (z <<< (8*v))) >>> (8*a)) % (1 <<< (8*v))

/-- The five inputs encode A, reversed B, reversed D, B and D.
The four copies of A are circulant. Other blocks use reversed shifts. -/
def propus (v a rb rd b d : ℕ) (i : Fin (4*v)) : ℕ :=
  let m := ((1 <<< (8*v))-1)/255
  let seed := #[m-a, rb, rb, rd, rb, d, a, m-b, rb, a, m-d, b, rd, m-b, b, a]
  let k := i.val / v
  let t := i.val % v
  let phase := if k = 1 then 2 else if k = 2 then 1 else k
  let word := fun j => turn v (if phase=j then v-t else t) (seed[4*k+j]?.getD 0)
  word 0 + (word 1 <<< (8*v)) + (word 2 <<< (16*v)) + (word 3 <<< (24*v))

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

def words92 : Fin 92 → ℕ := propus 23
  0x1010000010000000100000100000001000001010001
  0x1000101010100000000010100000000010000010001
  0x1010000010000000001010001010100000000000000
  0x1000001000000000101000000000101010100010001
  0x101010001010000000001000001010000

theorem checked92 : Barrier.Hadamard (mat words92) := by
  apply verify <;> decide +kernel

def words124 : Fin 124 → ℕ := propus 31
  0x1010000010000010000010100000000000001010000010000010000010101
  0x100000000010000000000010101010001000101000001000100010101
  0x1000001000100000000010000000101000000010001000100000000000101
  0x1010001000100000101000100010101010000000000010000000001000001
  0x1000000000001000100010000000101000000010000000001000100000101

theorem checked124 : Barrier.Hadamard (mat words124) := by
  apply verify <;> decide +kernel

end KPropus

theorem KLift.ninetyone : KLift.Witness 91 :=
  KLift.of_skew_symmetric GoodBlocks.checked92 KPropus.checked92
    (Fintype.card_fin _) (Fintype.card_fin _)

theorem KLift.oneTwentyThree : KLift.Witness 123 :=
  KLift.of_skew_symmetric GoodBlocks.checked124 KPropus.checked124
    (Fintype.card_fin _) (Fintype.card_fin _)

theorem KTwo.lower_92 : ∀ m, m < 365 → ¬ KTwo.Forces m 92 :=
  KLift.ninetyone.lower

theorem KTwo.lower_124 : ∀ m, m < 493 → ¬ KTwo.Forces m 124 :=
  KLift.oneTwentyThree.lower

end Book

/-!
# Multiplying signed path arrays

An arc array occupies an interval of positive shifts. Pairs of edges
with a common endpoint cancel in pairs at the same displacement.
The two-by-two arrays here have a reflection interchanging the labels
at each end.

The product joins an edge of the first array and an edge of the second
array. Use mixed-radix order, and multiply their signs by the Hadamard
entry on the two labels at the join. Degrees a,b give degree 2ab.
With repeated factors of degree 1 this is a binary path, signed by
(-1)^(sum of products of consecutive bits).
-/

namespace Book.WalshShift
open Finset

/-- Swapping the arguments gives the second member of the new pair. -/
structure Pairing {E I : Type} (src dst : E → I) (sg pos : E → ℤ)
    (m : E → E → E) (x y : E) : Prop where
  first : src (m x y) = src x
  second : src (m y x) = src y
  common : dst (m x y) = dst (m y x)
  neg : sg (m x y) * sg (m y x) = -(sg x * sg y)
  disp : pos (m x y) - pos (m y x) = pos x - pos y
  inv : m (m x y) (m y x) = x

/-- Width w counts the directed edges before reflection. -/
structure Arc (I : Type) (w : ℕ) where
  E : Type
  ft : Fintype E
  card : @Fintype.card E ft = w
  pos : E → ℤ
  span : ∀ x, 0 ≤ pos x ∧ pos x < w
  inj : Function.Injective pos
  src : E → I
  dst : E → I
  sg : E → ℤ
  sign : ∀ x, Sign (sg x)
  fwd : E → E → E
  rev : E → E → E
  front : ∀ x y, x ≠ y → dst x = dst y → Pairing src dst sg pos fwd x y
  back : ∀ x y, x ≠ y → src x = src y → Pairing dst src sg pos rev x y

attribute [instance] Arc.ft

/-- Reflection interchanges the labels at each end. -/
structure Balanced (w : ℕ) where
  arr : Arc Bool (2*w)
  flip : arr.E → arr.E
  left : ∀ x, arr.src (flip x) = !arr.src x
  right : ∀ x, arr.dst (flip x) = !arr.dst x
  undo : ∀ x, flip (flip x) = x

namespace Balanced
variable {a b : ℕ} (A : Balanced a) (B : Balanced b)

private theorem bool_sum (f : Bool → ℤ) (x : Bool) :
    f x + f (!x) = f false + f true := by
  cases x <;> simp [add_comm]

theorem weights (f g : Bool → ℤ) :
    (∑ x, (f (A.arr.src x) + g (A.arr.dst x))) =
      (a : ℤ) * (f false + f true + g false + g true) := by
  let h (x : A.arr.E) := f (A.arr.src x) + g (A.arr.dst x)
  let e : A.arr.E ≃ A.arr.E := ⟨A.flip,A.flip,A.undo,A.undo⟩
  have eq (x : A.arr.E) : h x + h (e x) = f false + f true + g false + g true := by
    change h x + h (A.flip x) = _
    unfold h
    rw [A.left,A.right]
    linear_combination bool_sum f (A.arr.src x) + bool_sum g (A.arr.dst x)
  have r : (∑ x, (h x + h (e x))) = ∑ _x : A.arr.E,
      (f false + f true + g false + g true) := sum_congr rfl fun x _ => eq x
  rw [sum_add_distrib, Equiv.sum_comp e h, sum_const, card_univ, A.arr.card, nsmul_eq_mul] at r
  push_cast at r
  change (∑ x, h x) = _
  linarith only [r]

private def phase (i j : Bool) : ℤ := if i && j then -1 else 1

private theorem unit (i j : Bool) : phase i j * phase i j = 1 := by
  cases i <;> cases j <;> decide

private theorem alt_right (i j u : Bool) (h : i ≠ j) :
    phase i (!u) * phase j (!u) = -(phase i u * phase j u) := by
  revert h
  cases i <;> cases j <;> cases u <;> decide

private theorem alt_left (i j u : Bool) (h : i ≠ j) :
    phase (!u) i * phase (!u) j = -(phase u i * phase u j) := by
  revert h
  cases i <;> cases j <;> cases u <;> decide

private theorem sq {x : ℤ} (h : Sign x) : x*x = 1 := by
  rcases h with h | h <;> rw [h] <;> decide

private theorem separate (i j k r s t : ℤ) :
    i*j*k*(r*s*t) = i*r*(j*s)*(k*t) := by ring

private theorem ne_pair {E I : Type} {src dst : E → I} {sg pos : E → ℤ} {m : E → E → E}
    {x y : E} (p : Pairing src dst sg pos m x y) (inj : Function.Injective pos)
    (hne : x ≠ y) : m x y ≠ m y x := by
  intro h
  have d := p.disp
  rw [h] at d
  exact hne (inj (by omega))

private def position (x : A.arr.E × B.arr.E) : ℤ :=
  (2*b : ℤ) * A.arr.pos x.1 + B.arr.pos x.2
private def src (x : A.arr.E × B.arr.E) : Bool := A.arr.src x.1
private def dst (x : A.arr.E × B.arr.E) : Bool := B.arr.dst x.2
private def sg (x : A.arr.E × B.arr.E) : ℤ :=
  A.arr.sg x.1 * B.arr.sg x.2 * phase (A.arr.dst x.1) (B.arr.src x.2)

private noncomputable def fwd (x y : A.arr.E × B.arr.E) : A.arr.E × B.arr.E :=
  open Classical in
  if x.2 = y.2 then
    if A.arr.dst x.1 = A.arr.dst y.1 then (A.arr.fwd x.1 y.1, x.2) else (x.1,B.flip x.2)
  else (x.1,B.arr.fwd x.2 y.2)

private noncomputable def rev (x y : A.arr.E × B.arr.E) : A.arr.E × B.arr.E :=
  open Classical in
  if x.1 = y.1 then
    if B.arr.src x.2 = B.arr.src y.2 then (x.1,B.arr.rev x.2 y.2) else (A.flip x.1,x.2)
  else (A.arr.rev x.1 y.1,x.2)

private theorem front (x y : A.arr.E × B.arr.E) (h : x ≠ y) (he : dst A B x = dst A B y) :
    Pairing (src A B) (dst A B) (sg A B) (position A B) (fwd A B) x y := by
  classical
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  change B.arr.dst i = B.arr.dst j at he
  by_cases e : i = j
  · subst j
    have hn : x ≠ y := fun q => h (Prod.ext q rfl)
    by_cases g : A.arr.dst x = A.arr.dst y
    · have m := A.arr.front x y hn g
      constructor <;> simp only [src, dst, sg, position, fwd, g, ↓reduceIte, m.common,
        m.first, m.second, m.inv]
      · rw [separate, m.neg, unit, separate (A.arr.sg x), unit]
        ring
      · linear_combination (2*b : ℤ) * m.disp
    · constructor <;> simp only [src, dst, sg, position, fwd, ↓reduceIte, ite_eq_right g,
        ite_eq_right (Ne.symm g), B.left, B.undo]
      · rw [separate, alt_right _ _ _ g, sq (B.arr.sign (B.flip i)),
          separate (A.arr.sg x), sq (B.arr.sign i)]
        ring
      · ring
  · have m := B.arr.front i j e he
    have ne := ne_pair m B.arr.inj e
    constructor <;> simp only [src, dst, sg, position, fwd, ite_eq_right e,
      ite_eq_right (Ne.symm e), ite_eq_right ne, m.common, m.first, m.second, m.inv]
    · rw [separate, m.neg, separate (A.arr.sg x)]
      ring
    · linear_combination m.disp

private theorem back (x y : A.arr.E × B.arr.E) (h : x ≠ y) (he : src A B x = src A B y) :
    Pairing (dst A B) (src A B) (sg A B) (position A B) (rev A B) x y := by
  classical
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  change A.arr.src x = A.arr.src y at he
  by_cases e : x = y
  · subst y
    have hn : i ≠ j := fun q => h (Prod.ext rfl q)
    by_cases g : B.arr.src i = B.arr.src j
    · have m := B.arr.back i j hn g
      constructor <;> simp only [src, dst, sg, position, rev, g, ↓reduceIte, m.common,
        m.first, m.second, m.inv]
      · rw [separate, m.neg, unit, separate (A.arr.sg x), unit]
        ring
      · linear_combination m.disp
    · constructor <;> simp only [src, dst, sg, position, rev, ↓reduceIte, ite_eq_right g,
        ite_eq_right (Ne.symm g), A.right, A.undo]
      · rw [separate, alt_left _ _ _ g, sq (A.arr.sign (A.flip x)),
          separate (A.arr.sg x), sq (A.arr.sign x)]
        ring
      · ring
  · have m := A.arr.back x y e he
    have ne := ne_pair m A.arr.inj e
    constructor <;> simp only [src, dst, sg, position, rev, ite_eq_right e,
      ite_eq_right (Ne.symm e), ite_eq_right ne, m.common, m.first, m.second, m.inv]
    · rw [separate, m.neg, separate (A.arr.sg x)]
      ring
    · linear_combination (2*b : ℤ) * m.disp

/-- A product construction requiring only the two finite arrays. -/
noncomputable def multiply : Balanced (a*b*2) where
  arr := {
    E := A.arr.E × B.arr.E
    ft := inferInstance
    card := by rw [Fintype.card_prod, A.arr.card, B.arr.card]; ring
    pos := position A B
    span := by
      intro x
      have p := A.arr.span x.1
      have q := B.arr.span x.2
      have u : A.arr.pos x.1 + 1 ≤ 2*a := by omega
      have t := mul_le_mul_of_nonneg_left u (by positivity : (0:ℤ) ≤ 2*b)
      unfold position
      push_cast at q ⊢
      exact ⟨add_nonneg (mul_nonneg (by positivity) p.1) q.1, by linarith only [t, q.2]⟩
    inj := by
      intro x y e
      have m := B.arr.span x.2
      have n := B.arr.span y.2
      unfold position at e
      push_cast at m n
      have g : A.arr.pos x.1 = A.arr.pos y.1 := by
        by_contra h
        have h' : A.arr.pos x.1 + 1 ≤ A.arr.pos y.1 ∨
            A.arr.pos y.1 + 1 ≤ A.arr.pos x.1 := by omega
        rcases h' with u | u <;>
          have t := mul_le_mul_of_nonneg_left u (by positivity : (0:ℤ) ≤ 2*b) <;>
          linarith only [m.1,m.2,n.1,n.2,t,e]
      rw [g] at e
      exact Prod.ext (A.arr.inj g) (B.arr.inj (by omega))
    src := src A B
    dst := dst A B
    sg := sg A B
    sign := by
      intro x
      unfold sg
      rcases A.arr.sign x.1 with h | h <;> rcases B.arr.sign x.2 with g | g <;>
        rw [h,g] <;> cases A.arr.dst x.1 <;> cases B.arr.src x.2 <;>
          unfold Sign <;> decide
    fwd := fwd A B
    rev := rev A B
    front := front A B
    back := back A B
  }
  flip := fun x => (A.flip x.1,B.flip x.2)
  left := fun x => A.left x.1
  right := fun x => B.right x.2
  undo := by intro x; simp only [A.undo,B.undo]

/-- Two isolated edges. -/
def one : Balanced 1 where
  arr := {
    E := Bool
    ft := inferInstance
    card := by decide
    pos := fun b => if b then 1 else 0
    span := by decide
    inj := by intro a b; cases a <;> cases b <;> decide
    src := id
    dst := id
    sg := fun _ => 1
    sign := by unfold Sign; decide
    fwd := fun x _ => x
    rev := fun x _ => x
    front := fun _ _ ne e => False.elim (ne e)
    back := fun _ _ ne e => False.elim (ne e)
  }
  flip := Bool.not
  left := fun _ => rfl
  right := fun _ => rfl
  undo := Bool.not_not

noncomputable def binary : (k : ℕ) → Balanced (2^k)
  | 0 => one
  | k+1 => by
    rw [pow_succ]
    simpa only [Nat.mul_one] using (binary k).multiply one

end Balanced
end Book.WalshShift

/-!
# Joining disjoint signed path arrays

Each block uses an interval of Walsh labels and an interval of shifts.
Concatenating blocks merely adds their endpoint weights. In particular
we can put three balanced arrays on twelve of the fifteen nonconstant
Walsh labels, use two more for an isolated edge, and reserve label 0
for a negative loop.
-/

namespace Book.WalshShift
open Finset

/-- Support of a block lies in the half-open label interval [lo,hi).
All sources are distinct from all targets. -/
structure Block (lo hi n : ℕ) where
  arr : Arc (Fin 15) n
  left : ∀ x, lo ≤ (arr.src x).val ∧ (arr.src x).val < hi
  right : ∀ x, lo ≤ (arr.dst x).val ∧ (arr.dst x).val < hi
  split : ∀ x y, arr.src x ≠ arr.dst y

namespace Block

variable {l t h n m : ℕ}

def eval (A : Block l h n) (f : Fin 15 → ℤ) : ℤ :=
  ∑ x, (f (A.arr.src x) + f (A.arr.dst x))

private def combine {X Y : Type} (p : X → X → X) (q : Y → Y → Y) :
    X ⊕ Y → X ⊕ Y → X ⊕ Y
  | .inl x, .inl y => .inl (p x y)
  | .inr x, .inr y => .inr (q x y)
  | x, _ => x

private theorem apart {a b : Fin 15} (p : a.val < t) (q : t ≤ b.val) : a ≠ b := by
  intro e
  subst b
  omega

def join (A : Block l t n) (B : Block t h m) (lt : l ≤ t) (th : t ≤ h) :
    Block l h (n+m) where
  arr := {
    E := A.arr.E ⊕ B.arr.E
    ft := inferInstance
    card := by rw [Fintype.card_sum, A.arr.card, B.arr.card]
    pos := Sum.elim A.arr.pos (fun y => (n : ℤ) + B.arr.pos y)
    span := by
      rintro (x | y)
      · have p := A.arr.span x
        simp only [Sum.elim_inl]
        omega
      · have p := B.arr.span y
        simp only [Sum.elim_inr]
        omega
    inj := by
      rintro (x | x) (y | y) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · exact congrArg Sum.inl (A.arr.inj e)
      · have p := A.arr.span x
        have q := B.arr.span y
        omega
      · have p := B.arr.span x
        have q := A.arr.span y
        omega
      · exact congrArg Sum.inr (B.arr.inj (by omega))
    src := Sum.elim A.arr.src B.arr.src
    dst := Sum.elim A.arr.dst B.arr.dst
    sg := Sum.elim A.arr.sg B.arr.sg
    sign := by
      rintro (x | y)
      · exact A.arr.sign x
      · exact B.arr.sign y
    fwd := combine A.arr.fwd B.arr.fwd
    rev := combine A.arr.rev B.arr.rev
    front := by
      rintro (x | x) (y | y) hn he
      · have r := A.arr.front x y (fun e => hn (congrArg Sum.inl e)) he
        exact ⟨r.first,r.second,r.common,r.neg,r.disp,congrArg Sum.inl r.inv⟩
      · exact False.elim (apart (A.right x).2 (B.right y).1 he)
      · exact False.elim (apart (A.right y).2 (B.right x).1 he.symm)
      · have r := B.arr.front x y (fun e => hn (congrArg Sum.inr e)) he
        refine ⟨r.first,r.second,r.common,r.neg,?_,congrArg Sum.inr r.inv⟩
        simp only [combine, Sum.elim_inr]
        linear_combination r.disp
    back := by
      rintro (x | x) (y | y) hn he
      · have r := A.arr.back x y (fun e => hn (congrArg Sum.inl e)) he
        exact ⟨r.first,r.second,r.common,r.neg,r.disp,congrArg Sum.inl r.inv⟩
      · exact False.elim (apart (A.left x).2 (B.left y).1 he)
      · exact False.elim (apart (A.left y).2 (B.left x).1 he.symm)
      · have r := B.arr.back x y (fun e => hn (congrArg Sum.inr e)) he
        refine ⟨r.first,r.second,r.common,r.neg,?_,congrArg Sum.inr r.inv⟩
        simp only [combine, Sum.elim_inr]
        linear_combination r.disp
  }
  left := by
    rintro (x | y)
    · exact ⟨(A.left x).1,lt_of_lt_of_le (A.left x).2 th⟩
    · exact ⟨le_trans lt (B.left y).1,(B.left y).2⟩
  right := by
    rintro (x | y)
    · exact ⟨(A.right x).1,lt_of_lt_of_le (A.right x).2 th⟩
    · exact ⟨le_trans lt (B.right y).1,(B.right y).2⟩
  split := by
    rintro (x | x) (y | y)
    · exact A.split x y
    · exact apart (A.left x).2 (B.right y).1
    · exact Ne.symm (apart (A.right y).2 (B.left x).1)
    · exact B.split x y

theorem eval_join (A : Block l t n) (B : Block t h m) (lt : l ≤ t) (th : t ≤ h)
    (f : Fin 15 → ℤ) : (A.join B lt th).eval f = A.eval f + B.eval f := by
  change (∑ x : A.arr.E ⊕ B.arr.E, (f (Sum.elim A.arr.src B.arr.src x) +
    f (Sum.elim A.arr.dst B.arr.dst x))) = A.eval f + B.eval f
  rw [Fintype.sum_sum_type]
  rfl

/-- One isolated edge assigned to labels 1 and 2. -/
def single : Block 1 3 1 where
  arr := {
    E := Unit
    ft := inferInstance
    card := by decide
    pos := fun _ => 0
    span := by decide
    inj := by intro a b _; exact Subsingleton.elim a b
    src := fun _ => 1
    dst := fun _ => 2
    sg := fun _ => 1
    sign := by unfold Sign; decide
    fwd := fun x _ => x
    rev := fun x _ => x
    front := fun x y ne _ => False.elim (ne (Subsingleton.elim x y))
    back := fun x y ne _ => False.elim (ne (Subsingleton.elim x y))
  }
  left := by decide
  right := by decide
  split := by decide

theorem eval_single (f : Fin 15 → ℤ) : single.eval f = f 1 + f 2 := by
  change (∑ _x : Unit, (f 1 + f 2)) = _
  simp

end Block

namespace Balanced
variable {w : ℕ}

private def label (k : ℕ) (h : k+2 ≤ 15) (b : Bool) : Fin 15 :=
  ⟨k + (if b then 1 else 0), by split <;> omega⟩

private theorem inj (k : ℕ) (h : k+2 ≤ 15) : Function.Injective (label k h) := by
  intro a b e
  have u := congrArg Fin.val e
  cases a <;> cases b <;> simp [label] at u ⊢

def block (B : Balanced w) (k : ℕ) (h : k+4 ≤ 15) : Block k (k+4) (2*w) where
  arr := {
    E := B.arr.E
    ft := B.arr.ft
    card := B.arr.card
    pos := B.arr.pos
    span := B.arr.span
    inj := B.arr.inj
    src := fun x => label k (by omega) (B.arr.src x)
    dst := fun x => label (k+2) h (B.arr.dst x)
    sg := B.arr.sg
    sign := B.arr.sign
    fwd := B.arr.fwd
    rev := B.arr.rev
    front := by
      intro x y ne e
      have r := B.arr.front x y ne (inj (k+2) h e)
      exact ⟨congrArg (label k (by omega)) r.first,congrArg (label k (by omega)) r.second,
        congrArg (label (k+2) h) r.common,r.neg,r.disp,r.inv⟩
    back := by
      intro x y ne e
      have r := B.arr.back x y ne (inj k (by omega) e)
      exact ⟨congrArg (label (k+2) h) r.first,congrArg (label (k+2) h) r.second,
        congrArg (label k (by omega)) r.common,r.neg,r.disp,r.inv⟩
  }
  left := by
    intro x
    simp only [label]
    split <;> omega
  right := by
    intro x
    simp only [label]
    split <;> omega
  split := by
    intro x y e
    have u := congrArg Fin.val e
    simp only [label] at u
    split at u <;> split at u <;> omega

def four (k : ℕ) (h : k+4 ≤ 15) (f : Fin 15 → ℤ) : ℤ :=
  f (label k (by omega) false) + f (label k (by omega) true) +
    f (label (k+2) h false) + f (label (k+2) h true)

theorem eval_block (B : Balanced w) (k : ℕ) (h : k+4 ≤ 15) (f : Fin 15 → ℤ) :
    (B.block k h).eval f = (w : ℤ) * four k h f :=
  B.weights (fun i => f (label k (by omega) i)) (fun i => f (label (k+2) h i))

end Balanced
end Book.WalshShift

/-!
# From a consecutive array to a cyclic signed array

The positive shifts are indexed by the edges of a block. Their
negatives carry the reversed edges, and 0 carries one negative loop.
All pairings on consecutive shifts descend to the odd cyclic group.
-/

namespace Book

theorem WalshShift.Kit.bipartite {G I X : Type} [AddCommGroup G] [Fintype G] [Fintype X]
    {i : G → I} {s : G → ℤ} {m : G → G → G} {v : I → X → ℤ}
    (h : WalshShift.Kit i s m v) {n : ℕ} (card : Fintype.card G * Fintype.card X + 4 = 4*n)
    (hn : 2 ≤ n) : Bip.IsRamsey n (4*n-3) := by
  classical
  exact Bip.regular h.valid h.diag h.rows h.nonpos hn (by rw [Fintype.card_prod,card])

theorem Bip.value_269 : Bip.IsRamsey 269 1073 :=
  WalshShift.Case269.checked.bipartite (n := 269) (by simp) (by decide)

end Book

namespace Book.WalshShift.Block
open Finset
variable {w : ℕ} (A : Block 1 15 w)

abbrev Arrow := Option (A.arr.E × Bool)

private def code : A.Arrow → ℤ
  | none => 0
  | some (x, true) => A.arr.pos x + 1
  | some (x, false) => -(A.arr.pos x + 1)

private def flip : A.Arrow → A.Arrow
  | none => none
  | some (x,b) => some (x,!b)

private def tag : A.Arrow → Fin 15
  | none => 0
  | some (x,true) => A.arr.src x
  | some (x,false) => A.arr.dst x

private def sg : A.Arrow → ℤ
  | none => -1
  | some (x,_) => A.arr.sg x

private def pair : A.Arrow → A.Arrow → A.Arrow
  | some (x,true), some (y,true) => some (A.arr.fwd x y,true)
  | some (x,false), some (y,false) => some (A.arr.rev x y,false)
  | x, _ => x

private theorem span (a : A.Arrow) : -(w : ℤ) ≤ A.code a ∧ A.code a ≤ w := by
  rcases a with _ | ⟨x,b⟩
  · simp [code]
  · have h := A.arr.span x
    cases b <;> simp only [code] <;> omega

private theorem code_inj : Function.Injective A.code := by
  rintro (_ | ⟨x,b⟩) (_ | ⟨y,c⟩) e
  · rfl
  · have h := A.arr.span y
    cases c <;> simp only [code] at e <;> omega
  · have h := A.arr.span x
    cases b <;> simp only [code] at e <;> omega
  · have h := A.arr.span x
    have g := A.arr.span y
    cases b <;> cases c <;> simp only [code] at e
    · rw [A.arr.inj (show A.arr.pos x = A.arr.pos y by omega)]
    · omega
    · omega
    · rw [A.arr.inj (show A.arr.pos x = A.arr.pos y by omega)]

private def residue (a : A.Arrow) : ZMod (2*w+1) := (A.code a : ZMod (2*w+1))

private theorem residue_inj : Function.Injective A.residue := by
  intro x y e
  have t : (↑(A.code x - A.code y) : ZMod (2*w+1)) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr e
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t
  have a := A.span x
  have b := A.span y
  exact A.code_inj (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)))

private noncomputable def perm : A.Arrow ≃ ZMod (2*w+1) :=
  Equiv.ofBijective A.residue ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨A.residue_inj,by
      rw [Fintype.card_option, Fintype.card_prod, A.arr.card, Fintype.card_bool, ZMod.card]
      omega⟩)

private theorem reverse (a : A.Arrow) : A.perm (A.flip a) = - A.perm a := by
  change A.residue (A.flip a) = - A.residue a
  rcases a with _ | ⟨x,b⟩
  · simp [residue, code, flip]
  · cases b <;> simp [residue, code, flip]

private theorem away (x : A.arr.E) (b : Bool) : A.tag (A.flip (some (x,b))) ≠ 0 := by
  cases b
  · intro h
    have p := (A.left x).1
    change A.arr.src x = 0 at h
    rw [h] at p
    exact (by decide : ¬ 1 ≤ (0 : Fin 15).val) p
  · intro h
    have p := (A.right x).1
    change A.arr.dst x = 0 at h
    rw [h] at p
    exact (by decide : ¬ 1 ≤ (0 : Fin 15).val) p

private theorem matched (x y : A.Arrow) (h : x ≠ y) (e : A.tag (A.flip x) = A.tag (A.flip y)) :
    Pairing A.tag (fun z => A.tag (A.flip z)) A.sg A.code A.pair x y := by
  rcases x with _ | ⟨x,b⟩
  · rcases y with _ | ⟨y,c⟩
    · exact False.elim (h rfl)
    · exact False.elim (A.away y c e.symm)
  rcases y with _ | ⟨y,c⟩
  · exact False.elim (A.away x b e)
  cases b <;> cases c
  · have m := A.arr.back x y (fun t => h (by rw [t])) e
    refine ⟨m.first,m.second,m.common,m.neg,?_,?_⟩
    · simp only [pair,code]
      linear_combination -m.disp
    · simp only [pair,m.inv]
  · exact False.elim (A.split x y e)
  · exact False.elim (A.split y x e.symm)
  · have m := A.arr.front x y (fun t => h (by rw [t])) e
    refine ⟨m.first,m.second,m.common,m.neg,?_,?_⟩
    · simp only [pair,code]
      linear_combination m.disp
    · simp only [pair,m.inv]

private theorem disp (x y : A.Arrow) (h : x ≠ y) (e : A.tag (A.flip x) = A.tag (A.flip y)) :
    A.perm (A.pair y x) = A.perm (A.pair x y) - A.perm x + A.perm y := by
  have q := (A.matched x y h e).disp
  change A.residue (A.pair y x) = A.residue (A.pair x y) - A.residue x + A.residue y
  unfold residue
  rw [← Int.cast_sub, ← Int.cast_add]
  exact congrArg (Int.cast (R := ZMod (2*w+1))) (by omega : A.code (A.pair y x) =
    A.code (A.pair x y) - A.code x + A.code y)

private noncomputable def ix (z : ZMod (2*w+1)) := A.tag (A.perm.symm z)
private noncomputable def val (z : ZMod (2*w+1)) := A.sg (A.perm.symm z)
private noncomputable def mate (z u : ZMod (2*w+1)) :=
  A.perm (A.pair (A.perm.symm z) (A.perm.symm u))

private theorem sum_ix (f : Fin 15 → ℤ) : (∑ z, f (A.ix z)) = f 0 + A.eval f := by
  rw [← Equiv.sum_comp A.perm (fun z => f (A.ix z))]
  simp only [ix, Equiv.symm_apply_apply, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool, tag, eval]

def product (x y : Fin 16) (i : Fin 15) : ℤ := Walsh.vectors16 i x * Walsh.vectors16 i y

/-- After translation, only one inequality on the endpoint weights remains. -/
private theorem checked (energy : ∀ x y, x ≠ y →
    product x y 0 + A.eval (product x y) ≤ 0) :
    Kit A.ix A.val A.mate Walsh.vectors16 := by
  constructor
  · intro z
    unfold val
    rcases A.perm.symm z with _ | ⟨x,b⟩
    · exact Or.inl rfl
    · exact A.arr.sign x
  · intro z
    obtain ⟨x,rfl⟩ := A.perm.surjective z
    rw [← A.reverse]
    simp only [val, Equiv.symm_apply_apply]
    rcases x with _ | ⟨x,b⟩ <;> rfl
  · have hz : (0 : ZMod (2*w+1)) = A.perm none := by
      change 0 = A.residue none
      simp [residue, code]
    rw [val, hz, Equiv.symm_apply_apply]
    rfl
  · exact Walsh.Case189.checked.signV
  · exact Walsh.Case189.checked.balanced
  · exact Walsh.Case189.checked.orthV
  · intro x y h
    change (∑ z, product x y (A.ix z)) ≤ 0
    rw [A.sum_ix]
    exact energy x y h
  · intro d e
    obtain ⟨x,rfl⟩ := A.perm.surjective d
    obtain ⟨y,rfl⟩ := A.perm.surjective e
    intro ne eq
    have h : x ≠ y := fun u => ne (by rw [u])
    simp only [ix, ← A.reverse, Equiv.symm_apply_apply] at eq
    have m := A.matched x y h eq
    simp only [ix, val, mate, Equiv.symm_apply_apply, ← A.disp x y h eq, ← A.reverse]
    exact ⟨m.first,m.second,m.common,m.neg,congrArg A.perm m.inv⟩

theorem together {n : ℕ} (energy : ∀ x y, x ≠ y →
    product x y 0 + A.eval (product x y) ≤ 0)
    (size : (2*w+1)*16 + 4 = 4*n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) ∧ (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) ∧
    Bip.IsRamsey n (4*n-3) := by
  have card : Fintype.card (ZMod (2*w+1)) * Fintype.card (Fin 16) + 4 = 4*n := by
    rw [ZMod.card, Fintype.card_fin, size]
  exact ⟨(A.checked energy).exact_value card hn he, ((A.checked energy).joint_lower card).2,
    (A.checked energy).bipartite card (by omega)⟩

end Book.WalshShift.Block

/-!
# Three degrees satisfying the strict triangle inequalities

Take three balanced arrays of degrees a,b,c. The Walsh rows receive
weights 1,1,1,a,a,a,a,b,b,b,b,c,c,c,c. Off the diagonal their
weighted products are either -1 or 3+4(a-b-c) and its permutations.
The strict triangle inequalities suffice. In particular the choices
(2^u,2^v,2^v) give a family with no prime or prime-power condition.
-/

namespace Book.WalshShift
open Block Balanced

variable {a b c : ℕ}

private def concatenate (A : Balanced a) (B : Balanced b) (C : Balanced c) :
    Block 1 15 (1+2*a+2*b+2*c) :=
  ((single.join (A.block 3 (by decide)) (by decide) (by decide)).join
    (B.block 7 (by decide)) (by decide) (by decide)).join
    (C.block 11 (by decide)) (by decide) (by decide)

private theorem values : ∀ x y : Fin 16, x ≠ y →
    let f := Block.product x y
    let s := f 0 + f 1 + f 2
    let u := four 3 (by decide) f
    let v := four 7 (by decide) f
    let w := four 11 (by decide) f
    (s = -1 ∧ u = 0 ∧ v = 0 ∧ w = 0) ∨
    (s = 3 ∧ u = 4 ∧ v = -4 ∧ w = -4) ∨
    (s = 3 ∧ u = -4 ∧ v = 4 ∧ w = -4) ∨
    (s = 3 ∧ u = -4 ∧ v = -4 ∧ w = 4) := by
  decide +kernel

private theorem energy (A : Balanced a) (B : Balanced b) (C : Balanced c)
    (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    ∀ x y, x ≠ y → Block.product x y 0 + (concatenate A B C).eval (Block.product x y) ≤ 0 := by
  intro x y ne
  rw [concatenate, eval_join, eval_join, eval_join, eval_single,
    eval_block, eval_block, eval_block]
  have r := values x y ne
  dsimp only at r
  rcases r with ⟨s,u,v,w⟩ | ⟨s,u,v,w⟩ | ⟨s,u,v,w⟩ | ⟨s,u,v,w⟩ <;>
    rw [u,v,w] <;> omega

/-- Three arbitrary balanced arrays can be used whenever their degrees
are the side lengths of a nondegenerate triangle. -/
theorem triangle (A : Balanced a) (B : Balanced b) (C : Balanced c)
    (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    let n := 13 + 16*(a+b+c)
    IsBookRamsey (n-2) n (4*n-3) ∧ (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) ∧
    Bip.IsRamsey n (4*n-3) := by
  dsimp only
  exact (concatenate A B C).together (energy A B C ha hb hc)
    (by omega) (by omega) (by omega)

end Book.WalshShift

namespace Book

/-- Two freely chosen exponents. Their values give the lengths of
binary paths in the three arrays. -/
theorem binary_paths (u v : ℕ) (hu : u ≤ v) :
    let n := 13 + 16*2^u + 32*2^v
    IsBookRamsey (n-2) n (4*n-3) ∧ (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) ∧
    Bip.IsRamsey n (4*n-3) := by
  have p : (0 : ℕ) < 2^u := by positivity
  have q : (2 : ℕ)^u ≤ 2^v := Nat.pow_le_pow_right (by decide) hu
  dsimp only
  rw [show 13 + 16*2^u + 32*2^v = 13 + 16*(2^u+2^v+2^v) by omega]
  exact WalshShift.triangle (WalshShift.Balanced.binary u) (WalshShift.Balanced.binary v)
    (WalshShift.Balanced.binary v) (by omega) (by omega) (by omega)

/-- The subfamily n = 77 + 256·64^k gives exact values for all
three Ramsey problems simultaneously. -/
theorem binary_paths_joint (k : ℕ) :
    let n := 77 + 256*64^k
    k < n ∧ n % 144 = 45 ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
    Bip.IsRamsey n (4*n-3) := by
  have large := Nat.lt_pow_self (n := k) (by decide : 1 < 64)
  have rem : (64:ℕ)^k % 9 = 1 := by
    rw [Nat.pow_mod, show 64 % 9 = 1 by decide, one_pow]
    rfl
  have result := binary_paths 2 (6*k+3) (by omega)
  dsimp only at result ⊢
  rw [pow_add, pow_mul, show (2:ℕ)^6 = 64 by decide,
    show 13+16*2^2+32*(64^k*2^3) = 77+256*64^k by omega] at result
  exact ⟨by omega, by omega, result.1,
    ⟨KTwo.mod_three_upper _ (by omega) (Or.inr (by omega)),result.2.1⟩,result.2.2⟩

theorem triple_333 :
    IsBookRamsey 331 333 1329 ∧ KTwo.IsRamsey 333 1329 ∧ Bip.IsRamsey 333 1329 :=
  (binary_paths_joint 0).2.2

/-- For each prescribed parity there are arbitrarily large parameters
where the three different Ramsey numbers agree. -/
theorem triple_parity (B r : ℕ) (hr : r < 2) :
    ∃ n, B < n ∧ n % 2 = r ∧ IsBookRamsey (n-2) n (4*n-3) ∧
      KTwo.IsRamsey n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) := by
  rcases Nat.lt_succ_iff.mp hr |>.eq_or_lt with e|e
  · have h := binary_paths_joint B
    dsimp only at h
    exact ⟨_,h.1,by omega,h.2.2⟩
  · obtain ⟨n,gt,⟨k,hk⟩,v⟩ := triple_unbounded B
    exact ⟨n,gt,by omega,v⟩

end Book

/-!
# Two nonbinary seeds for the signed path construction

Use a 2 by 2 array of Laurent polynomials with first row (X,Y) and
second row (-Y*,X*). Here star reverses the coefficients about the
middle of the full interval of length 2w. The two ternary sequences
have complementary aperiodic autocorrelations.

For w=5 use X=(1,-1,-1), Y=(1,0,1) shifted by three places.
For w=13 use X=(1,-1,1,0,-1,-1,1,0,-1,-1,-1) and
Y=(1,0,0,0,-1,0,0,0,1,0,1) shifted by three places.

In each case the supports of the four entries are disjoint and cover
the full interval. The certificates below give source, target, sign
and both pairing functions explicitly. Each pairing entry uses five
bits and is indexed by the ordered pair of shifts in row-major order.
-/

namespace Book.WalshShift.Balanced

private def partner {n : ℕ} [NeZero n] (a : ℕ) (x y : Fin n) : Fin n :=
  ⟨(a >>> (5*(n*x.val+y.val))) % 32 % n, Nat.mod_lt _ (NeZero.pos _)⟩

private def fiveF : ℕ := 0x20c0380c0000e04808030000220002012000000000090110918440000400000001c0001d06004a00000000000000050002500003014000080000c0200c20
private def fiveR : ℕ := 0x20a701400000e048c05000001a003024000008110002000000000000123424013000000000000003800741400000003002600000200c0008000008011020

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
def five : Balanced 5 where
  arr := {
    E := Fin 10
    ft := inferInstance
    card := by decide
    pos := fun x => x.val
    span := by decide
    inj := by
      intro x y h
      exact Fin.ext (Int.ofNat_inj.mp h)
    src := fun x => (0x3d0 : ℕ).testBit x.val
    dst := fun x => (0x3a8 : ℕ).testBit x.val
    sg := fun x => if (0x1d6 : ℕ).testBit x.val then -1 else 1
    sign := by unfold Sign; decide +kernel
    fwd := partner fiveF
    rev := partner fiveR
    front := by
      intro x y ne e
      constructor <;> revert e ne y x <;> decide +kernel
    back := by
      intro x y ne e
      constructor <;> revert e ne y x <;> decide +kernel
  }
  flip := Fin.rev
  left := by decide +kernel
  right := by decide +kernel
  undo := by decide +kernel

private def thirteenF : ℕ := 0x56e0c56e0c62c098240002c0002c000280882f9a02f9c8180b0000a0000b0000ac000ce2c0ce2c0a81e000260002c0000000000005c0005c1903b1104a5905f19a52e0066209e640982e0001c00024000215a830080272c01808000090000c00008be407bc00752a0882a000320002e00000004c00000000501503dd10329905ad5842607c180062a07026000240002c0001f18828e882e0a018070000a000070000641c064e209cc006018000240002e00000003c0004000000130460c0324c05a153856059560525400010000140001400000003c0003c000440003e0f03a8e03b122246069da06a500300000012000140000000080001c000340d000c6020cd02d2d0000b000050000b0340500808594084280000c0001c000180b010200352a0192920c60015a042d40200a000000000c000000008000000001008010ab0014a01d480000100007000090340139809004042240001c0002c000080601c0602000008a50044001ce0405600004000040000000000000c00018000280400c2000c20001240000300005000030340000805008080140000c0000c0001c0600c210088100880
private def thirteenR : ℕ := 0x56f1c56f3c61ad034000000000000002808d2f9a52f9cac0d000000000000000ac013ce273ce17502c000000000000001d290252525095280a000000000000000a52f10662f5e5ab05c00000000000000215ac30086267c600d0000000000000008bde77bc176d2f70640000000000000018e71596b02d63200a000000000000000842633c175062b9034000000000000001f188e838d2e0a2c0d0000000000000001c0633ce639cc0b0540000000000000004160892912c95000800000000000000000000000000000000267846a7a2f39c6401001c591109918000000000000000000000000000000008800f80ea73d6edc5c00000000000000080700c6b18d2b5936000000000000000601c5008a8b16c8428000000000000001800102023932b19290000000000000007823318c031b68b5b400000000000000000108ac1014a92948000000000000000600219182900524224000000000000000407300e52000408a5000000000000000781ef8460f39c073ac000000000000001c0238203182030124000000000000000601c0008a5008a801400000000000000180630213088140880

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
def thirteen : Balanced 13 where
  arr := {
    E := Fin 26
    ft := inferInstance
    card := by decide
    pos := fun x => x.val
    span := by decide
    inj := by
      intro x y h
      exact Fin.ext (Int.ofNat_inj.mp h)
    src := fun x => (0x3ffd000 : ℕ).testBit x.val
    dst := fun x => (0x3bba888 : ℕ).testBit x.val
    sg := fun x => if (0x173d7b2 : ℕ).testBit x.val then -1 else 1
    sign := by unfold Sign; decide +kernel
    fwd := partner thirteenF
    rev := partner thirteenR
    front := by
      intro x y ne e
      constructor <;> revert e ne y x <;> decide +kernel
    back := by
      intro x y ne e
      constructor <;> revert e ne y x <;> decide +kernel
  }
  flip := Fin.rev
  left := by decide +kernel
  right := by decide +kernel
  undo := by decide +kernel

/-- Each copy of a seed of degree b multiplies the current degree by 2b. -/
noncomputable def extend {a b : ℕ} (A : Balanced a) (B : Balanced b) :
    (k : ℕ) → Balanced (a*(2*b)^k)
  | 0 => by simpa only [pow_zero,Nat.mul_one] using A
  | k+1 => by
    rw [show a*(2*b)^(k+1) = a*(2*b)^k*b*2 by rw [pow_succ]; ring]
    exact (extend A B k).multiply B

/-- The binary Golay lengths 2^u 10^v 26^w occur as degrees. -/
noncomputable def golay (u v w : ℕ) : Balanced (2^u*10^v*26^w) :=
  (((binary u).extend five v).extend thirteen w)

end Book.WalshShift.Balanced

/-!
# A conference graph and a sign matrix with row products one

Take D symmetric with D²=qI−J and X a sign matrix with both Gram
matrices equal to (q−1)I+J. Their row and column index sets can be
identified arbitrarily. Use P = diag(D,D) and N = [[I,X],[Xᵀ,−I]].
Then P² and N² are respectively qI−diag(J,J) and qI+diag(J,J).
For L(P,N) this gives a symmetric balanced example on 4q vertices.

The example at q=41 uses a symmetric incidence matrix of a 2-(41,16,6)
design. Its cyclic blocks were found by searching orbit matrices for an
automorphism of order five. The final sign data are checked directly.
-/

namespace Book
namespace KPolarity
open Amicable Finset KCross

variable {V : Type} [Fintype V] {D X : V → V → ℤ}

/-- Both off-diagonal Gram products are 1. Symmetry is optional. -/
structure Mate (X : V → V → ℤ) : Prop where
  signs : ∀ i j, Sign (X i j)
  rows : ∀ i j, i ≠ j → dot X i j = 1
  cols : ∀ i j, i ≠ j → dot (Bip.tr X) i j = 1

theorem Mate.reindex {W : Type} [Fintype W] (h : Mate X) (e : W ≃ V) :
    Mate (fun i j => X (e i) (e j)) := by
  refine ⟨fun _ _ => h.signs _ _,?_,?_⟩
  · intro i j n
    exact (e.sum_comp (fun k => X (e i) k * X (e j) k)).trans
      (h.rows _ _ (e.injective.ne n))
  · intro i j n
    exact (e.sum_comp (fun k => X k (e i) * X k (e j))).trans
      (h.cols _ _ (e.injective.ne n))

section Array

variable [DecidableEq V]

def diag (D : V → V → ℤ) := blocks D 0 0 D
def sideX (X : V → V → ℤ) := blocks unit X (Bip.tr X) (-unit)
def array (D X : V → V → ℤ) := combine (diag D) (sideX X)

private theorem signed (d : Conference D) (h : Mate X) : Barrier.Signed (array D X) := by
  have left (u v : V × Bool) : diag D u v = diag D v u := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b <;> simp [diag,blocks,d.valid.1 i j]
  have right (u v : V × Bool) : sideX X u v = sideX X v u := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b <;> simp [sideX,blocks,Bip.tr,unit,eq_comm]
  have disjoint (u v : V × Bool) : Separate (diag D u v) (sideX X u v) := by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b
    · by_cases e : i=j
      · subst j
        exact Or.inr ⟨d.diag i,Or.inr (ite_eq_left rfl)⟩
      · exact Or.inl ⟨d.valid.2 i j e,ite_eq_right e⟩
    · exact Or.inr ⟨rfl,h.signs i j⟩
    · exact Or.inr ⟨rfl,h.signs j i⟩
    · by_cases e : i=j
      · subst j
        exact Or.inr ⟨d.diag i,neg_sign (Or.inr (ite_eq_left rfl))⟩
      · exact Or.inl ⟨d.valid.2 i j e,by simp [sideX,blocks,unit,e]⟩
  constructor
  · intro u v
    simp only [array,combine,left u.1 v.1,right u.1 v.1,eq_comm (a := u.2) (b := v.2)]
  · intro u v
    rcases disjoint u.1 v.1 with ⟨hs,hz⟩|⟨hz,hs⟩
    · simpa [array,combine,hz] using hs
    · simp only [array,combine,hz,zero_add]
      split
      · exact hs
      · exact neg_sign hs

omit [DecidableEq V] in
private theorem diag_rows (d : Conference D) (u : V × Bool) : row (diag D) u = 0 := by
  have z (x : V) : row (0 : V → V → ℤ) x = 0 := by simp [row]
  rcases u with ⟨x,a⟩
  cases a <;> simp [diag,blocks_row,d.balanced,z]

private theorem core_gram (d : Conference D) (x y : V) :
    gram D D x y = if x = y then (Fintype.card V : ℤ) - 1 else -1 := by
  by_cases e : x=y
  · subst y
    have term (j : V) : D x j * D x j = 1 - if x=j then 1 else 0 := by
      by_cases a : x=j
      · simp [a,d.diag]
      · simp [a,square_sign (d.valid.2 _ _ a)]
    simp [gram,term,sum_sub_distrib]
  · rw [ite_eq_right e]
    exact d.corr _ _ e

private theorem x_gram (f : ∀ i j, Sign (X i j))
    (h : ∀ i j, i ≠ j → dot X i j = 1) (x y : V) :
    gram X X x y = if x = y then (Fintype.card V : ℤ) else 1 := by
  by_cases e : x=y
  · subst y
    simp [gram,square_sign (f _ _)]
  · rw [ite_eq_right e]
    exact h _ _ e

private theorem unit_left (A : V → V → ℤ) (x y : V) :
    gram unit A x y = A y x := by simp [gram,unit,ite_mul]

private theorem unit_right (A : V → V → ℤ) (x y : V) :
    gram A unit x y = A x y := by simp [gram,unit,mul_ite]

theorem diag_gram (d : Conference D) (x y : V) (a b : Bool) :
    gram (diag D) (diag D) (x,a) (y,b) =
      if a=b then (if x=y then (Fintype.card V : ℤ)-1 else -1) else 0 := by
  cases a <;> cases b <;> simp [diag,blocks_gram,gram_zero_left,gram_zero_right,core_gram d]

theorem side_gram (h : Mate X) (x y : V) (a b : Bool) :
    gram (sideX X) (sideX X) (x,a) (y,b) =
      if a=b then (if x=y then (Fintype.card V : ℤ)+1 else 1) else 0 := by
  have f : ∀ i j, Sign (Bip.tr X i j) := fun i j => h.signs j i
  cases a <;> cases b <;> by_cases e : x=y <;>
    simp [sideX,blocks_gram,gram_neg_left,gram_neg_right,
      unit_left,unit_right,x_gram h.signs h.rows,x_gram f h.cols,unit,e,Ne.symm,add_comm] <;>
    simp [Bip.tr]

theorem balanced (d : Conference D) (h : Mate X) : KFour.Balanced (array D X) := by
  refine ⟨signed d h,?_,?_⟩
  · intro u
    rw [array,combine_row,diag_rows d,mul_zero]
  · rintro ⟨⟨x,a⟩,s⟩ ⟨⟨y,b⟩,t⟩ ne
    change gram (array D X) (array D X) ((x,a),s) ((y,b),t) ≤ 0
    rw [array,combine_gram,diag_gram d,side_gram h]
    by_cases p : a=b
    · subst b
      by_cases q : x=y
      · subst y
        have e : s ≠ t := fun h => ne (by rw [h])
        simp only [↓reduceIte,ite_eq_right e]
        omega
      · simp only [↓reduceIte,ite_eq_right q]
        split <;> decide
    · simp [p]

end Array
end KPolarity

namespace KLift

theorem of_conference_mate {I J : Type} [Fintype I] [Fintype J] {D : I → I → ℤ}
    {X : J → J → ℤ} (s : Conference D) (h : KPolarity.Mate X)
    {q : ℕ} (si : Fintype.card I = q) (sj : Fintype.card J = q) : Witness q := by
  classical
  obtain ⟨e⟩ := Fintype.card_eq.mp (si.trans sj.symm)
  refine ⟨(I × Bool) × Bool,inferInstance,_,?_,KPolarity.balanced s (h.reindex e)⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,si]
  omega

theorem paley_mate {J : Type} [Fintype J] {X : J → J → ℤ} (h : KPolarity.Mate X)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1)
    (sj : Fintype.card J = p^e) : Witness (p^e) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  exact of_conference_mate
    (paley_conference (F := GaloisField p e) (by rw [card]; exact hq)) h card sj

end KLift

namespace KPolarity
open Wide

/-- Entry zero is the point fixed by the order-five automorphism.
The first three orbits are incident with this point. Within the 8-by-8
array of circulants, each five-bit word encodes a first row. -/
def seed : Array ℕ := #[
  1,3,5,15,1,3,5,1,
  17,0,25,16,20,6,5,26,
  9,7,0,4,28,20,24,9,
  29,2,8,19,5,8,18,3,
  1,10,14,9,30,16,6,16,
  17,24,10,4,2,13,29,1,
  9,9,6,18,24,15,0,6,
  1,22,5,17,2,1,24,30]

private def spread (a : ℕ) :=
  a % 2 + ((a / 2 % 2) <<< 8) + ((a / 4 % 2) <<< 16) +
    ((a / 8 % 2) <<< 24) + ((a / 16 % 2) <<< 32)

def words (i : Fin 41) : ℕ :=
  if i.val = 0 then ((1 <<< 128) - 1) / 255 else
  let k := (i.val-1) / 5
  let t := (i.val-1) % 5
  let block := fun j =>
    let m := (seed[8*k+j]?).getD 0
    spread (((m + 32*m) >>> (5-t)) % 32)
  (if k < 3 then 1 else 0) +
    (block 0 <<< 8) + (block 1 <<< 48) + (block 2 <<< 88) + (block 3 <<< 128) +
    (block 4 <<< 168) + (block 5 <<< 208) + (block 6 <<< 248) + (block 7 <<< 288)

def mat (i j : Fin 41) := bitSign (words i) j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem checked : Mate mat := by
  have size : ∀ i, words i >>> (8*41) = 0 := by decide +kernel
  have bin : ∀ i j : Fin 41, digit (words i) j.val ≤ 1 := by decide +kernel
  have symm : ∀ i j : Fin 41, digit (words i) j.val = digit (words j) i.val :=
    by decide +kernel
  have dist : ∀ i j : Fin 41, i ≠ j → (words i ^^^ words j) % 255 = 20 :=
    by decide +kernel
  have e : Bip.tr mat = mat := by
    funext i j
    simp only [Bip.tr,mat,bitSign,symm j i]
  have rows (i j : Fin 41) (n : i ≠ j) : dot mat i j = 1 := by
    have eq := bitSign_gram (by decide : 41 < 255) (size i) (size j) (bin i) (bin j)
    rw [dist i j n] at eq
    exact eq
  refine ⟨?_,rows,by rw [e]; exact rows⟩
  intro i j
  have := bin i j
  unfold mat bitSign Sign
  omega

end KPolarity

theorem KLift.fortyone : KLift.Witness 41 :=
  KLift.paley_mate KPolarity.checked 41 1
    (by decide) (by decide) (by decide) (Fintype.card_fin _)

theorem KTwo.value_42 : KTwo.IsRamsey 42 165 :=
  KLift.fortyone.nonsquare (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

end Book

/-!
# Reflecting a balanced periodic pair

A bounded pair in Book.Bip.Pair gives a bipartite colouring. If the
first sequence changes sign under a reflection x ↦ s − x, permute the
columns by swapping the two layers and reflecting the indices. The new
matrix is symmetric, so it also works on a complete host. The second
sequence has no symmetry requirement.
-/

namespace Book
namespace KReflect
open Finset Double

variable {G : Type} [AddCommGroup G] [Fintype G] {A B : G → ℤ} {s : G}

def swap (s : G) : Bool × G ≃ Bool × G where
  toFun := fun ⟨b,x⟩ => if b then (false,s-x) else (true,-x)
  invFun := fun ⟨b,x⟩ => if b then (false,-x) else (true,s-x)
  left_inv := by rintro ⟨(_|_),x⟩ <;> simp
  right_inv := by rintro ⟨(_|_),x⟩ <;> simp

def array (s : G) (A B : G → ℤ) (i j : Bool × G) := K A B i (swap s j)

omit [Fintype G] in
theorem symmetric (refl : ∀ x, A (s-x) = -A x) (i j : Bool × G) :
    array s A B i j = array s A B j i := by
  rcases i with ⟨(_|_),x⟩ <;> rcases j with ⟨(_|_),y⟩
  · change B (-y-x) = B (-x-y)
    rw [show -y-x = -x-y by abel]
  · change A (s-y-x) = -A (y - -x)
    rw [show s-y-x = s-(y - -x) by abel,refl]
  · change -A (x - -y) = A (s-x-y)
    rw [show s-x-y = s-(x - -y) by abel,refl]
  · change B (x-(s-y)) = B (y-(s-x))
    rw [show x-(s-y) = y-(s-x) by abel]

theorem balanced (sa : ∀ x, Sign (A x)) (sb : ∀ x, Sign (B x))
    (ha : ∑ x, A x = 0) (hb : ∑ x, B x = 0)
    (bound : ∀ d, d ≠ 0 → Double.corr A B d ≤ 0)
    (refl : ∀ x, A (s-x) = -A x) : KFour.Balanced (array s A B) := by
  have g := Bip.Pair.good ha hb bound
  have f : ∀ i j, Sign (K A B i j) := by
    rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
    · exact sa _
    · exact sb _
    · exact sb _
    · exact Amicable.neg_sign (sa _)
  refine ⟨⟨symmetric refl,fun i j => f i (swap s j)⟩,?_,?_⟩
  · intro i
    exact ((swap s).sum_comp (K A B i)).trans (g.rows i)
  · intro i j n
    exact le_of_eq_of_le ((swap s).sum_comp (fun k => K A B i k * K A B j k)) (g.off i j n)

abbrev Check (idx : G → ℕ) (s : G) (a b : ℕ) : Prop :=
  Bip.Pair.Check idx a b ∧
    ∀ x, EvenPair.word a (idx (s-x)) = -EvenPair.word a (idx x)

theorem of_index (q : ℕ) (idx : G → ℕ) (s : G) (a b : ℕ)
    (h : Check idx s a b) (size : Fintype.card G = 2*q) : KLift.Witness q := by
  rcases h with ⟨⟨ha,hb,bound⟩,refl⟩
  have signs (w : ℕ) (z : G) : Sign (EvenPair.word w (idx z)) := by
    unfold Sign EvenPair.word
    split <;> simp
  refine ⟨Bool × G,inferInstance,_,?_,balanced (signs a) (signs b) ha hb bound refl⟩
  rw [Fintype.card_prod,Fintype.card_bool,size]
  omega

theorem of_words (q : ℕ) [NeZero (2*q)] (s : Fin (2*q)) (a b : ℕ)
    (h : Check (@Fin.val (2*q)) s a b) : KLift.Witness q :=
  of_index q _ s a b h (Fintype.card_fin _)

end KReflect

/- The two words are the same ones as for the bipartite order 78,
in the order putting the sign-reversing reflection first. -/
set_option maxRecDepth 26000 in
set_option maxHeartbeats 16000000 in
theorem KLift.seventyseven : KLift.Witness 77 :=
  KReflect.of_words 77 77
    0x30e6beb17b21728298f2788a027526d46febb86
    0x104f3c1351b978623172da888a5f06fdef493ae
    (by decide +kernel)

theorem KTwo.value_78 : KTwo.IsRamsey 78 309 :=
  KLift.seventyseven.nonsquare (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

end Book

/-!
# A reflected pair for the ordinary Ramsey number of K₂,₅₄

In the first word the bits at opposite ends sum to one. The words
were obtained by minimizing a Fourier penalty on that sequence and
using a tabu search for the second sequence. Only the kernel check
of the finite conditions enters the proof.
-/

namespace Book

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem KLift.fiftythree : KLift.Witness 53 :=
  KReflect.of_words 53 105
    0x23d6cfcdc26a9aa6f1303250ef
    0x252e7fe3174eac2134a7e8e0269
    (by decide +kernel)

theorem KTwo.value_54 : KTwo.IsRamsey 54 213 :=
  KLift.fiftythree.nonsquare (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

end Book

/-!
# Reflecting selected coordinates

Let r be an additive involution of the indexing group. If A is
invariant under −r and B under r, then permuting the columns by r
makes the two-layer array symmetric. Only the two autocorrelations
are needed for the row-product inequality. The balanced case is for
ordinary K₂,ₙ. With row sums two and A(r x − x)=1, it gives the
book colouring with a gap of two pages.
-/

namespace Book
namespace KTwist
open Finset Double

variable {G : Type} [AddCommGroup G] [Fintype G] {A B : G → ℤ}

structure Involution (G : Type) [AddCommGroup G] where
  r : G → G
  sub : ∀ x y, r (x-y) = r x - r y
  inv : Function.Involutive r

variable (t : Involution G)

def cols : Bool × G ≃ Bool × G where
  toFun x := (x.1,t.r x.2)
  invFun x := (x.1,t.r x.2)
  left_inv := fun ⟨_,x⟩ => Prod.ext rfl (t.inv x)
  right_inv := fun ⟨_,x⟩ => Prod.ext rfl (t.inv x)

def mat (A B : G → ℤ) (x y : Bool × G) := K A B x (cols t y)

omit [Fintype G] in
theorem signed (sa : ∀ x, Sign (A x)) (sb : ∀ x, Sign (B x))
    (ra : ∀ x, A (-t.r x) = A x) (rb : ∀ x, B (t.r x) = B x) :
    Barrier.Signed (mat t A B) := by
  constructor
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
    · change A (t.r y-x) = A (t.r x-y)
      rw [← ra (t.r y-x),t.sub,t.inv y,neg_sub]
    · change B (t.r y-x) = B (y-t.r x)
      rw [← rb (t.r y-x),t.sub,t.inv y]
    · change B (x-t.r y) = B (t.r x-y)
      rw [← rb (x-t.r y),t.sub,t.inv y]
    · change -A (x-t.r y) = -A (y-t.r x)
      rw [← ra (x-t.r y),t.sub,t.inv y,neg_sub]
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩
    · exact sa _
    · exact sb _
    · exact sb _
    · exact Amicable.neg_sign (sa _)

theorem nonpos (bound : ∀ d, d ≠ 0 → Double.corr A B d ≤ 0)
    (x y : Bool × G) (n : x ≠ y) : dot (mat t A B) x y ≤ 0 :=
  le_of_eq_of_le ((cols t).sum_comp (fun z => K A B x z * K A B y z)) (dot_le_of bound x y n)

theorem balanced (sa : ∀ x, Sign (A x)) (sb : ∀ x, Sign (B x))
    (ra : ∀ x, A (-t.r x) = A x) (rb : ∀ x, B (t.r x) = B x)
    (ha : ∑ x, A x = 0) (hb : ∑ x, B x = 0)
    (bound : ∀ d, d ≠ 0 → Double.corr A B d ≤ 0) : KFour.Balanced (mat t A B) := by
  refine ⟨signed t sa sb ra rb,?_,nonpos t bound⟩
  intro i
  exact ((cols t).sum_comp (K A B i)).trans ((Bip.Pair.good ha hb bound).rows i)

private theorem gap_row (ha : ∑ x, A x = 2) (hb : ∑ x, B x = 2)
    (hd : ∀ x, A (t.r x-x) = 1) (i : Bool × G) :
    row (mat t A B) i = 2 + 2 * mat t A B i i := by
  apply Eq.trans ((cols t).sum_comp (K A B i))
  rcases i with ⟨a,x⟩
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases a
  · change (∑ z, B (z-x)) + (∑ z, A (z-x)) = 2 + 2 * A (t.r x-x)
    rw [show (∑ z, A (z-x)) = 2 from ((Equiv.subRight x).sum_comp A).trans ha,
      show (∑ z, B (z-x)) = 2 from ((Equiv.subRight x).sum_comp B).trans hb,hd]
    decide
  · change (∑ z, -A (x-z)) + (∑ z, B (x-z)) = 2 + 2 * -A (x-t.r x)
    have e := hd (t.r x)
    rw [t.inv x] at e
    rw [sum_neg_distrib,show (∑ z, A (x-z)) = 2 from ((Equiv.subLeft x).sum_comp A).trans ha,
      show (∑ z, B (x-z)) = 2 from ((Equiv.subLeft x).sum_comp B).trans hb,e]
    decide

theorem gap_exact (sa : ∀ x, Sign (A x)) (sb : ∀ x, Sign (B x))
    (ra : ∀ x, A (-t.r x) = A x) (rb : ∀ x, B (t.r x) = B x)
    (ha : ∑ x, A x = 2) (hb : ∑ x, B x = 2) (hd : ∀ x, A (t.r x-x) = 1)
    (bound : ∀ d, d ≠ 0 → Double.corr A B d ≤ 0)
    {n : ℕ} (hn : Fintype.card G + 2 = 2*n) (h3 : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have h := signed t sa sb ra rb
  have v : Valid (mat t A B) := ⟨h.symm,fun i j _ => h.sign i j⟩
  have card : Fintype.card (Bool × G) + 4 = 4*n := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  refine ⟨gap_two_upper n h3 he,fun m hm => ?_⟩
  apply witness v _ _ (by omega)
  all_goals
    intro i j n e
    have count := four_pages v n e
    have le := nonpos t bound i j n
    rw [gap_row t ha hb hd,gap_row t ha hb hd] at count
    omega

/-- The first two factors carry the two reflections. -/
def reflect {H K T : Type} [AddCommGroup H] [AddCommGroup K] [AddCommGroup T] :
    Involution (H × K × T) where
  r := fun ⟨x,y,z⟩ => (x,-y,z)
  sub := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change -(y-v) = -y - -v
    abel
  inv := by rintro ⟨x,y,z⟩; simp

abbrev Check (idx : G → ℕ) (a b : ℕ) (v : ℤ) : Prop :=
  let A := fun x => EvenPair.word a (idx x)
  let B := fun x => EvenPair.word b (idx x)
  (∀ x, A (-t.r x) = A x) ∧ (∀ x, B (t.r x) = B x) ∧
    (∑ x, A x) = v ∧ (∑ x, B x) = v ∧
    (∀ d, d ≠ 0 → Double.corr A B d ≤ 0)

omit [Fintype G] [AddCommGroup G] in
private theorem signs (idx : G → ℕ) (w : ℕ) (x : G) :
    Sign (EvenPair.word w (idx x)) := by
  unfold Sign EvenPair.word
  split <;> simp

theorem of_index (q : ℕ) (idx : G → ℕ) (a b : ℕ) (h : Check t idx a b 0)
    (size : Fintype.card G = 2*q) : KLift.Witness q := by
  rcases h with ⟨ra,rb,ha,hb,bound⟩
  refine ⟨Bool × G,inferInstance,_,?_,
    balanced t (signs idx a) (signs idx b) ra rb ha hb bound⟩
  rw [Fintype.card_prod,Fintype.card_bool,size]
  omega

theorem gap_index (n : ℕ) (idx : G → ℕ) (a b : ℕ) (h : Check t idx a b 2)
    (diag : ∀ x, EvenPair.word a (idx (t.r x-x)) = 1)
    (size : Fintype.card G + 2 = 2*n) (h3 : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  rcases h with ⟨ra,rb,ha,hb,bound⟩
  exact gap_exact t (signs idx a) (signs idx b) ra rb ha hb diag bound size h3 he

theorem of_product (q p r : ℕ) [NeZero p] [NeZero r] (a b : ℕ)
    (h : Check reflect (@EvenPair.index3 p r 2) a b 0) (size : p*r=q) :
    KLift.Witness q :=
  of_index _ _ _ _ _ h (by simp [Fintype.card_prod,← size]; ring)

theorem gap_product (n p r : ℕ) [NeZero p] [NeZero r] (a b : ℕ)
    (h : Check reflect (@EvenPair.index3 p r 2) a b 2)
    (diag : ∀ x, EvenPair.word a (@EvenPair.index3 p r 2 (reflect.r x-x)) = 1)
    (size : p*r+1=n) (h3 : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) :=
  gap_index _ _ _ _ _ h diag (by simp [Fintype.card_prod,← size]; ring) h3 he

end KTwist
end Book

/-!
# Two applications of partial reflection to 66

The index order is x + p·(y + r·t) on Fin p × Fin r × Fin 2.
The two examples use different factors for the reflected coordinate.
Both words in each pair are checked, including all nonzero shifts.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_64_66 : IsBookRamsey 64 66 261 :=
  KTwist.gap_product 66 13 5
    0x13cb61b4f2a792c369e44f22792c3561a
    0x13c961ab0d27928e967f105882ecfeb8a
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

theorem KLift.sixtyfive : KLift.Witness 65 :=
  KTwist.of_product 65 5 13
    0x3ecfc98c087f20c98c0b2610fbcc9fa6d
    0x28aa514a52a94550ef8bdf18c62f7c5e6
    (by decide +kernel) (by decide)

theorem KTwo.lower_66 : ∀ m, m < 261 → ¬ KTwo.Forces m 66 :=
  KLift.sixtyfive.lower

end Book

/-!
# An interleaving construction from a Legendre pair

Write f* for f(-x). For two sequences U,V with sums one, normalize
U(0)=1 by translation. If V is skew off zero, the interleaved sequences

  A = (U, -V*),   B = (V, U* - 2δ₀)

are balanced. Their joint autocorrelation at (1,d) is -2(V(d)+V(-d)).
At (0,d) for d nonzero it is -4 - 2(U(d)+U(-d)). No symmetry of U is
needed. This applies in particular to the Szekeres pair on the nonzero
squares of a finite field of order 2n-1 congruent to three modulo four.
-/
namespace Book.Bip.Interleave
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

private def shift (f g : G → ℤ) (d : G) : ℤ := ∑ z, f z * g (z+d)

omit [Fintype G] [DecidableEq G] in
private def rev (f : G → ℤ) (z : G) := f (-z)

private def flip (f : G → ℤ) (z : G) := f z - if z = 0 then 2 else 0

omit [DecidableEq G] in
private theorem reverse (f g : G → ℤ) (d : G) :
    shift (rev f) (rev g) d = shift g f d := by
  unfold shift
  rw [← Equiv.sum_comp (Equiv.subLeft (-d)) (fun z => g z * f (z+d))]
  apply sum_congr rfl
  intro z _
  change f (-z) * g (-(z+d)) = g (-d-z) * f (-d-z+d)
  rw [show -d-z = -(z+d) by abel, show -(z+d)+d = -z by abel, mul_comm]

omit [DecidableEq G] in
private theorem negL (f g : G → ℤ) (d : G) :
    shift (-f) g d = -shift f g d := by simp [shift,neg_mul]

omit [DecidableEq G] in
private theorem negR (f g : G → ℤ) (d : G) :
    shift f (-g) d = -shift f g d := by simp [shift,mul_neg]

private theorem flipL (f g : G → ℤ) (d : G) :
    shift (flip f) g d = shift f g d - 2 * g d := by
  simp [shift,flip,sub_mul,ite_mul,sum_sub_distrib]

private theorem flipR (f g : G → ℤ) (d : G) :
    shift f (flip g) d = shift f g d - 2 * f (-d) := by
  simp [shift,flip,mul_sub,mul_ite,sum_sub_distrib,add_eq_zero_iff_eq_neg,mul_comm]

private theorem both (f : G → ℤ) (d : G) (hn : d ≠ 0) :
    shift (flip (rev f)) (flip (rev f)) d =
        shift f f d - 2 * (f d + f (-d)) := by
  rw [flipL,flipR,reverse]
  simp [flip,rev,hn]
  ring

omit [DecidableEq G] in
private theorem identity (f g : G → ℤ) (d : G) :
    shift f g d = shift (rev g) (rev f) d := (reverse _ _ _).symm

private def join (f g : G → ℤ) (z : Fin 2 × G) := if z.1 = 0 then f z.2 else g z.2

omit [DecidableEq G] [AddCommGroup G] in
private theorem join_total (f g : G → ℤ) : (∑ z, join f g z) = (∑ z, f z) + ∑ z, g z := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two,join]

omit [DecidableEq G] in
private theorem same (f g : G → ℤ) (d : G) :
    shift (join f g) (join f g) (0,d) = shift f f d + shift g g d := by
  simp [shift,Fintype.sum_prod_type,Fin.sum_univ_two,join]

omit [DecidableEq G] in
private theorem other (f g : G → ℤ) (d : G) :
    shift (join f g) (join f g) (1,d) = shift f g d + shift g f d := by
  simp [shift,Fintype.sum_prod_type,Fin.sum_univ_two,join, show (1:Fin 2)+1=0 by decide]

omit [DecidableEq G] in
private theorem expand (f g : G → ℤ) (d : G) :
    Double.corr f g d = shift f f d + shift g g d := by
  simp [Double.corr,shift,sum_add_distrib]

private theorem cross (f g : G → ℤ) (d : G) :
    Double.corr (join f (-rev g)) (join g (flip (rev f))) (1,d) =
      -2 * (g d + g (-d)) := by
  rw [expand, other, other, negL, negR, flipL, flipR,
    identity f (rev g), identity (rev g) f]
  have e : rev (rev g) = g := by funext x; simp [rev]
  rw [e]
  ring

omit [DecidableEq G] in
private theorem sum_rev (f : G → ℤ) : (∑ z, rev f z) = ∑ z, f z :=
  Equiv.sum_comp (Equiv.neg G) f

theorem normalized {U V : G → ℤ} (s : ∀ z, Sign (U z)) (t : ∀ z, Sign (V z))
    (su : ∑ z, U z = 1) (sv : ∑ z, V z = 1) (e : U 0 = 1)
    (odd : ∀ d, 0 ≤ V d + V (-d)) (lags : ∀ d, d ≠ 0 → Double.corr U V d = -2)
    {n : ℕ} (size : Fintype.card G + 1 = n) :
    IsRamsey n (4*n-3) := by
  have pos := Fintype.card_pos (α := G)
  apply Pair.exact_value (A := join U (-rev V)) (B := join V (flip (rev U)))
  · intro z
    unfold join
    split
    · exact s _
    · change Sign (-V (-z.2))
      rcases t (-z.2) with h|h <;> simp [Sign,h]
  · intro z
    unfold join
    split
    · exact t _
    · by_cases hz : z.2 = 0
      · simp [flip,rev,hz,e,Sign]
      · simpa [flip,rev,hz] using s (-z.2)
  · rw [join_total]
    simp [su,sum_rev,sv]
  · rw [join_total]
    simp [flip,sv,sum_sub_distrib,sum_rev,su]
  · rintro ⟨i,d⟩ hd
    fin_cases i
    · have ne : d ≠ 0 := fun h => hd (Prod.ext rfl h)
      change Double.corr _ _ (0,d) ≤ 0
      rw [expand, same, same, negL, negR, reverse, both _ _ ne]
      have h := lags d ne
      rw [expand] at h
      rcases s d with h1|h1 <;> rcases s (-d) with h2|h2 <;> omega
    · change Double.corr _ _ (1,d) ≤ 0
      rw [cross]
      have := odd d
      omega
  · omega
  · rw [Fintype.card_prod,Fintype.card_fin]
    omega

omit [DecidableEq G] in
theorem from_pair {X Y : G → ℤ} (s : ∀ z, Sign (X z)) (t : ∀ z, Sign (Y z))
    (sx : ∑ z, X z = -1) (sy : ∑ z, Y z = 1)
    (odd : ∀ d, 0 ≤ Y d + Y (-d)) (lags : ∀ d, d ≠ 0 → Double.corr X Y d = -2)
    {n : ℕ} (size : Fintype.card G + 1 = n) :
    IsRamsey n (4*n-3) := by
  classical
  have pick : ∃ z, X z = -1 := by
    by_contra! h
    have lower : (0:ℤ) ≤ ∑ z, X z := sum_nonneg (fun z _ => by
      rcases s z with h1|h1 <;> have := h z <;> omega)
    omega
  obtain ⟨b,hb⟩ := pick
  let U := fun x => -X (b+x)
  refine normalized (U := U) ?_ t ?_ sy ?_ odd ?_ size
  · intro z
    rcases s (b+z) with h|h <;> simp [Sign,U,h]
  · have eq : ∑ z, X (b+z) = -1 := (Equiv.sum_comp (Equiv.addLeft b) X).trans sx
    simp [U,eq]
  · simp [U,hb]
  · intro d ne
    rw [← lags d ne,expand,expand]
    congr 1
    unfold shift U
    rw [← Equiv.sum_comp (Equiv.addLeft b) (fun z => X z * X (z+d))]
    apply sum_congr rfl
    intro z _
    change -X (b+z) * -X (b+(z+d)) = X (b+z) * X (b+z+d)
    rw [neg_mul_neg,add_assoc]

end Book.Bip.Interleave

namespace Book.Bip

theorem half_field (F : Type) [Field F] [Fintype F] (hq : Fintype.card F % 4 = 3)
    {n : ℕ} (hs : Fintype.card F + 1 = 2*n) : IsRamsey n (4*n-3) := by
  classical
  let _ : Fintype (Szekeres.G F) := Fintype.ofFinite _
  obtain ⟨size,a,b,x,y,odd,lags⟩ := Szekeres.skew_data F hq
  exact Interleave.from_pair a b x y odd lags (by omega)

theorem half_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) {n : ℕ} (hs : p^e+1 = 2*n) : IsRamsey n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have c : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  exact half_field (GaloisField p e) (by rwa [c]) (by rwa [c])

set_option maxRecDepth 6000 in
theorem value_142 : IsRamsey 142 565 :=
  half_prime_power 283 1 (by decide) (by decide) (by decide) (by decide)

end Book.Bip

/-!
# A pair for 130
-/
namespace Book.Bip
set_option maxRecDepth 25000 in
set_option maxHeartbeats 15000000 in
theorem value_130 : IsRamsey 130 517 :=
  Pair.of_words 130 258
    0x2c8a54373930951be2f3e41635ed7e6a9be3297fa8472f09297544d132602e70f
    0x2f21d8d5331017f0f4510f3c6d65f4fbba6333d522c1a503a1df7ce3d94885906
    (by decide +kernel) (by decide) (by decide)

end Book.Bip

/-!
# Additional skew conference certificates

The first Goethals-Seidel example of Djokovic at v = 37, reproduced in
https://documents.uow.edu.au/~jennie/WEBPDF/175_1992.pdf#page=65
The signed entries and all orthogonality relations are verified below.
-/
namespace Book.GoodBlocks
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

def words148 : Fin 148 → ℕ := make 37 #[
  0x10000010101010100010101000101000001010000010000000100000000000101000100, 0x1010000000100010001010000010100000000010100010001010101010001000000000100, 0x1000101010000000001000001010000000101000000000100010000010101010000000001, 0x1010000000000000001000000000100010100010001000100010000000000010000010001,
  0x101010001000100000101000001010101000001000100000000000100010101010001, 0x10000010101010100010101000101000001010000010000000100000000000101000100, 0x1000101000101010101000100010001000100000100010101010001010101010101000000, 0x10101010000010001000000000101000000010100000100000000010101000101,
  0x10000000101010100010100000101010000010101010001000101000000000101010100, 0x10000010000000000010001000100010001010001000000000100000000000000010101, 0x10000010101010100010101000101000001010000010000000100000000000101000100, 0x10101010001000000000001000100000101010100000101000001000100010101000001,
  0x101010101010100010101010001000001000100010001000101010101000101000100, 0x1010101000000000101000100010101010000010101000001010001010101000000010000, 0x1000000000100010101010100010001010000000001010000010100010001000000010100, 0x10000010101010100010101000101000001010000010000000100000000000101000100]

theorem checked148 : BipSkew.Conference (Wide.entry words148) := by
  apply Wide.verify_skew <;> decide +kernel

end Book.GoodBlocks

namespace Book.Bip

theorem value_148 : IsRamsey 148 589 :=
  of_skew GoodBlocks.checked148 (by decide) (Fintype.card_fin _)

end Book.Bip

namespace Book.Bip

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem through_161 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 161) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 129
  · exact through_129 n lo small
  have hh : 130 ≤ n := by omega
  interval_cases n
  · exact value_130
  · exact of_prime_order 521 1 (by decide) (by decide) (by decide) (by decide)
  · exact half_prime_power 263 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 23 2 (by decide) (by decide) (by decide) (by decide)
  · exact value_134
  · exact pow_two_mul (q := 67) (through_129 68 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 271 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 68) (through_129 69 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 137 1 (by decide) (by decide)
  · exact pow_two_mul (q := 69) (through_129 70 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 139 1 (by decide) (by decide)
  · exact pow_two_mul (q := 70) (through_129 71 (by decide) (by decide)) (by decide) 1
  · exact value_142
  · exact of_prime_order 569 1 (by decide) (by decide) (by decide) (by decide)
  · exact twice_skew_prime_power 71 1 1 (by decide) (by decide) (by decide)
  · exact of_prime_order 577 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_146
  · exact pow_two_mul (q := 73) (through_129 74 (by decide) (by decide)) (by decide) 1
  · exact value_148
  · exact of_prime_order 593 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 149 1 (by decide) (by decide)
  · exact of_prime_order 601 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 151 1 (by decide) (by decide)
  · exact pow_two_mul (q := 76) (through_129 77 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 307 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 617 1 (by decide) (by decide) (by decide) (by decide)
  · exact half_prime_power 311 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 5 4 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 157 1 (by decide) (by decide)
  · exact pow_two_mul (q := 79) (through_129 80 (by decide) (by decide)) (by decide) 1
  · exact twice_skew_prime_power 79 1 1 (by decide) (by decide) (by decide)
  · exact of_prime_order 641 1 (by decide) (by decide) (by decide) (by decide)

end Book.Bip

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

namespace Book

theorem gap_two_odd_through_267 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 267) (ho : Odd n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  by_cases h : n ≤ 265
  · exact gap_two_odd_through_265 n lo h ho
  obtain ⟨k,hk⟩ := ho
  have : n = 267 := by omega
  rw [this]
  exact value_265_267

end Book

-- Public statements and their axiom dependencies.
#print Book.Contains
#print Book.Forces
#print Book.IsBookRamsey
#print Book.KTwo.Contains
#print Book.KTwo.Forces
#print Book.KTwo.IsRamsey
#print Book.Bip.TwoRows
#print Book.Bip.Contains
#print Book.Bip.Forces
#print Book.Bip.IsRamsey
#check Book.consecutive_upper
#check Book.Double.exact_value
#check Book.W59.checked
#check Book.value_58_59
#check Book.gap_two_upper
#check Book.of_conference
#check Book.prime_power
#check Book.powers_of_five
#check Book.value_25_27
#check Book.value_33_35
#check Book.value_49_51
#check Book.value_57_59
#check Book.W103.checked
#check Book.value_102_103
#check Book.W183.checked
#check Book.value_182_183
#check Book.Quartic.even_exists_field
#check Book.Quartic.EvenChar.norm
#check Book.Quartic.EvenChar.real_mod
#check Book.Quartic.from_character
#check Book.quartic_prime
#check Book.quartic_families
#check Book.arithmetic_102_103
#check Book.arithmetic_182_183
#check Book.value_222_223
#check Book.value_282_283
#check Book.value_482_483
#check Book.value_702_703
#check Book.value_842_843
#check Book.value_1122_1123
#check Book.value_1422_1423
#check Book.Double.gap_exact
#check Book.EvenPair.of_index
#check Book.value_30_32
#check Book.value_32_34
#check Book.value_34_36
#check Book.value_36_38
#check Book.value_38_40
#check Book.value_40_42
#check Book.value_42_44
#check Book.value_43_45
#check Book.value_44_46
#check Book.value_46_48
#check Book.value_48_50
#check Book.value_50_52
#check Book.value_52_54
#check Book.value_54_56
#check Book.value_56_58
#check Book.value_58_60
#check Book.value_60_62
#check Book.Barrier.necessary_congruence
#check Book.Barrier.even_books
#check Book.Barrier.even_books_large
#check Book.Barrier.gap_two_layers
#check Book.Barrier.gap_two_size
#check Book.Barrier.gap_two_small
#check Book.Board.exact_value
#check Book.Board.tile_prime_power
#check Book.Board.trivial_core
#check Book.Szekeres.legendre
#check Book.Szekeres.of_pair
#check Book.Szekeres.of_field
#check Book.szekeres
#check Book.Six.checked
#check Book.Six.upper
#check Book.value_4_6
#check Book.gap_two_through_63
#check Book.gap_two_interval
#check Book.Anticommuting.exact_value
#check Book.Sixteen.checked
#check Book.sixteen_conference
#check Book.sixteen_prime_power
#check Book.sixteen_powers_of_seventeen
#check Book.value_67_69
#check Book.ThirtyTwo.checked
#check Book.thirtytwo_conference
#check Book.thirtytwo_prime_power
#check Book.value_135_137
#check Book.value_231_233
#check Book.Ternary.obstruction
#check Book.Board.Border.order
#check Book.Board.Border.mod_three
#check Book.seventeen_mod
#check Book.seventeen_exact
#check Book.seventeen_not_square
#check Book.seventeen_no_board
#check Book.of_hadamard
#check Book.design_prime_power
#check Book.design_even_unbounded
#check Book.design_odd_powers
#check Book.design_32_34
#check Book.value_94_96
#check Book.value_188_190
#check Book.value_472_474
#check Book.Skew.Pattern.exact_value
#check Book.skew_prime_power
#check Book.value_87_89
#check Book.KTwo.Bounds.group_sq
#check Book.KTwo.Bounds.conference
#check Book.KTwo.mod_three_upper
#check Book.KTwo.hadamard_lower
#check Book.KTwo.prime_power_exact
#check Book.KTwo.value_96
#check Book.KTwo.value_474
#check Book.joint_odd_powers
#check Book.joint_even_unbounded
#check Book.Compact.Frame.exact_value
#check Book.compact_prime_power
#check Book.odd_prime_power
#check Book.compact_43_45
#check Book.value_139_141
#check Book.value_331_333
#check Book.Compact.powers
#check Book.Compact.not_square
#check Book.Compact.no_board
#check Book.Compact.no_core
#check Book.Compact.no_design
#check Book.Amicable.of_layers
#check Book.Amicable.Input.double
#check Book.amicable_conference
#check Book.amicable_dyadic
#check Book.amicable_prime_powers
#check Book.amicable_skew
#check Book.Reflected.Kernel.exact_value
#check Book.reflected_eight_prime_power
#check Book.double_odd_prime_power
#check Book.value_93_95
#check Book.value_117_119
#check Book.value_141_143
#check Book.value_157_159
#check Book.mirror_conference
#check Book.mirror_prime_power
#check Book.odd_pair_conference
#check Book.odd_pair_prime_powers
#check Book.value_475_477
#check Book.OddPair.sequence
#check Book.OddPair.no_prime_plus_two
#check Book.OddPair.no_amicable
#check Book.OddPair.no_four_tile
#check Book.Circle.descend
#check Book.Orthogonal.align
#check Book.Orthogonal.remove_four
#check Book.Orthogonal.two_squares
#check Book.Board.Border.two_squares
#check Book.KTwo.upper
#check Book.KTwo.of_conference
#check Book.KTwo.conference_iff
#check Book.KTwo.upper_prime_power
#check Book.KTwo.diagonal_alternative
#check Book.KTwo.value_190
#check Book.KTwo.nonsquare_upper
#check Book.KTwo.not_two_squares
#check Book.KTwo.nonsquare_exact
#check Book.KTwo.value_34
#check Book.KTwo.value_139
#check Book.KTwo.value_1744
#check Book.joint_powers_eleven
#check Book.KFour.prime_power
#check Book.KTwo.four_prime_power_lower
#check Book.KTwo.four_prime_power_exact
#check Book.KTwo.value_24
#check Book.KTwo.value_60
#check Book.KTwo.four_powers_23
#check Book.Tile.of_hadamard
#check Book.Tile.shape_large
#check Book.tile_exact
#check Book.tile_bipartite
#check Book.tile_prime_power
#check Book.tile_joint_odd_powers
#check Book.value_364_366
#check Book.KTwo.value_366
#check Book.value_734_736
#check Book.value_1858_1860
#check Book.KTwo.value_1860
#check Book.plane_pair
#check Book.value_272_274
#check Book.plane_prime_power
#check Book.plane_joint_odd_powers
#check Book.plane_unbounded
#check Book.value_454_456
#check Book.KTwo.value_456
#check Book.value_6016_6018
#check Book.KTwo.value_6018
#check Book.Bip.upper
#check Book.Bip.exact_of_good
#check Book.Bip.exact_of_symmetric
#check Book.Bip.regular
#check Book.Bip.hadamard
#check Book.Bip.prime_power
#check Book.Bip.value_34
#check Book.Bip.value_96
#check Book.Bip.value_190
#check Book.Bip.Limited.mass_small
#check Book.Bip.Limited.quadratic
#check Book.Bip.rigidity
#check Book.Bip.characterization
#check Book.Bip.unbalanced_at_two
#check Book.Bip.four_prime_power
#check Book.Bip.value_60
#check Book.triple_odd_powers
#check Book.triple_unbounded
#check Book.triple_96
#check Book.triple_34
#check Book.Wide.verify
#check Book.Mathon.checked
#check Book.value_91_93
#check Book.KTwo.value_12
#check Book.Ridge153.conference
#check Book.value_153_155
#check Book.value_305_307
#check Book.Verma85.checked
#check Book.value_171_173
#check Book.value_183_185
#check Book.KTwo.value_22
#check Book.Ridge185.conference
#check Book.value_185_187
#check Book.value_369_371
#check Book.five_exact
#check Book.five_prime_power
#check Book.five_joint_odd_powers
#check Book.value_152_154
#check Book.value_916_918
#check Book.KTwo.value_918
#check Book.Walsh.Kit.exact_value
#check Book.Walsh.Case189.checked
#check Book.value_187_189
#check Book.KTwo.lower_189
#check Book.WalshShift.Kit.exact_value
#check Book.WalshShift.Case269.checked
#check Book.value_267_269
#check Book.KTwo.lower_269
#check Book.Ridge117.conference
#check Book.value_235_237
#check Book.value_233_235
#check Book.BipSix.checked
#check Book.Bip.value_6
#check Book.KTwo.value_6
#check Book.six_comparison
#check Book.Transfer.ordinary_iff
#check Book.Transfer.symmetric_iff
#check Book.Transfer.books_iff
#check Book.Transfer.three_iff
#check Book.Bip.cut_balanced
#check Book.Bip.of_conference
#check Book.Bip.of_prime_order
#check Book.Bip.of_upper_endpoint
#check Book.Bip.value_12
#check Book.Bip.value_22
#check Book.BipEight.prime_power
#check Book.Bip.eight_prime_power
#check Book.Bip.odd_prime_power
#check Book.Bip.value_18
#check Book.Bip.value_42
#check Book.Bip.value_54
#check Book.KLift.Witness.lower
#check Book.KLift.Witness.nonsquare
#check Book.KLift.Witness.bip
#check Book.KLift.Witness.multiply
#check Book.KLift.Witness.amicable
#check Book.KLift.Witness.pow_two_mul
#check Book.KLift.dyadic
#check Book.KLift.skew_prime_power
#check Book.Bip.tensor_hadamard
#check Book.Bip.pow_two_mul
#check Book.KLift.twice_conference
#check Book.KLift.twice_prime_power
#check Book.KLift.dyadic_prime_power
#check Book.Bip.dyadic_prime_power
#check Book.Bip.all_prime_power
#check Book.KLift.skew_next
#check Book.Bip.of_skew
#check Book.Bip.of_amicable
#check Book.Bip.twice_skew_prime_power
#check Book.Bip.dyadic_order
#check Book.Wide.verify_skew
#check Book.GoodBlocks.checked36
#check Book.GoodBlocks.checked52
#check Book.GoodBlocks.checked76
#check Book.Bip.value_36
#check Book.Bip.value_52
#check Book.Bip.value_76
#check Book.BipEight.Sides.exact_value
#check Book.Bip.from_conference_order
#check Book.Gritsenko.checked
#check Book.KTwo.value_17
#check Book.Bip.value_17
#check Book.Bip.value_66
#check Book.Bip.value_86
#check Book.gap_two_odd_through_265
#check Book.Walsh.Kit.bipartite
#check Book.KTwo.value_189
#check Book.Bip.value_189
#check Book.triple_189
#check Book.triple_60
#check Book.Tile.bipartite
#check Book.tile_bipartite_host
#check Book.tile_bipartite_pp
#check Book.Bip.value_366
#check Book.triple_366
#check Book.Bip.through_77
#check Book.TwentyFour.checked
#check Book.twentyfour_conference
#check Book.twentyfour_prime_power
#check Book.value_245_247
#check Book.Bip.Pair.exact_value
#check Book.Bip.Pair.of_words
#check Book.Bip.value_78
#check Book.Bip.value_134
#check Book.Bip.value_146
#check Book.GoodBlocks.checked92
#check Book.GoodBlocks.checked124
#check Book.Bip.value_92
#check Book.Bip.value_124
#check Book.Bip.through_129
#check Book.KOrbit.balanced
#check Book.KLift.seventeen
#check Book.KTwo.value_18
#check Book.KCross.balanced
#check Book.KLift.of_skew_symmetric
#check Book.KLift.of_amicable
#check Book.KLift.skew_and_conference
#check Book.KLift.skew_and_paley
#check Book.KLift.thirtyfive
#check Book.KLift.fiftyone
#check Book.KLift.seventyfive
#check Book.KTwo.value_36
#check Book.KTwo.lower_52
#check Book.KTwo.value_76
#check Book.KPropus.checked92
#check Book.KPropus.checked124
#check Book.KLift.ninetyone
#check Book.KLift.oneTwentyThree
#check Book.KTwo.lower_92
#check Book.KTwo.lower_124
#check Book.WalshShift.Balanced.multiply
#check Book.WalshShift.Balanced.binary
#check Book.WalshShift.triangle
#check Book.binary_paths
#check Book.binary_paths_joint
#check Book.WalshShift.Balanced.five
#check Book.WalshShift.Balanced.thirteen
#check Book.WalshShift.Balanced.extend
#check Book.WalshShift.Balanced.golay
#check Book.WalshShift.Kit.bipartite
#check Book.Bip.value_269
#check Book.triple_333
#check Book.triple_parity
#check Book.KLift.of_conference_mate
#check Book.KLift.paley_mate
#check Book.KLift.fortyone
#check Book.KTwo.value_42
#check Book.KReflect.of_words
#check Book.KLift.seventyseven
#check Book.KTwo.value_78
#check Book.KLift.fiftythree
#check Book.KTwo.value_54
#check Book.KTwist.balanced
#check Book.KTwist.gap_exact
#check Book.KTwist.of_product
#check Book.KTwist.gap_product
#check Book.value_64_66
#check Book.KLift.sixtyfive
#check Book.KTwo.lower_66
#check Book.Szekeres.skew_data
#check Book.Bip.Interleave.normalized
#check Book.Bip.Interleave.from_pair
#check Book.Bip.half_field
#check Book.Bip.half_prime_power
#check Book.Bip.value_142
#check Book.Bip.value_130
#check Book.GoodBlocks.checked148
#check Book.Bip.value_148
#check Book.Bip.through_161
#check Book.Propus.Twin.exact_value
#check Book.Propus.Triple.orth
#check Book.Propus.Triple.exact_value
#check Book.Propus.Case267.checked
#check Book.value_265_267
#check Book.gap_two_odd_through_267
#print axioms Book.consecutive_upper
#print axioms Book.Double.exact_value
#print axioms Book.W59.checked
#print axioms Book.value_58_59
#print axioms Book.gap_two_upper
#print axioms Book.of_conference
#print axioms Book.prime_power
#print axioms Book.powers_of_five
#print axioms Book.value_25_27
#print axioms Book.value_33_35
#print axioms Book.value_49_51
#print axioms Book.value_57_59
#print axioms Book.W103.checked
#print axioms Book.value_102_103
#print axioms Book.W183.checked
#print axioms Book.value_182_183
#print axioms Book.Quartic.even_exists_field
#print axioms Book.Quartic.EvenChar.norm
#print axioms Book.Quartic.EvenChar.real_mod
#print axioms Book.Quartic.from_character
#print axioms Book.quartic_prime
#print axioms Book.quartic_families
#print axioms Book.arithmetic_102_103
#print axioms Book.arithmetic_182_183
#print axioms Book.value_222_223
#print axioms Book.value_282_283
#print axioms Book.value_482_483
#print axioms Book.value_702_703
#print axioms Book.value_842_843
#print axioms Book.value_1122_1123
#print axioms Book.value_1422_1423
#print axioms Book.Double.gap_exact
#print axioms Book.EvenPair.of_index
#print axioms Book.value_30_32
#print axioms Book.value_32_34
#print axioms Book.value_34_36
#print axioms Book.value_36_38
#print axioms Book.value_38_40
#print axioms Book.value_40_42
#print axioms Book.value_42_44
#print axioms Book.value_43_45
#print axioms Book.value_44_46
#print axioms Book.value_46_48
#print axioms Book.value_48_50
#print axioms Book.value_50_52
#print axioms Book.value_52_54
#print axioms Book.value_54_56
#print axioms Book.value_56_58
#print axioms Book.value_58_60
#print axioms Book.value_60_62
#print axioms Book.Barrier.necessary_congruence
#print axioms Book.Barrier.even_books
#print axioms Book.Barrier.even_books_large
#print axioms Book.Barrier.gap_two_layers
#print axioms Book.Barrier.gap_two_size
#print axioms Book.Barrier.gap_two_small
#print axioms Book.Board.exact_value
#print axioms Book.Board.tile_prime_power
#print axioms Book.Board.trivial_core
#print axioms Book.Szekeres.legendre
#print axioms Book.Szekeres.of_pair
#print axioms Book.Szekeres.of_field
#print axioms Book.szekeres
#print axioms Book.Six.checked
#print axioms Book.Six.upper
#print axioms Book.value_4_6
#print axioms Book.gap_two_through_63
#print axioms Book.gap_two_interval
#print axioms Book.Anticommuting.exact_value
#print axioms Book.Sixteen.checked
#print axioms Book.sixteen_conference
#print axioms Book.sixteen_prime_power
#print axioms Book.sixteen_powers_of_seventeen
#print axioms Book.value_67_69
#print axioms Book.ThirtyTwo.checked
#print axioms Book.thirtytwo_conference
#print axioms Book.thirtytwo_prime_power
#print axioms Book.value_135_137
#print axioms Book.value_231_233
#print axioms Book.Ternary.obstruction
#print axioms Book.Board.Border.order
#print axioms Book.Board.Border.mod_three
#print axioms Book.seventeen_mod
#print axioms Book.seventeen_exact
#print axioms Book.seventeen_not_square
#print axioms Book.seventeen_no_board
#print axioms Book.of_hadamard
#print axioms Book.design_prime_power
#print axioms Book.design_even_unbounded
#print axioms Book.design_odd_powers
#print axioms Book.design_32_34
#print axioms Book.value_94_96
#print axioms Book.value_188_190
#print axioms Book.value_472_474
#print axioms Book.Skew.Pattern.exact_value
#print axioms Book.skew_prime_power
#print axioms Book.value_87_89
#print axioms Book.KTwo.Bounds.group_sq
#print axioms Book.KTwo.Bounds.conference
#print axioms Book.KTwo.mod_three_upper
#print axioms Book.KTwo.hadamard_lower
#print axioms Book.KTwo.prime_power_exact
#print axioms Book.KTwo.value_96
#print axioms Book.KTwo.value_474
#print axioms Book.joint_odd_powers
#print axioms Book.joint_even_unbounded
#print axioms Book.Compact.Frame.exact_value
#print axioms Book.compact_prime_power
#print axioms Book.odd_prime_power
#print axioms Book.compact_43_45
#print axioms Book.value_139_141
#print axioms Book.value_331_333
#print axioms Book.Compact.powers
#print axioms Book.Compact.not_square
#print axioms Book.Compact.no_board
#print axioms Book.Compact.no_core
#print axioms Book.Compact.no_design
#print axioms Book.Amicable.of_layers
#print axioms Book.Amicable.Input.double
#print axioms Book.amicable_conference
#print axioms Book.amicable_dyadic
#print axioms Book.amicable_prime_powers
#print axioms Book.amicable_skew
#print axioms Book.Reflected.Kernel.exact_value
#print axioms Book.reflected_eight_prime_power
#print axioms Book.double_odd_prime_power
#print axioms Book.value_93_95
#print axioms Book.value_117_119
#print axioms Book.value_141_143
#print axioms Book.value_157_159
#print axioms Book.mirror_conference
#print axioms Book.mirror_prime_power
#print axioms Book.odd_pair_conference
#print axioms Book.odd_pair_prime_powers
#print axioms Book.value_475_477
#print axioms Book.OddPair.sequence
#print axioms Book.OddPair.no_prime_plus_two
#print axioms Book.OddPair.no_amicable
#print axioms Book.OddPair.no_four_tile
#print axioms Book.Circle.descend
#print axioms Book.Orthogonal.align
#print axioms Book.Orthogonal.remove_four
#print axioms Book.Orthogonal.two_squares
#print axioms Book.Board.Border.two_squares
#print axioms Book.KTwo.upper
#print axioms Book.KTwo.of_conference
#print axioms Book.KTwo.conference_iff
#print axioms Book.KTwo.upper_prime_power
#print axioms Book.KTwo.diagonal_alternative
#print axioms Book.KTwo.value_190
#print axioms Book.KTwo.nonsquare_upper
#print axioms Book.KTwo.not_two_squares
#print axioms Book.KTwo.nonsquare_exact
#print axioms Book.KTwo.value_34
#print axioms Book.KTwo.value_139
#print axioms Book.KTwo.value_1744
#print axioms Book.joint_powers_eleven
#print axioms Book.KFour.prime_power
#print axioms Book.KTwo.four_prime_power_lower
#print axioms Book.KTwo.four_prime_power_exact
#print axioms Book.KTwo.value_24
#print axioms Book.KTwo.value_60
#print axioms Book.KTwo.four_powers_23
#print axioms Book.Tile.of_hadamard
#print axioms Book.Tile.shape_large
#print axioms Book.tile_exact
#print axioms Book.tile_bipartite
#print axioms Book.tile_prime_power
#print axioms Book.tile_joint_odd_powers
#print axioms Book.value_364_366
#print axioms Book.KTwo.value_366
#print axioms Book.value_734_736
#print axioms Book.value_1858_1860
#print axioms Book.KTwo.value_1860
#print axioms Book.plane_pair
#print axioms Book.value_272_274
#print axioms Book.plane_prime_power
#print axioms Book.plane_joint_odd_powers
#print axioms Book.plane_unbounded
#print axioms Book.value_454_456
#print axioms Book.KTwo.value_456
#print axioms Book.value_6016_6018
#print axioms Book.KTwo.value_6018
#print axioms Book.Bip.upper
#print axioms Book.Bip.exact_of_good
#print axioms Book.Bip.exact_of_symmetric
#print axioms Book.Bip.regular
#print axioms Book.Bip.hadamard
#print axioms Book.Bip.prime_power
#print axioms Book.Bip.value_34
#print axioms Book.Bip.value_96
#print axioms Book.Bip.value_190
#print axioms Book.Bip.Limited.mass_small
#print axioms Book.Bip.Limited.quadratic
#print axioms Book.Bip.rigidity
#print axioms Book.Bip.characterization
#print axioms Book.Bip.unbalanced_at_two
#print axioms Book.Bip.four_prime_power
#print axioms Book.Bip.value_60
#print axioms Book.triple_odd_powers
#print axioms Book.triple_unbounded
#print axioms Book.triple_96
#print axioms Book.triple_34
#print axioms Book.Wide.verify
#print axioms Book.Mathon.checked
#print axioms Book.value_91_93
#print axioms Book.KTwo.value_12
#print axioms Book.Ridge153.conference
#print axioms Book.value_153_155
#print axioms Book.value_305_307
#print axioms Book.Verma85.checked
#print axioms Book.value_171_173
#print axioms Book.value_183_185
#print axioms Book.KTwo.value_22
#print axioms Book.Ridge185.conference
#print axioms Book.value_185_187
#print axioms Book.value_369_371
#print axioms Book.five_exact
#print axioms Book.five_prime_power
#print axioms Book.five_joint_odd_powers
#print axioms Book.value_152_154
#print axioms Book.value_916_918
#print axioms Book.KTwo.value_918
#print axioms Book.Walsh.Kit.exact_value
#print axioms Book.Walsh.Case189.checked
#print axioms Book.value_187_189
#print axioms Book.KTwo.lower_189
#print axioms Book.WalshShift.Kit.exact_value
#print axioms Book.WalshShift.Case269.checked
#print axioms Book.value_267_269
#print axioms Book.KTwo.lower_269
#print axioms Book.Ridge117.conference
#print axioms Book.value_235_237
#print axioms Book.value_233_235
#print axioms Book.BipSix.checked
#print axioms Book.Bip.value_6
#print axioms Book.KTwo.value_6
#print axioms Book.six_comparison
#print axioms Book.Transfer.ordinary_iff
#print axioms Book.Transfer.symmetric_iff
#print axioms Book.Transfer.books_iff
#print axioms Book.Transfer.three_iff
#print axioms Book.Bip.cut_balanced
#print axioms Book.Bip.of_conference
#print axioms Book.Bip.of_prime_order
#print axioms Book.Bip.of_upper_endpoint
#print axioms Book.Bip.value_12
#print axioms Book.Bip.value_22
#print axioms Book.BipEight.prime_power
#print axioms Book.Bip.eight_prime_power
#print axioms Book.Bip.odd_prime_power
#print axioms Book.Bip.value_18
#print axioms Book.Bip.value_42
#print axioms Book.Bip.value_54
#print axioms Book.KLift.Witness.lower
#print axioms Book.KLift.Witness.nonsquare
#print axioms Book.KLift.Witness.bip
#print axioms Book.KLift.Witness.multiply
#print axioms Book.KLift.Witness.amicable
#print axioms Book.KLift.Witness.pow_two_mul
#print axioms Book.KLift.dyadic
#print axioms Book.KLift.skew_prime_power
#print axioms Book.Bip.tensor_hadamard
#print axioms Book.Bip.pow_two_mul
#print axioms Book.KLift.twice_conference
#print axioms Book.KLift.twice_prime_power
#print axioms Book.KLift.dyadic_prime_power
#print axioms Book.Bip.dyadic_prime_power
#print axioms Book.Bip.all_prime_power
#print axioms Book.KLift.skew_next
#print axioms Book.Bip.of_skew
#print axioms Book.Bip.of_amicable
#print axioms Book.Bip.twice_skew_prime_power
#print axioms Book.Bip.dyadic_order
#print axioms Book.Wide.verify_skew
#print axioms Book.GoodBlocks.checked36
#print axioms Book.GoodBlocks.checked52
#print axioms Book.GoodBlocks.checked76
#print axioms Book.Bip.value_36
#print axioms Book.Bip.value_52
#print axioms Book.Bip.value_76
#print axioms Book.BipEight.Sides.exact_value
#print axioms Book.Bip.from_conference_order
#print axioms Book.Gritsenko.checked
#print axioms Book.KTwo.value_17
#print axioms Book.Bip.value_17
#print axioms Book.Bip.value_66
#print axioms Book.Bip.value_86
#print axioms Book.gap_two_odd_through_265
#print axioms Book.Walsh.Kit.bipartite
#print axioms Book.KTwo.value_189
#print axioms Book.Bip.value_189
#print axioms Book.triple_189
#print axioms Book.triple_60
#print axioms Book.Tile.bipartite
#print axioms Book.tile_bipartite_host
#print axioms Book.tile_bipartite_pp
#print axioms Book.Bip.value_366
#print axioms Book.triple_366
#print axioms Book.Bip.through_77
#print axioms Book.TwentyFour.checked
#print axioms Book.twentyfour_conference
#print axioms Book.twentyfour_prime_power
#print axioms Book.value_245_247
#print axioms Book.Bip.Pair.exact_value
#print axioms Book.Bip.Pair.of_words
#print axioms Book.Bip.value_78
#print axioms Book.Bip.value_134
#print axioms Book.Bip.value_146
#print axioms Book.GoodBlocks.checked92
#print axioms Book.GoodBlocks.checked124
#print axioms Book.Bip.value_92
#print axioms Book.Bip.value_124
#print axioms Book.Bip.through_129
#print axioms Book.KOrbit.balanced
#print axioms Book.KLift.seventeen
#print axioms Book.KTwo.value_18
#print axioms Book.KCross.balanced
#print axioms Book.KLift.of_skew_symmetric
#print axioms Book.KLift.of_amicable
#print axioms Book.KLift.skew_and_conference
#print axioms Book.KLift.skew_and_paley
#print axioms Book.KLift.thirtyfive
#print axioms Book.KLift.fiftyone
#print axioms Book.KLift.seventyfive
#print axioms Book.KTwo.value_36
#print axioms Book.KTwo.lower_52
#print axioms Book.KTwo.value_76
#print axioms Book.KPropus.checked92
#print axioms Book.KPropus.checked124
#print axioms Book.KLift.ninetyone
#print axioms Book.KLift.oneTwentyThree
#print axioms Book.KTwo.lower_92
#print axioms Book.KTwo.lower_124
#print axioms Book.WalshShift.Balanced.multiply
#print axioms Book.WalshShift.Balanced.binary
#print axioms Book.WalshShift.triangle
#print axioms Book.binary_paths
#print axioms Book.binary_paths_joint
#print axioms Book.WalshShift.Balanced.five
#print axioms Book.WalshShift.Balanced.thirteen
#print axioms Book.WalshShift.Balanced.extend
#print axioms Book.WalshShift.Balanced.golay
#print axioms Book.WalshShift.Kit.bipartite
#print axioms Book.Bip.value_269
#print axioms Book.triple_333
#print axioms Book.triple_parity
#print axioms Book.KLift.of_conference_mate
#print axioms Book.KLift.paley_mate
#print axioms Book.KLift.fortyone
#print axioms Book.KTwo.value_42
#print axioms Book.KReflect.of_words
#print axioms Book.KLift.seventyseven
#print axioms Book.KTwo.value_78
#print axioms Book.KLift.fiftythree
#print axioms Book.KTwo.value_54
#print axioms Book.KTwist.balanced
#print axioms Book.KTwist.gap_exact
#print axioms Book.KTwist.of_product
#print axioms Book.KTwist.gap_product
#print axioms Book.value_64_66
#print axioms Book.KLift.sixtyfive
#print axioms Book.KTwo.lower_66
#print axioms Book.Szekeres.skew_data
#print axioms Book.Bip.Interleave.normalized
#print axioms Book.Bip.Interleave.from_pair
#print axioms Book.Bip.half_field
#print axioms Book.Bip.half_prime_power
#print axioms Book.Bip.value_142
#print axioms Book.Bip.value_130
#print axioms Book.GoodBlocks.checked148
#print axioms Book.Bip.value_148
#print axioms Book.Bip.through_161
#print axioms Book.Propus.Twin.exact_value
#print axioms Book.Propus.Triple.orth
#print axioms Book.Propus.Triple.exact_value
#print axioms Book.Propus.Case267.checked
#print axioms Book.value_265_267
#print axioms Book.gap_two_odd_through_267
