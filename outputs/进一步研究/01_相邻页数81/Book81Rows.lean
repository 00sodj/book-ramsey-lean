import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The Ramsey number of books with 80 and 81 pages is 323

Standalone Lean 4 proof. The first three sections define the Ramsey
predicate and prove the classical upper bound by counting pages and
applying parity. Both bounds are formalized in this file.

The lower certificate is the red adjacency matrix of a colouring on
322 vertices. This file does not invoke any property of its construction.
The kernel checks symmetry, row degrees and distances for all pairs.
See Book.Direct81.exact at the end.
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
# An independent certificate for a consecutive book number

Each row records incident red edges using one binary digit per 16-bit
lane. All bits on the diagonal vanish. Reduction modulo 65535 counts
the red neighbours and the distance between rows. Both facts are proved
below. The input data need no Hadamard, orbit, or design assumptions.
-/

namespace Book.Direct
open Finset

def digit (x i : ℕ) : ℕ := (x >>> (16*i)) % 65536

def entry {N : ℕ} (w : Fin N → ℕ) (i j : Fin N) : ℤ :=
  if i=j then 0 else 1-2*(digit (w i) j.val : ℤ)

private theorem telescoping (x N : ℕ) :
    ∃ k : ℕ, x = (x >>> (16*N)) + (∑ i : Fin N, digit x i.val) + 65535*k := by
  induction N with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let t := x >>> (16*n)
    refine ⟨k + t/65536,?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 16]
    change x = t/65536 + ((∑ i : Fin n, digit x i.val) + t%65536) + _
    change x = t + (∑ i : Fin n, digit x i.val) + _ at h
    omega

theorem count {x N : ℕ} (small : N < 65535) (size : x >>> (16*N) = 0)
    (bin : ∀ i : Fin N, digit x i.val ≤ 1) :
    (∑ i : Fin N, (digit x i.val : ℤ)) = (x % 65535 : ℕ) := by
  have bound : (∑ i : Fin N, digit x i.val) ≤ N := by
    simpa using sum_le_sum (s := univ) (fun i _ => bin i)
  obtain ⟨k,h⟩ := telescoping x N
  rw [size] at h
  have eq : (∑ i : Fin N, digit x i.val) = x%65535 := by omega
  exact_mod_cast eq

theorem xor_digit (x y i : ℕ) :
    digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  unfold digit
  rw [Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 16)

private theorem binary {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a ^^^ b) ≤ 1 ∧ (1-2*(a:ℤ))*(1-2*(b:ℤ)) = 1-2*((a ^^^ b : ℕ):ℤ) := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> decide

theorem verify {N n : ℕ} (order : N+2 = 4*n) (w : Fin N → ℕ) (small : N < 65535)
    (size : ∀ i, w i >>> (16*N) = 0)
    (bin : ∀ i j : Fin N, digit (w i) j.val ≤ 1)
    (diag : ∀ i, digit (w i) i.val = 0)
    (symm : ∀ i j, digit (w i) j.val = digit (w j) i.val)
    (wt : ∀ i, 2*(w i % 65535)+2=N)
    (dist : ∀ i j, i ≠ j → N + 4*digit (w i) j.val ≤ 2*((w i ^^^ w j)%65535)+2) :
    IsBookRamsey (n-1) n (4*n-1) := by
  have rep (i j : Fin N) : entry w i j =
      1-2*(digit (w i) j.val : ℤ) - if i=j then 1 else 0 := by
    by_cases e : i=j
    · simp [entry,e,diag]
    · simp [entry,e]
  have val : Valid (entry w) := by
    constructor
    · intro i j
      rw [rep,rep,symm i j]
      simp only [eq_comm (a := i)]
    · intro i j e
      have := bin i j
      rw [rep,ite_eq_right e]
      unfold Sign
      omega
  have dz (i : Fin N) : entry w i i = 0 := by simp [entry]
  have rw1 (i : Fin N) : row (entry w) i = 1 := by
    have c := count small (size i) (bin i)
    have a := wt i
    simp only [row,rep,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte,c]
    omega
  have prod (i j : Fin N) (e : i ≠ j) : dot (entry w) i j ≤ 0 := by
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
    have sx : (w i ^^^ w j) >>> (16*N) = 0 := by
      rw [Nat.shiftRight_xor_distrib,size,size,Nat.xor_zero]
    have bx (k : Fin N) : digit (w i ^^^ w j) k.val ≤ 1 := by
      rw [xor_digit]
      exact (binary (bin i k) (bin j k)).1
    have c := count small sx bx
    have a := dist i j e
    simp only [dot,point,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte,c]
    omega
  refine ⟨consecutive_upper n (by omega),fun m hm => ?_⟩
  apply witness val _ _ (by simp; omega)
  all_goals
    intro i j e col
    have p := four_pages val e col
    rw [rw1,rw1,dz,dz,Fintype.card_fin] at p
    have u := prod i j e
    omega

end Book.Direct

/-!
# Direct 322-row certificate

This file uses only the red adjacency data and the counting bound.
Bit j of row i records whether i and j are joined by a red edge.
The function expand spaces these bits 16 places apart for counting.
The certificate is checked after expansion, so correctness is independent
of the procedure used to generate or space the input data.
-/

namespace Book.Direct81

private def input : Array ℕ := #[
  0x12c6b09e494091591e504b3b6e90436c962ced9f70ccbed7adb2de5316df5a6248b7de49b4e989304,
  0x22a760b33210b5ed72b5fb5abebd383cb298817aeb14852f7b332f91ab8284a54142c5c34de73ea50,
  0x1a9788a18fb8a7b704e7036a56af8594a0c2f72826e898d31272d770f50c793b52a8f0d6bf7a118f9,
  0x196003532c9351658011809ddd5d26bf561073debfe969d6d92dd4ffa594fdf882876502a53ff0054,
  0x388bc6aa7f07aa8cc24ae17618a4752badf93185f37999543e8255b80dd8b47f22dc4eab91343330e,
  0x3791d3ad29332807dcb8ae6c0da3231f2f722f778ade16eeb2aa6ae42621788f9d91e60706dc4a844,
  0x0ff32ed57fd696bdec1e560ef0db75fa91c81fd149e226cc09408a358c027e9114f148a0d6f34612e,
  0x0c3daf96a95bb61f0bb2d5c07198a377b16af87dd783c922a94b0522e6ec0d43f1cfea1189d2a0e04,
  0x0ddaef33401d26ce38649427313d4a3121bbcbabb8a336d1fb4ec229139b2af633b2ad7337912d051,
  0x34680fe003f7999d450d2d95d1ee09db9ee8b6c234d5d46e6101ff80fedd0a2e11f6246117493dc93,
  0x2e0fc0f7eab5ce70e0c4b7f21ef9e099c905130b96e7c78c62954087e07c5bc2043ece6cf5d9e8a80,
  0x032c277c1c14e58632005ad1f9721638e2f3c1cf67fec67d635e1f846f2cf81a2fab1a763078426a6,
  0x0a5223461aba8f82a4bdd3affd48109688f75772c08db97a1e444ffa577b40458f7f4dbd4444a8315,
  0x2efd295b19ecba00afe33700f75513c0bd755c2c33340efda0c867c50b5090fac6d7e02aac3d3c872,
  0x23455bae65b85fbe1593bab885a06f9458cbe65cb51722c582718c255aba8e7ba27946fa8331aa342,
  0x05996ad0d9932d61488bdc64b4ded3bf2a14bb44d616bcdd932c7955326f93696324095add2887723,
  0x29188d9078786bf119f830e5539e72546c84ea3738798c2a647c7c92b9daf6a31e616be49ee56221e,
  0x00a781cfd57337468e9e195a5fc1df5f30337d5130b1e3aa622a818ec3dfa2d81b105167e6015779a,
  0x16c4a740432d3de6d8df4f39794e49013a932b1049682724c21859efe8d6ed636dfd8ad9a9df30c68,
  0x20b66b5837266332d1f2794bb5563d0a6447223d57c6c1d2cce66c4f94a64ab703d66ee3778a0d489,
  0x1b9f05540d22cc58d564c262db5a070ecb2d26abf881b2adcb99761fea9e051fd781a497cb207674b,
  0x261bba5610219b6dd72fbfe664581a0d9c1824e0af320b124827fb37d5823a5e7f2e327fb2f4c00ce,
  0x0736122ce15fcf88e9d5decbcc22eb73c8fd1a1afb142836740742dc35d3db32d18ae250be225303a,
  0x084f31ea641e1a05c97711b2efe46e321d703ab82ee8c65f97e9e1d63a04c6047338bdf158f0cae2d,
  0x101c5ff2db400fbca6d989e181fcd16c08c95516bbf946909be14f2c8230a386c9a7fd4d6aaa46dfc,
  0x1c35e0fe84ef05e0110ec5c83ef08ec30295e2c1f1718ef71fe518d19e0a8883bc9d7e350e9f1e85f,
  0x05dec08754c67fb1b53a9c231e895eea78c446f58bca153f2019cc50efc86176a117873b390a51ee7,
  0x3b6a0eebecf2af4b1aee6297d0e5e6dea83ee9217d69062298b62ac320a20864855f045b7a3ad05e3,
  0x1671378de0c8aae470eacf8ce983eae4ad918325cdc65151e3b155d9f09c20b8d29771e7d041cc79e,
  0x00eca33ae6d5a8b3c5e899117d34ecf9afc63627b591f2e85c32ea54d8a331107d03989e84b7b4364,
  0x344d9e9a9824d6e7a0966db040949208d19253595645d4cb7c0ccaedb3434dbeddd1b792d224bb76f,
  0x31e2f7b15aa396322df6e81f29bf508f9147de39f850382511ed254eb94c8b1c6b8e167480fd5a086,
  0x13254b20b9e136d8eb668ad8952eb3cd31ad18a9af5ac652251cd21f3c4b66590f3155b925ce98f55,
  0x3da96297b5be99d237d16454bc99bf929ea7c41e5b304e92429ad6484117632c31b02ddd90d6e2d0d,
  0x151089b7cc6eb1a8e6754ced57b9c642b6dd15ba5eeaf5098ea72b9c40669639bb4922ea0599a9442,
  0x215c7c27f086a515cea778a1a229faaaa2603d685c17a8c46ab8d5f600de7c02aebb3e852f077e4dd,
  0x0a7cd9bf392540824c0f538107b1330947f7bfc0499306b21b9b7dfab6c627b5c04201fcb1fbe13b3,
  0x0eea54238a235d809bba57178a2d800f5af5687577ab5119a226fe453bae3f1a50a978a847c3ae93e,
  0x0ca11ae9d1a05301b060d55cc4e7db8c547443afc8b77ac87ef93f9afd3a2e45797b8a01ab3331c24,
  0x0d84b588fe60d44165ad94796b86f44cd334966297396f249096df755e702cfb22da6d5372d24f411,
  0x12f99dc3947e681ef094cb0443cd9e526f6b035be7119a2d185fd07d700ad66862665e093eef4d984,
  0x02a8fe1ddc8fc94e85f79b552013d6a3ce3b7638a0fa1f5223c5a886d8c85ca11ce1c543596ab7f50,
  0x357fb8090709e6990099ec8266070d25e1ecf356fce02a1643f66b84f376f6dc1e110c29699efcf07,
  0x116be4fc97350e8d3df108963af29d1909f8ce3e0d02c74b8e10757a19765dc9ec0f6303f709d5056,
  0x3c8e3d79a0d485789c9aa573e377aaf8820d6f558a1c461a971d857ad3a9f41df7c842a935583910a,
  0x149bad2b6cb0548a575bcd667325669c53ffa494d256844dac2514aed5f2fac005b6b194cc66d4cb1,
  0x2199e66da2e9d784d63038643863a8c5d0f125ff3a49986679f9ca6f0a3445e1d3441878bcf98573b,
  0x04e73c35383be9fc695a1d1ae23b3217ee899a9511a9e98c6ee85a701a28e44d895eb45ea238d9dd1,
  0x3658511d7753f64036cf2fa58f137d7ff135c5002459d1796760927f9206a705356fee129f3a20805,
  0x0f17ef8952e6f91e190596ea318758cafe6beaca9ea1c503e3a4f6f8161181844d095a8ae53f923ac,
  0x13a038c7423d7e314ec0ca5de6c948117944bd0fe3ddcf3ea3c6c43b943a0c86bdc031ba1134b74ff,
  0x02042c9bb7af42d95afd9bf9f295bd8345aca932a28c3ddbfe092225ead0297ca3ad1a24065d425a7,
  0x1529d94a3298a352af1cccd4074438b4a4275cd3ddcb3352af102ed56a5add67608cb0e6d7f1578e9,
  0x0140d4590ffcac68aa3398bd0a5705d0ab1d59fcbd9743edf86357d295c04aaf11301a9d8bd683f8b,
  0x3feb216ed96561ffaca9a616ff60d349668a5f66996499732c013465803c8eb413299e9009f2cb699,
  0x2bce5fb485fdb2c1d416f23381ba8fd1b5b427d9e02f6902c61425f51f2c92e60985b98ec8ae45c94,
  0x3e231f26564f242117b6a7dec1285c632354e479836566c5cce052c2ef5b75adc3220a4cb5e8e7771,
  0x2b3a4090c268902ec99972c79e9ec844975b3a566d3f9ed9b66496a6e89f64d5a1969236b01a5df45,
  0x1e5918b07785b556997147a4c6be7da9b2236abe45fd1d2c74d90b6b54a299da93005d3d4480d72d2,
  0x24e8bca42f72276af1257d1562aa255e201f02ea519c5cd69586c58dca9c63c4fe29c32aad35c2bfd,
  0x19a06eae0108ee74852f405db0a00b24e90176e07bbcf42fe728227ec5a317f8247eff047edfe9ba2,
  0x071407ab16358a7bbf2a5ee9d9a51c198d0e4ce54ebca8575c7f5107421cbf8198d48558d90bbf91c,
  0x285e332d9fab387c2228f1a3ed2395873f09d1e7d42c866f03d4e8bbc1e36f62e18073e096a353c60,
  0x324166d70440749ae9ababbcb8d90e6c73ef1a64a8feff824cbed98a1a699966d28868e4de3271821,
  0x0d0b7468696e38f37697d4f6aa6663423f868558f8e25a7a744bd302d2261d538ac65566672f303e4,
  0x2d4182c82007e1b806f634bc5cc62a2be6cdf5390f13ff7d97cea93949de2ac6c5a1d19cea6a4c990,
  0x028b0e67fb4df26201191b76d069f161f517f2d60b04d20199f3eb5b7bddda03ac9125970f1f4a087,
  0x156e403414e8fb0f42ce8c939e3a1ec4fc7ab101890f4cbf9ced4a6a62fc3b997ef0cd81c5f5070a8,
  0x3e8ce719e13b7f39a30567713917eb17784c50ca481a83e09e621a72ee4cd8bcd2331dad5021dd0f6,
  0x34924370e42c425d2c3f6d6f9d7eee004528dff0776f93b4e2db4d0117cb41087c4b400a8477d6fb5,
  0x319d194466a7dcef2ba26860c74a6c8bdb9ad86d48d5139ade86e6b8ab08927128bff9452cdb81332,
  0x330abc5e25e313b6286ceaf762502fcf14c3dba3f7185b8dc2a9336475497483815289da7d032ea3c,
  0x3047b3f4d8aee6105b0929ba6dfad282e165a8c63de632b1340e867ceda4bce59164814b5f47a695c,
  0x0c1816fd871871366fc695e5c8f38d3476439c09b26e3ce3c812fcf9a9c096550d1f843965c4de31f,
  0x1237cc7928c33a2535814bca127722ef3d50c64e75aa3bceb41cc1bb4bf283343de98edc10c26f599,
  0x02dfd6c080d160d3277d5b2208ce8afd67a6d4b249b7cfa7f5e420e585147619a3fe66e90530b256a,
  0x2aabdb9856d94da86e23735605965cf54add9dec57a935975519504ae2671c429fd1b4832e554848c,
  0x1e81d5343fdc5b958aac477c0b3a35f05ce0796358b6408f0567e81d11dea8e4e78e1257781ebc741,
  0x2484da660b5ed00b38ebfd7904680172d77ecb24df29fa072f59b4b6a82261b817355dffd409540da,
  0x39865dcb111f95c461e8207b83c51b3392b192271cf6274738479a6374fc1311fe47c2ae8ca6c4fed,
  0x08f8e9e663c1c85c3296110537e869edcf29c15922f63e1ccc367276656cc9bddb5903f2c2061ac7d,
  0x2f3b4328d26d29aee9a0893962d927bed124e59076c69d26d8412edb1a6f8698a6b09b4fb3527097c,
  0x23a66e97807996e9769245a44f6675aa6e637aa2b4b7713310ab23398aba948b44b30ff0b44cd1c6d,
  0x1a170fb3d68d36b506f4fc152e42235ece3f0ac40f8b56e77a80c603d4ef72754a4d3b50483c7e81a,
  0x26dfbf25fff7669b7ee780dd9ed40a249e1172d779f30947aed70d77e804a10a4d302100360429321,
  0x0754109116b4b173bd11e1563160e36749f9b1212afc49f1f98565606e6ce742357152d7f6a7fd143,
  0x286e38b49feaa57823350e6c19456a395df22f05f31d376aa8dc4ab09d03bb91f2ac14c3e909e8e8d,
  0x201cd359a6bb500253d8861ef2a85368a8885fe87f2025abf593eaee8422fa0feabd493699613df95,
  0x0435aeab3a12aa3f2b8e62378f5acfc152b527bea77a10294f0eab52b6204ac0e2b5e6cca11577719,
  0x09dee7a989b9a8de287aefdcc6587c6a5054244a281194d3c1cbd7d5addafd509d4c4fce42908dca0,
  0x3b490ee62745f0bec1091d4b2f17d2960834cd39e9a1d05ad3ef96658c22bb6bec1382e9dc447b691,
  0x098f4070f8ecfae162c6af8d61810d3f026b6ef64a79fbcb07f453442620ca72e5e2832383c7f439b,
  0x10ec673f95387f4eb30176ee46ce60eb87c4bf318dc9ace0afc1d807722412fe651a03c62c463391e,
  0x03b20367de2cc266a43d65b022962bff3aeca80dbd76ed480057307ea5926147da99bd4b04792fba3,
  0x0a1d394ffba79c72afa36c1f18be0e7464f8a3939c087e195b78e08d8afe989b015a620d106681afd,
  0x2ecaa45be9633378aa6c48c885aa1cb0cbf2a65c9ef548bbe927416b5467647568b98cae1a6956a52,
  0x3cb162d1e000647de8abdab3432015d39cf7e49b1b2f35fe899802a6e914aa0a584a7bff1f2e9d305,
  0x159c8990e6b1cf7f09e8339ea861136237f505d8d0bbcf744ce4853d13b31d3dc03180571dcd58eae,
  0x1ee583cb9817e501869638e7a23a6dc41d8b8aa6f84dc59639e274f519039959f7f1837c634365e84,
  0x12c337c0c03f64d2491d74c1163135ec9c58452da73b284d8e9eeb49167dc5b515b6d3650f73f06ce,
  0x22a5ab1874af4fa8993344a78ae9817cb7229503a893f41a46eb57e2ed61eae266cdd41a15a3ce54b,
  0x1a96e5742ce65a15b1247c94c485d935a29fbd14b7c25cb5d2022eb51b19bd41df7257a5988bf1489,
  0x269f4a4600c3d04b252fc09d6bb7f51028c1291f09410deaffd2dd1a77e9169803ad967ade1feec68,
  0x389b9ddb14d115e42f2a1e99bc2ae102ed6e231af467af5ca0733b44ae086374edc077957d15e1118,
  0x087609ea6127884c55d72e74281b94f470c659e7f1f515c7e0cf090662357675650b799dd36f1905f,
  0x3000cbf6dbdcc61828899602ea072e0f3e9224b97af060f961b76d837a4f5cfda56cff998412451fc,
  0x0c2ba2fc84a061325606ea29830d717399b85a362cfa8a8c6747a589cafb39b9c15f3d9bafeccb02d,
  0x0dd1e18656e0cdd896beabd3c077a33335529a8e7f10b199955bca63542c24e40cbb2265c5ac73e3a,
  0x0697f2dc534cd9987f596095d32da69f2112736992cb06f76c64b27da8b3404a7aca01cdc91a6ba96,
  0x288fc1923f16918dc2314e8de063cac56907ce018373a967871de58b90fcf81dd173bc4e769703b67,
  0x3f93d835093ab5071ca55991f9c4fce94d8d1095a022f64e55ef4a676063a43600af638fa95197a9f,
  0x340ddce2902ca7c233ef520ffd1365ff5f483fdfa6804815f40814be811d2a23ec410c6f46f2dda63,
  0x31c2de895ea6aea0e46a57c0ff78ab75562ae85aabc524aab7c4a90d43e01d291a363a9fb12358a1d,
  0x332557bcb9e3aa11cfa8d527764d4c30529bc398314fedd4305fd36ac61a76ac650da0e74a8b9a222,
  0x12469322484128491a69b444b2d3bd92d0c31659445a6f293f6926a5cdae9366de926cdbb75fdb73d,
  0x1d188696cd6e961a8f56fb1aa76738bd6e908366118e8524def933c4a5788e747ca0753ab64a2434d,
  0x25587bb77007b64cfa36835a5a4685d44ec6f60645f8aec0e626e6f90b6b6f0ad2468735497f0468a,
  0x3d62274122fa9fb925bd9b6006b0d7296733298d4d698ccd672924ffca795a377a82405b6286a09b7,
  0x2a8ad4a77a334d62d09ccc88f5568fe0b5e8dcac03c952e46a793770aad71ad4aea8637a5ca699d08,
  0x3e815aaba9a85b7095f398837b5a5c7ba3fa99c3617701418f26ee919474455abb408d15bc497a9a8,
  0x0b7b6a563d9b2f86089bed794ba7c848d70c04ab1bf449fdbe64a2ac968d15624e4905ddb3c154c07,
  0x0e798dd7087c6a82b9f0287bac26fdaf9208b5c0d12d377a271fc5296cc05289cb323e46cbbabc02f,
  0x330701ec6d7037ff1e9a1505201d98a3cf7512aafb40358aee14f5dd67e52e83f6725c740838979c4,
  0x0da84ff1ddf71941cd0f2baa6e002824e1cbc13fefba306b7c009435f1efc08eecd06c6de9b982431,
  0x32efe0fb07b58e9ee4c594edc10af2667614e8f5466e2ba85c2a56e45dfa078065817561193908bcb,
  0x2d4c3f7a6894c5f13000cb4e1e8b9d473d7b3c3015c61c261c7fd24785d1840f2529f9e7e1396dd36,
  0x2640225413bdbb65caef004203a5e66e43efc6dff782072403fbdfc5a19917d5bbfd9b84562c91011,
  0x070bd62de091df8ca715a109f7dc15422706ab25763e553ea3dcc104fd17bc25ca178e95c6b3811db,
  0x17be2c151907edf851c8f1bc0de4ecd415725df83566e10be390fc86444ae9d5f2e2851d0ebc0913e,
  0x001b2ef298320bbdd579a6190f036de1f337d9494c08669698f7797c490f8cd21167fe26954432fb3,
  0x1426507ea75707e0a8def224718f5284ff6aa4ee010a965b91c78d772c7ab1ae1b5abc44a707f0f0a,
  0x01c710c7451a7e31e9f2a7c53136b0c986bbe5c264f0883678599a9e996f30efe1bbe38a4199ce1a9,
  0x14d847604bc23da6b69b72da6691be11c52cbaab90fb4b12509a4bb28cbbcfb8e736b2924d690e907,
  0x21b81b483150e312a6f047ba3ab9c4831b98aac0873332adfae0171558edefe49f8de5e134eeb12af,
  0x1b0835580e188c48eee5fd0a14a9fbcb74c2e2d528a3d1d2ae16af5af001bfcaa7d24e58886d4ee7b,
  0x0b324ca966dae7085b676d306d5893091f8257579f6a2a1259f254ed9edc124cb562db9646493be62,
  0x0e5d16aca5dc8ec5d02e685f375d500f764fdc1e9831e0ade83029ab7c625116b2a5d163317e8b91d,
  0x2ceab3ae465fba2315aacae8925fb38c42a9199a16a675d28fb4d326391ee0b3b54654190ae573aa2,
  0x1da1612f359f20d03768bba340dec04cd85a3b584ba94f2440bf273cb3e7886136b796a497288fb7d,
  0x3aeb7f907380925619d65ce95e6186536adc15e68e48d536215731f659aa83ff88b28805a631ae56d,
  0x16a18f302f71b4eaf176f0a3aec1daa24c60fd463a740ee51d78e29c728f69cf284ff8aa4142e149a,
  0x0094ff6403092734c526a696de95f6dadfbec916520db94b6525454824849cdf7c3341fd32bb66d61,
  0x1471b0b5e8cb91a460d1727391441d18692e6ce1bd0139e06e63f51f772cb9a0adf0e3a974f85af63,
  0x01ece8a2e0d43593cdf567eec9531507cd19c1c59cc7c74983136a4eaf8334e8baeccc7ca8261b09d,
  0x0364f59e186054a66dafa566d46fedb3ac2c619f4f3046a64ae4049314f4f57e79e594364f4109335,
  0x3599bdcce57e286d7495d39b9c3d10add0e778a5075ac63a31e176a9978c5d702b19884cca056d149,
  0x3108e61e640fe9f707f7170ac7ef91dc117d0bc7e87038f538146c236ec2c688f99a798e7718a0e88,
  0x0cafbc08db49f6458199aaad9df92e9a0ecf8da949fa2a94d003a6c963e024836f247e90d629b9e97,
  0x327c190784eaf99cc28ed47e38f671390116cebe0ace0e57002e331df9e5c586a07b7c1f86b135798,
  0x12ea3c7fd4c4810f9cfab4e81d8e2117798590ca7379a82f5f88e74bb211faf3b82b02a7d1428cde0,
  0x3d5ed938012d42b98c1f5b5cf8c9f4feba33802fbfe90b201b38b0185a067ab6cffec30485048fe23,
  0x356b546016275c1d3bb253697591e3f4a49737829917a2c969a7e140f596856b8fe9dd2a50d85183d,
  0x11619acc1da353cf2064f763bb3de870ab452c5414eaf113889942f1aab75a8d2be2533dba363ea32,
  0x345f213d7c20f600454b125d00cc89f30e8a497bc416d17f99bb0678badb5ff21f7c286e60ba72d5c,
  0x0e045f99555e793e20c7a8067e68a08d81b42cf75117e989935f737e4b933836185556605df8d0e7d,
  0x1339e8cb43e13e211201f53bc93ab632c6ab1e313b158865869599732943fbd41bc3e8674359a1fed,
  0x0258c499b74162d134bd245ae56842929a5b388dd0ceb44a56ffb296935d85dae1f7489b33f6c68da,
  0x1507ad4b30eeb356d81cb3058cbac53d4bdcd42c788733ea0dd41ba2989eb52a6310e71a745e8acbe,
  0x1ea819a673395b956e4c78aa385786eaa31f627ca8343caabf8348ca8f18ed5a266330dad78a8ce8c,
  0x04803c2b2f2c508b4abbe2821ddadaffa801468b368ddddc20d210e55feb8e95fb2725c5f9df5016a,
  0x298426ed8327d58418e00f86071c76f42d0e14d0cbde0f391e70a1ba7e0d6f7a15872e4aeeb5be799,
  0x00e9dc752adde87c0e1226ebfd84df0e10f60222ce8645049cc83cfbc27f707a192ad4721abf36b1f,
  0x1b8c321bc2c60a97631a7229e6f61c9dfab44e52b362d240adeb40b860cd27cf17e94257eda5c98d3,
  0x1f4fea3057121052c2b0982c0575ea3bfbab2f63752c4c9b04e01f1bef5444289c1fe37c1b770d5ba,
  0x2937b5908345db26fe5af2d10b4fee97045b600489e4fc0d2d9a4f3597471a2ca6194d161fe1b0df1,
  0x3a38f526d417b3317831b8407bad113f84dcf848e86f53b9c4d998dd54b14ad944e5e4dc621511f2b,
  0x23d98bbd854e9ce18b58c2e7342793143be0cbb107557b9c4d878cd6ca958d544e664fc623509e8b9,
  0x2fe4997cd8013cbf9275805b64192ffe1b016d920f27907174d679acba78116530da64b4fc0d86d8f,
  0x084153019d6382fc5f90defab3f98e75f40e016c54f1127c17807c6e3dd13082707b8ff26c5cf50eb,
  0x38d52804ec590184bba58e55aff6234ffcf608d4a6e5a4815bd48170c1da4f8e2fd684aedbcb931a6,
  0x39656c8dfe7d40349a3dc2034d49b900c15fe5b2d4724dcef528d91028a993575fbf255b84622daea,
  0x2542b8e3d5997aeacf005fd6a755c50b99a1056c194bfca7d57e2cb07499e19b47cb2e05506b00b59,
  0x22f2efc87dacf1a99a84aec3a5a404f0caa18adc8028dbe8b8aaa91fa55e370ab40ed555c59069d7f,
  0x2db2519f2dc5e62fb1cd364924dce60d63218d04ec89404f0c41ebc84d9dcc4a49ec29fd0f6ddd76c,
  0x33333d318915c923675e3a0c6c649772b761cac8dad98598d6354a23b9fc21e2331d57a9ea5327265,
  0x0e31f46cc4b5973a4a383c2ec03cadcc5d41a72ec1f1e7733b0e1ad643ccc73e0a67e983988c7a1e1,
  0x0beb8929a40ad4f7ef4be0d061eb4d6dd7ae2002138a21f9326d4dd3010b4bafed274869de1c2b6dc,
  0x3f808c5c9e89ac93da13b140ceff42c2eda6584b85583547cb23192e1fb76210e178e76382abfc2bd,
  0x177686beeb8f5d5bb0a339889971451470a2244f4e213f1cb585335090c976cf675731e62cf03798d,
  0x08006b655cf3c2e77fdd40114dffe526a8c30f4602078b17edadb2835f423dfef410fac929a01cb87,
  0x385748cd6b7981b2fb3ea12058f514e752908fc98d9ee830a6c266067093d9386de33f337935e7d10,
  0x2706e062ff90f8e60d46ee472d8b93f850c4f071b5ada65cfe8b73bb5884c4acdae522312e80e59a4,
  0x267a4ec22dbff4b09e49b60b68cb2f892e123072765bf6912d51061a3370a5917a9bd34f7ae59b401,
  0x24a3138b8de1ed1db8573a2d4a6f73b191f0105397a0def3c6bc3c4ac68a9507aea6abf05097043d3,
  0x2131a910cd5ddf47746a1c2e5b395facce8d0063674d4ac2b34aa1e2bc778d44c0ba16af45ae6b93a,
  0x15cb23d1b3da440d93eff0c02469b45c9e4877a4e0c47721f64e10493ed6fe928849b6ffb08d23bb1,
  0x3c3e365b4ad57398dca446b713c1c1a4b62a8c672310e1d456cd489cbfa64779a83066d7ca5c87af4,
  0x2fd40d4eb8c91cb242737d8c8815f958a21bf1a6e2eaa2ae848de4767f1e0b8c380c8ec3777455b56,
  0x3df045dfbe099ad34113cb2fbb0041f744083ecc96534e0b7ede0fc9690634d65f3ad2d91f09025f0,
  0x13b715b0aa8f31da86a384bf238ac48fa4f5170cc7b482baed7bb8232b91dda43c762b3be22148a2b,
  0x30e64a99787d9836763cfc9890307bcc2b743c3310a89b1ddb579ca9f505d6eaf62da835630a92239,
  0x3644f4c2d99acaef9742408b49ed246de434a9acdb369fca42418e6cda4fd345970268b223df5f630,
  0x04fe678265a990a3aa40a16d5afc7643e06b5cbce106625e733478f1f2352e6ddc68760e7c4a662cb,
  0x218b51031dcd253bd045119e5b74dd55dec4e634dc1e14946b8e83bf260840f1fddf7850d3c0fa9b6,
  0x2b612c01ed044f0b240e29f7d3b48adfb9137b70c2822ff565d3fe180c36f7b7e904fe7f044594c08,
  0x3eb5c60c0c949a6a4cd815d317d0a11a7af8b5f2cddc3a41e0fc404b9909bc14e36b3d68ef8703ed7,
  0x153c1217cbb530a81d342bd175e2b4f87b0d12b3ca63389fa26a9fe2139619cd665cdce31a26687b8,
  0x2252cfe5b5460d5123d9fe55db84c1d8d301a4abada69b960f6849e833e2ec5d3490b832e8eda92f8,
  0x2cf211ccb8101ede4377be1213c884986f71da3f7a4e687057a19b33c6c3b1e98da11e4e19933d0af,
  0x0e4c42695d43c73f7dd4c1ce001159c7ceb61aaaee45e67c843a8d2183acf0cc2ac4338f9ed3a8e7b,
  0x34cf0ad56c198b027f2da1cff6024887e1aa451fdbbfd6811009f9d71ec4afa1028b5b90228c3dfee,
  0x3e167452f552ec878560ce20faf43fc1095b951a9ebd310025eebcd3afaf7fe069511160835c089db,
  0x2b84895dc3c6238c71ba79c77c8b042b7da33d381c3c42c4bf1d1e51f73a97c8d8be351853f4322c1,
  0x00817343aeedbd9b184f4224b7b09b3f475f29095d6cf326f065cf10db5073dc844ba724bbe00f64c,
  0x295568808f477f4ab45a803aa5d2a8aaa5dedcee222b5c2c2a2758cff29afe2955ce90c53015ee2f5,
  0x3afd5f0ecc12fbe96c710125a4e3b0a0541e263dbd8883ad450613a0265fa8dbb90c0b35f5ef3e9a9,
  0x18b9440cd596f66b4839a690994b78653a35df9976849e833e2f6d34dcb0632e8eda92f862e9a485c,
  0x26fae9e9864e1755eb48cd8f4550a5b864941859e830950532fcf6224eb519afab79f5d4a36ee4302,
  0x25a25ddcde022ad75215a7ef54a6a6a934bb044678856f3dcb6ac456b8684b10c655b8bdbc52bb852,
  0x233325be6a9a50d2a0af12df545d9f219cac8a6990df9225b5a0ddecc326f24f70c19f09b38c944fa,
  0x11ce2a8cfc555b263a25d7a8a3db841a37d8f281bb1d1356753a2e4e417e51175074722ccbdc7c551,
  0x343434e1d5cb4ccf8f30751350187b87e2e28ed5aefc53ef9777579f005200b3442c85bef7b428484,
  0x3fc0083b82f7621c651b444ea1fc664808fff0df841cfbb76650ebf7a0c428614e02ff77e9c02256e,
  0x17f78e78d772c1444eb2a30faef45751020eb0254e835860e33dcabc4f50c3f7b4ea3dec1905d8a64,
  0x38676d018384790be65ecf50de8b30227889afa7f4337670dc75a5e6074549c33263a35e1e98da31e,
  0x305169328b9f7d43777caba30415e4441a3eba5b1bf6f07e4b4831594d383696c8f84812f853597ce,
  0x370aa3953a5d000595c2eb168bebe9a8f491eab8de99aa7b884e5894c671237b886a99a16e339adcb,
  0x0662c925a22605772f41b4a3bbd312a17c39fd36c3d1f0869432938dfc0a5672d7dc0f87dabc04f36,
  0x24920c4c92d20e925a471b7923b36f25b86df6f1cd65ddf8180df6812137fcfe7807459400bbebe48,
  0x2173969ef33a1858b00a0c84677753e7da47b3326a2fc3475e1244070f8939b02be8e09d6df83c6f7,
  0x2ab0b33230ea34cd64d0276ac4f14d87eb52d1f3b99acc18fd1c9d4418d65b17061d33195b19f7ba8,
  0x3d36f863b7486ce6cd24128d94f640b6f35820b3505043b32e9bf165d379fa4c90e7dbdbc06932407,
  0x2dc5813743f1234e6173d781cb8e3bd18022a7ecfb4af39d3aa6b80a8971d516a4655045726eaf42f,
  0x0c03739eae81bc1fb9dc5517e4360462399fe4632ed7ab8a32b91c3d2455c2b3be26148a2b6d61c3b,
  0x1ff4ea716776d2c202ab963a6224b4f7f55140162c5fb6b6ca0d7d08840f1043eb24a68072e1fbfde,
  0x2861a512e38c5f077e2cf5da18e343f1032617be655d011bc8ecfe3c62cab0191d84efe8ab2acb9c3,
  0x074b3bddea79458d8762442a1d84b873781dbc4a61cc5ac9499d3fa611a8603c66d4cb5c478f73acd,
  0x193e1643fd91709875bf7cc20f3747b2458069b06394ff200924dfeb68390826df7cd906b19d8fa4a,
  0x25f44d7fd2431ab3104540b60e6aba53db4e836d62b8a5d0a9782fcdd4d1bc2b87aad12bcad4d1b09,
  0x23bf14f8721a311aa44e8161f93bb95ceb5609dc3dd17f5706a9a8a1755a09dad43c2bc208cfa1557,
  0x2f29b7f736aa66494c5901990a933ada73da0ca492659a10d3406b1765bfd32a79f756b6698219378,
  0x3624e1e1bbcac8ee1c3621e4734379183f9c4e18e5afe8b73bb58a4c2ded2e522b12e80c5924e506f,
  0x3bc1b23b5af46b5f4317ee253854a507e64090b901a5261b3031859e363baf19f99fc9ae3e8864e1b,
  0x2b0d92574bd62fd6537be4db516853a053590814e49b9dea51b2205153146ebf7e4ab708c45b5d535,
  0x0193555ebecda52f5dcc4caaa145305bd02233bf213f1cb187335090c9670f6f5331e72c7037b8cb6,
  0x2b5134b2ab074f223f1c876da6a87c59eee051953c02abe3918c178ffba14078be73b0c1d5be15e88,
  0x3ef5f76284929b387afd028e2d5eda59f1816080129c784e9ad3b48022e277f34cd09b37073ae3697,
  0x2a438f3d2046cdf38ec1dd90175e74a7014e07f57a3cee63e2839af831bc03c94a7cf033118747c67,
  0x3cf0807d92119e9b9947aaf0fda5dc2686d60bb031935a8ea154723b87ecc623b2d53b4e65664a7e0,
  0x11b69ef4f2bf394bb64b165080dc0867459a4db2944480fc02be86da5ce4a4deca83def0df56eca23,
  0x0b1ab3ee33e277eb68522a00be60e046a4bc6e93c6bf65c5514afc2af14095a076aaac2f824ebfdc2,
  0x3e42f9d3b15aeaaad4201438a13a945754af7f036fd29f5df8b0c1d2e7b28d1f2cbc1540ac8296632,
  0x142bc707e94e023e42620271ec15c8ea0de290d54c9d2dbf5214bf479f32c7cf17e94257eda5c98d3,
  0x3e2e24841fe80321235306b2343e5d3e1727317f8ad3b364fb1fe0e410aba4289c1fe37c1b770d5ba,
  0x2b2cd541e4bb032e93ca8f359461769623acf26a09e4fc0d2d9a4f35974705d359e6b2e9e01e4f20e,
  0x21bda5a31b1383a90b85dc3ad4d721c44bbb7401686f53b9c4d998dd54b15526bb1a1b239deaee0d4,
  0x1b1aea2999383c95387a05dbaa4c709d646b876807557b9c4d878cd6ca9592abb199b039dcaf61746,
  0x19a6ba1725d21c749e5509e6b88d2dd2c4359e454f27907174d679acba780e9acf259b4b03f279270,
  0x38f892087ba60c840d4c91bc8d0f974f8589ac5feb0eed83e87f8391c22ed082707b8ff26c5cf50eb,
  0x28578e07d69c047c04c46128f60ae67506f1486a991a5b7ea42b7e8f3e25af8e2fd684aedbcb931a6,
  0x1bfe9347b32cc62a163ddf674d7c0baeb8be960d14724dcef528d91028a98ca8a040daa47b9dd2515,
  0x062b795bcf279ed4f62303409912204a8260c330994bfca7d57e2cb07499fe64b834d1faaf94ff4a6,
  0x373e7baa0edccdd4781384f0ce39887f092396b44028dbe8b8aaa91fa55e28f54bf12aaa3a6f96280,
  0x2fb4fad2ec2164547ccbcbb0706ed8161ea5bdfdec89404f0c41ebc84d9dd3b5b613d602f09222893,
  0x1c0e4d9562a14febc2f82acee33f8339ce56949125267a6729cab5dc4603c1e2331d57a9ea5327265,
  0x1a2ce1cd581fa5cba31e17cc2a62ce99904fb9f73e0e188cc4f1e529bc33273e0a67e983988c7a1e1,
  0x392dbfe54741d0dbc3cd2de9a8d851d92c7de37b138a21f9326d4dd3010b545012d8b79621e3d4923,
  0x28bd10f148eeead38b849982adad6b5a5419d62345583547cb23192e1fb77def1e87189c7d5403d42,
  0x2075477f4f3877d797807174a74f1e5ca5d1bc93ce213f1cb585335090c9693098a8ce19d30fc8672,
  0x19ec93f1ef0aafb67c892e024a94a9203a6d73ed82078b17edadb2835f4222010bef0536d65fe3478,
  0x38dd86fb1ecb55e47c069e55693c9eaa7938f70e4d9ee830a6c266067093c6c7921cc0cc86ca182ef,
  0x08450c7a662ba84cfc417efb3e6cf5bcff93fe89ca5259a301748c44a77b24acdae522312e80e59a4,
  0x2ff6b6c525a52963c3bd40786f33d86c0c3a9279765bf6912d51061a3370ba6e85642cb0851a64bfe,
  0x1c2f6b9e866269721c637d5ecd8587cdea684b98285f210c3943c3b539757507aea6abf05097043d3,
  0x05d385375580c9e8f3ac473388e1388e27cd785ae74d4ac2b34aa1e2bc7792bb3f45e950ba51946c5,
  0x293dfa67be70991d846bf3c902204609bc879fdf20c47721f64e10493ed6e16d77b649004f72dc44e,
  0x1f4acdcfcb88b11f7fa81a3c17aabf068b12d094a310e1d456cd489cbfa6588657cf992835a37850b,
  0x1b8ea9e40c8b5a11fd963629d340b2e51bc7b1bc5d155d517b721b8980e1eb8c380c8ec3777455b56,
  0x12d2650e4bdb427dcd039bf2642e4bda62594d2316534e0b7ede0fc969062b29a0c52d26e0f6fda0f,
  0x1d42fd84cea3a180e4c3f5b534415f5cc9508a9347b482baed7bb8232b91c25bc389d4c41ddeb75d4,
  0x25654e3e71e02801cffc16e46b688dae60bc7a0c10a89b1ddb579ca9f505c91509d257ca9cf56ddc6,
  0x2689681cd1be14bea59c2fb92accd3b6cd9a648d64c96035bdbe719325b03345970268b223df5f630,
  0x076f7b0d839008e1508c1d03b98c6f8597d6598f9ef99da18ccb870e0dcace6ddc68760e7c4a662cb,
  0x379c7a852886064eea0438768f0d17e1224e238a23e1eb6b94717c40d9f7a0f1fddf7850d3c0fa9b6,
  0x0ff5f2457f0c01997740329cf20fe728487ed7c13d7dd00a9a2c01e7f3c917b7e904fe7f044594c08,
  0x33d1362154c90272b9c22748180206b89d1fbf173223c5be1f03bfb466f65c14e36b3d68ef8703ed7,
  0x0dd35413412a83871e830cc1cc19c19937ddeefb359cc7605d95601dec69f9cd665cdce31a26687b8,
  0x1857fa7534092b8ba89b7baf11ebbf6a0a24d016d2596469f097b617cc1d0c5d3490b832e8eda92f8,
  0x27efcdc68eb0680429f04af0303d4dc3e6544f477a4e687057a19b33c6c3ae16725ee1b1e66cc2f50,
  0x1833de1f53e3c9c3e965e84e6398a8903fb571e42e45e67c843a8d2183acef33d53bcc70612c57184,
  0x07cdd7f3bd441920492f2d32d4db66358c778ce2a440297eeff60628e13b4fa1028b5b90228c3dfee,
  0x17dd24fa35cd0e2e66d5981455a30081140d89501ebd310025eebcd3afaf601f96aeee9f7ca3f7624,
  0x1fc55d7af1b885293108f2795753c9ea24f9827563c3bd3b40e2e1ae08c577c8d8be351853f4322c1,
  0x242696416e6cbfd52539997cad4da4c1baeeeb8062930cd90f9a30ef24af93dc844ba724bbe00f64c,
  0x263884235c795d54d0def0a8b68e856b783f47959dd4a3d3d5d8a7300d651e2955ce90c53015ee2f5,
  0x18d87aedb88c536bd5f29cff7eff39c103636041fd8883ad450613a0265fb72446f3f4ca0a10c1656,
  0x0092b8ba89b6c2bfd3a981449a02dfbaf11ebbf6897b617cc1d092cb234f832e8eda92f862e9a485c,
  0x14729b5ea79463e1eb96c0f8c818739defdfe7782830950532fcf6224eb5065054860a2b5c911bcfd,
  0x01ed7557437acc310876bc5f83d2d42e2da2a1da877a90c234953ba94797ab10c655b8bdbc52bb852,
  0x34dd75ac4af2642686597acefbb060b657a753602f206dda4a5f22133cd9124f70c19f09b38c944fa,
  0x31aa822a31c9cf52feb14833f482f6795c53c9eac4e2eca98ac5d1b1be81b1175074722ccbdc7c551,
  0x131171e90e541a6882e56dc9eaefdfe74bba7cff5103ac106888a860ffade0b3442c85bef7b428484,
  0x224c800c939bf075fcef663dd63588db656996d47be3044899af14085f3bc8614e02ff77e9c02256e,
  0x3af270f85d7d057b43ea71f5af8922a139ce42824e835860e33dcabc4f50dc084b15c213e6fa2759b,
  0x16ad00813a0e7ffc5c68de654cf076578181ea6e34337670dc75a5e60745563ccd9c5ca1e16725ce1,
  0x325eda13ee681d4b4994165348c37e4c85c97b4c5bf6f07e4b4831594d3829693707b7ed07aca6831,
  0x0d14aa0a1c7b0c1be6882ef77d9b30710770660de166558477b1a76b398ec37b886a99a16e339adcb,
  0x12a19a02e77284b3f1061f9f172ba80a0202dc8ebc2e0f796bcd6c7203f5b672d7dc0f87dabc04f36,
  0x3d7b02029af640e7fac13d6fd24298fe09e7a988329a2207e7f2097edec81cfe7807459400bbebe48,
  0x2a864606a63422cdbf02b88e4890f9161f2d43c515d03cb8a1edbbf8f076d9b02be8e09d6df83c6f7,
  0x0168e400b85413d8ddc3734d6d3c3ac633b8971f066533e702e362bbe729bb17061d33195b19f7ba8,
  0x0b7048f84a9af42dd37c5b34d992429b946cc114d05043b32e9bf165d379e5b36f1824243f96cdbf8,
  0x0e7c118031fd87575423cbc7a0c6b622dbc46d433b4af39d3aa6b80a8971cae95b9aafba8d9150bd0,
  0x0cea32380e4e3eea17ac2a01526f5b524495b5ecaed7ab8a32b91c3d2455dd4c41d9eb75d4929e3c4,
  0x0fc7ac2abedbf224b3d939f6cb8092a52a480e9b6c5fb6b6ca0d7d08840f0fbc14db597f8d1e04021,
  0x13d81912b622fbac1b8eb19c7b1ce9a058728de3daa2fee4371301c39d3550191d84efe8ab2acb9c3,
  0x1dd7838ab25f7f684f8561491a2c1faabd078b52a1cc5ac9499d3fa611a87fc3992b34a3b8708c532,
  0x253f51394d9e42f59a7f7f3c37b208428812798fa394ff200924dfeb683917d9208326f94e62705b5,
  0x194ad064b07fdc3b70a243f66c8e2790e2391c75a2b8a5d0a9782fcdd4d1a3d478552ed4352b2e4f6,
  0x2761d8ca4c8f13dc05ecfa42caf67836366f5781822e80a8f956575e8aa5e9dad43c2bc208cfa1557,
  0x1860d49d30f674afff6b892b9606c3799ec34069d2659a10d3406b1765bfccd58608a949967de6c87,
  0x3811ad4d733438e9bdd7d026c0104e1930641006e5afe8b73bb58a4c2ded31add4ed17f3a6db1af90,
  0x37c8e65aaf2be13563761dc393caaf2793d54f2701a5261b3031859e363bb0e606603651c1779b1e4,
  0x3d068f66598c542cfbdbcd0fb3a6be05d75c5f4b249b9dea51b220515314714081b548f73ba4a2aca,
  0x15177f4b3a77d757c070279174af4b1e5da551fca13f1cb187335090c9671090acce18d38fc847349,
  0x1e1078a67675e995a25a0d5315435ed4b7a8332c7c02abe3918c178ffba15f87418c4f3e2a41ea177,
  0x1a73f350d075f6f4934f18f7d693714163b276cdd29c784e9ad3b48022e2680cb32f64c8f8c51c968,
  0x399236af8174f9c40bc5b3be51332a6aca867d0ec5c3119c1d7c6507ce43e3c94a7cf033118747c67,
  0x08f2dc5429f57e5c0780e50d5e73983d99ee6a888e6ca5715eab8dc478132623b2d53b4e65664a7e0,
  0x07ad5ed2024b42efbe7db7b4bf05076cc1c1ba7bd44480fc02be86da5ce4bb21357c210f20a9135dc,
  0x23fd606eea6aa3c99d5ced18921fc6318f616462c6bf65c5514afc2af1408a5f895553d07db14023d,
  0x123a80cb6184ac257333a7bf27ddbb76eddf27ef102d60a2074f3e2d184d6d1f2cbc1540ac8296632]

private def spread (x k : ℕ) :=
  let m := ((1 <<< 8192) - 1) / ((1 <<< (16*k)) - 1) * ((1 <<< k) - 1)
  (x ||| (x <<< (15*k))) &&& m

private def expand (x : ℕ) : ℕ :=
  let x := spread x 256
  let x := spread x 128
  let x := spread x 64
  let x := spread x 32
  let x := spread x 16
  let x := spread x 8
  let x := spread x 4
  let x := spread x 2
  let x := spread x 1
  x

private def rows (i : Fin 322) := expand (input[i.val]!)

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

open Direct

private abbrev OK (i : Fin 322) : Prop :=
  (rows i >>> 5152 = 0) ∧ digit (rows i) i.val = 0 ∧
  2*(rows i % 65535)+2=322 ∧
  ∀ j : Fin 322, i ≤ j →
    digit (rows i) j.val ≤ 1 ∧ digit (rows i) j.val = digit (rows j) i.val ∧
      (i ≠ j → 322 + 4*digit (rows i) j.val ≤ 2*((rows i ^^^ rows j)%65535)+2)

private abbrev part (k : Fin 23) : Prop :=
  ∀ j : Fin 14, OK ⟨14*k.val+j.val, by omega⟩

private theorem batch0 : part 0 := by decide +kernel
private theorem batch1 : part 1 := by decide +kernel
private theorem batch2 : part 2 := by decide +kernel
private theorem batch3 : part 3 := by decide +kernel
private theorem batch4 : part 4 := by decide +kernel
private theorem batch5 : part 5 := by decide +kernel
private theorem batch6 : part 6 := by decide +kernel
private theorem batch7 : part 7 := by decide +kernel
private theorem batch8 : part 8 := by decide +kernel
private theorem batch9 : part 9 := by decide +kernel
private theorem batch10 : part 10 := by decide +kernel
private theorem batch11 : part 11 := by decide +kernel
private theorem batch12 : part 12 := by decide +kernel
private theorem batch13 : part 13 := by decide +kernel
private theorem batch14 : part 14 := by decide +kernel
private theorem batch15 : part 15 := by decide +kernel
private theorem batch16 : part 16 := by decide +kernel
private theorem batch17 : part 17 := by decide +kernel
private theorem batch18 : part 18 := by decide +kernel
private theorem batch19 : part 19 := by decide +kernel
private theorem batch20 : part 20 := by decide +kernel
private theorem batch21 : part 21 := by decide +kernel
private theorem batch22 : part 22 := by decide +kernel

private theorem all_rows (i : Fin 322) : OK i := by
  have p : ∀ k, part k := by
    intro k
    fin_cases k
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
    · exact batch7
    · exact batch8
    · exact batch9
    · exact batch10
    · exact batch11
    · exact batch12
    · exact batch13
    · exact batch14
    · exact batch15
    · exact batch16
    · exact batch17
    · exact batch18
    · exact batch19
    · exact batch20
    · exact batch21
    · exact batch22
  let a : Fin 23 := ⟨i.val / 14, by omega⟩
  let b : Fin 14 := ⟨i.val % 14, by omega⟩
  have e : (⟨14*a.val+b.val, by omega⟩ : Fin 322) = i := by
    apply Fin.ext
    simp only [a,b]
    omega
  exact e ▸ p a b

theorem exact : IsBookRamsey 80 81 323 := by
  have u (i j : Fin 322) (e : i ≤ j) := (all_rows i).2.2.2 j e
  have sym (i j : Fin 322) : digit (rows i) j.val = digit (rows j) i.val := by
    rcases le_total i j with h|h
    · exact (u i j h).2.1
    exact (u j i h).2.1.symm
  refine Direct.verify (N := 322) (n := 81) (by decide) rows (by decide)
    (fun i => (all_rows i).1) ?_ (fun i => (all_rows i).2.1) sym
    (fun i => (all_rows i).2.2.1) ?_
  · intro i j
    rcases le_total i j with h|h
    · exact (u i j h).1
    rw [sym i j]
    exact (u j i h).1
  · intro i j e
    rcases le_total i j with h|h
    · exact (u i j h).2.2 e
    rw [sym i j,Nat.xor_comm]
    exact (u j i h).2.2 e.symm

end Book.Direct81

/-! ## Statement and axiom audit -/
#check Book.Contains
#check Book.Forces
#check Book.IsBookRamsey
#check Book.Direct.verify
#check Book.Direct81.exact
#print axioms Book.consecutive_upper
#print axioms Book.Direct.verify
#print axioms Book.Direct81.exact
