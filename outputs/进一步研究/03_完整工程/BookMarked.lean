import BookRamsey

/-! ## MarkedHadamard -/

/-!
# Removing two marked positions of a symmetric Hadamard matrix

The two columns multiply pointwise to the diagonal outside the marked
positions. After a sign change the remaining square is a Board.Tile.
Two binary coordinates lift it to an exact book Ramsey value.

The more general lift also allows a second matrix with different entries.
Only the diagonal and the absolute values of its row products matter.
-/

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
theorem raw_bound (i j : T) (e : i ≠ j) : dot (core H) i j ≤ 0 := by
  rw [raw_products h i j e]
  have s (x : T) : Sign (H (old x) none * H (old x) (some none)) :=
    sign_prod (h.sign _ _) (h.sign _ _)
  rcases s i with z | z <;> rcases s j with w | w <;> rw [z,w] <;> decide

end Core

theorem tile {H : Index T → Index T → ℤ} (h : Marked H) : Board.Tile (core H) := by
  refine ⟨core_signed h.toHadamard,?_,raw_bound h.toHadamard⟩
  intro i
  rw [raw_rows h.toHadamard, h.corner, h.link, diagonal h.toHadamard, h.mark]
  ring

section Lift
variable {A B : T → T → ℤ}

abbrev Point (T : Type) := T × Bool × Bool

def lift (A B : T → T → ℤ) (u v : Point T) : ℤ :=
  if u.2.1 = v.2.1 then (if u.2.2 = v.2.2 then B u.1 v.1 else -B u.1 v.1)
  else A u.1 v.1

omit [Fintype T] in
theorem valid (a : Signed A) (b : Signed B) : Valid (lift A B) := by
  constructor
  · intro u v
    simp only [lift, eq_comm (a := u.2.1) (b := v.2.1),
      eq_comm (a := u.2.2) (b := v.2.2), a.symm u.1 v.1, b.symm u.1 v.1]
  · intro u v _
    unfold lift
    split
    · split
      · exact b.sign _ _
      · rcases b.sign u.1 v.1 with e | e <;> rw [e] <;> unfold Sign <;> decide
    · exact a.sign _ _

theorem lift_rows (s : ∀ i, row A i = 1 + B i i) (u : Point T) :
    row (lift A B) u = 2 + 2 * lift A B u u := by
  rcases u with ⟨i,r,x⟩
  have one (k : T) : (∑ p : Bool × Bool, lift A B (i,r,x) (k,p)) = 2*A i k := by
    cases r <;> cases x <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, lift, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte] <;> ring
  unfold row
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [← mul_sum]
  simp only [lift, ↓reduceIte]
  change 2 * row A i = 2 + 2 * B i i
  rw [s]
  ring

private theorem lift_dot (A B : T → T → ℤ) (i j : T) (x y r t : Bool) :
    dot (lift A B) (i,r,x) (j,t,y) =
      if r = t then 2 * dot A i j + (if x = y then 2 else -2) * dot B i j else 0 := by
  have one (k : T) :
      (∑ p : Bool × Bool, lift A B (i,r,x) (k,p) * lift A B (j,t,y) (k,p)) =
        if r = t then 2*(A i k*A j k) + (if x = y then 2 else -2)*(B i k*B j k)
        else 0 := by
    cases r <;> cases t <;> cases x <;> cases y <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, lift, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte] <;> ring
  unfold dot
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  split <;> simp [*, sum_add_distrib, ← mul_sum]

private theorem norm (a : Signed A) (i : T) :
    dot A i i = (Fintype.card T : ℤ) := by
  simp only [dot, sq (a.sign _ _), sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem nonpos (a : Signed A) (b : Signed B)
    (bound : ∀ i j, i ≠ j → dot A i j + |dot B i j| ≤ 0)
    (u v : Point T) (e : u ≠ v) : dot (lift A B) u v ≤ 0 := by
  rcases u with ⟨i,r,x⟩
  rcases v with ⟨j,t,y⟩
  rw [lift_dot]
  split
  · rename_i h
    subst t
    by_cases hij : i = j
    · subst j
      have hn : x ≠ y := fun he => e (by rw [he])
      rw [ite_eq_right hn, norm a, norm b]
      omega
    · have := bound i j hij
      have h₁ := le_abs_self (dot B i j)
      have h₂ := neg_le_abs (dot B i j)
      split <;> omega
  · exact le_rfl

theorem exact_pair (a : Signed A) (b : Signed B)
    (s : ∀ i, row A i = 1 + B i i)
    (bound : ∀ i j, i ≠ j → dot A i j + |dot B i j| ≤ 0)
    {n : ℕ} (size : Fintype.card T + 1 = n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  classical
  have card : Fintype.card (Point T) + 4 = 4*n := by
    simp only [Point,Fintype.card_prod,Fintype.card_bool]
    omega
  have hv := valid a b
  refine ⟨gap_two_upper n hn he, fun m hm => ?_⟩
  apply witness hv _ _ (by omega)
  · intro u v huv h
    have eq := four_pages hv huv h
    rw [lift_rows s, lift_rows s] at eq
    have := nonpos a b bound u v huv
    omega
  · intro u v huv h
    have eq := four_pages hv huv h
    rw [lift_rows s, lift_rows s] at eq
    have := nonpos a b bound u v huv
    omega

theorem exact_tile (a : Board.Tile A) {n : ℕ} (size : Fintype.card T + 1 = n)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) :=
  exact_pair a.toSigned a.toSigned a.rows (fun i j e => by
    rw [abs_of_nonpos (a.bound i j e), add_neg_cancel]) size hn he

theorem exact_value {H : Index T → Index T → ℤ} (h : Marked H)
    {n : ℕ} (size : Fintype.card T + 1 = n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) :=
  exact_tile (tile h) size hn he

end Lift

private theorem scale {A : T → T → ℤ} (a : Signed A) {r : ℤ} (hr : Sign r) :
    Signed (fun i j => r * A i j) ∧
    ∀ i j, dot (fun x y => r * A x y) i j = dot A i j := by
  refine ⟨⟨fun i j => by rw [a.symm i j], fun i j => sign_prod hr (a.sign i j)⟩,?_⟩
  intro i j
  unfold dot
  exact sum_congr rfl fun k _ => by rcases hr with rfl | rfl <;> ring

/-- Either global sign is allowed, with no normalization on the two positions. -/
theorem exact_signed {H : Index T → Index T → ℤ} (h : Hadamard H)
    {s : ℤ} (hs : Sign s)
    (mark : ∀ x, H (old x) (old x) = s * (H (old x) none * H (old x) (some none)))
    {n : ℕ} (size : Fintype.card T + 1 = n) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  have neg : Sign (-H none none) := by
    rcases h.sign none none with z | z <;> rw [z] <;> unfold Sign <;> decide
  have a := scale (core_signed h) neg
  have b := scale (core_signed h) (sign_prod
    (sign_prod (h.sign none none) (h.sign none (some none))) hs)
  apply exact_pair a.1 b.1 _ _ size hn he
  · intro i
    change (∑ j, -H none none * core H i j) = _
    rw [← mul_sum]
    change -H none none * row (core H) i = _
    rw [raw_rows h, diagonal h, mark]
    rcases h.sign none none with z | z <;> rcases hs with w | w <;>
      rw [z,w] <;> ring
  · intro i j e
    rw [a.2, b.2, abs_of_nonpos (raw_bound h i j e), add_neg_cancel]

end Book.MarkedHadamard

/-! ## MarkedSquare -/

/-!
# A square family for books two pages apart

Any ordinary Hadamard matrix of order s gives a symmetric sign matrix
of order s² with diagonal 1. A Sylvester doubling supplies two columns
whose pointwise product is exactly the diagonal. Iterating the doubling
gives all n + 1 = 2^k s² with k positive.
-/

namespace Book.MarkedHadamard
open Finset Barrier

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
    {s : ℤ} (hs : Sign s)
    (mark : ∀ x, x ≠ a → x ≠ b → H x x = s * (H x a * H x b))
    {n : ℕ} (size : Fintype.card X = n + 1) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  classical
  let e := Equiv.ofBijective _ (bijective ne)
  have hh : Hadamard (fun i j => H (e i) (e j)) := by
    refine ⟨⟨fun _ _ => h.symm _ _,fun _ _ => h.sign _ _⟩,?_⟩
    intro i j ij
    exact (e.sum_comp (fun k => H (e i) k * H (e j) k)).trans
      (h.orth _ _ (e.injective.ne ij))
  have card := Fintype.card_congr e
  change Fintype.card (Option (Option (Rest a b))) = Fintype.card X at card
  rw [Fintype.card_option,Fintype.card_option] at card
  exact exact_signed hh hs (fun x => mark x.val x.property.1 x.property.2)
    (by omega) hn he

end Positions

variable {X : Type} [Fintype X] {H : X → X → ℤ}

def twice (H : X → X → ℤ) (u v : X × Bool) :=
  if u.2 && v.2 then -H u.1 v.1 else H u.1 v.1

theorem twice_had (h : Hadamard H) : Hadamard (twice H) := by
  constructor
  · constructor
    · rintro ⟨i,p⟩ ⟨j,q⟩
      cases p <;> cases q <;> simp [twice, h.symm i j]
    · intro u v
      unfold twice
      split
      · rcases h.sign u.1 v.1 with z | z <;> rw [z] <;> unfold Sign <;> decide
      · exact h.sign _ _
  · rintro ⟨i,p⟩ ⟨j,q⟩ ne
    have one (k : X) :
        (∑ r, twice H (i,p) (k,r) * twice H (j,q) (k,r)) =
          if p = q then 2*(H i k * H j k) else 0 := by
      cases p <;> cases q <;>
        simp only [Fintype.sum_bool, twice, Bool.false_eq_true, Bool.true_eq_false,
          Bool.true_and, Bool.false_and, ↓reduceIte] <;> ring
    unfold dot
    rw [Fintype.sum_prod_type]
    simp_rw [one]
    by_cases e : p = q
    · subst q
      have ij : i ≠ j := fun eq => ne (by rw [eq])
      simp only [↓reduceIte, ← mul_sum]
      exact mul_eq_zero_of_right 2 (h.orth i j ij)
    · simp [e]

theorem dyadic (k : ℕ) (h : Hadamard H) {a b : X}
    (mark : ∀ x, H x x = H x a * H x b)
    {n : ℕ} (size : 2^(k+1) * Fintype.card X = n + 1)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) := by
  induction k generalizing X with
  | zero =>
    apply from_positions (twice_had h) (a := (a,false)) (b := (b,true)) (by simp)
      (s := 1) (Or.inr rfl) _ _ hn he
    · rintro ⟨i,p⟩ _ _
      cases p <;> simp [twice, mark]
    · rw [Fintype.card_prod,Fintype.card_bool]
      norm_num at size
      omega
  | succ k ih =>
    apply ih (twice_had h) (a := (a,false)) (b := (b,true))
    · rintro ⟨i,p⟩
      cases p <;> simp [twice, mark]
    · rw [Fintype.card_prod,Fintype.card_bool]
      rw [pow_succ 2 (k+1)] at size
      rw [← size]
      ring

def square (H : X → X → ℤ) (u v : X × X) := H u.1 v.2 * H v.1 u.2

theorem square_had (h : Design.Hadamard H) : Hadamard (square H) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ _ => mul_comm _ _
  · intro u v
    unfold square
    rcases h.sign u.1 v.2 with e | e <;> rcases h.sign v.1 u.2 with f | f <;>
      rw [e,f] <;> unfold Sign <;> decide
  · intro u v ne
    have eq : dot (square H) u v =
        dot H u.1 v.1 * ∑ i, H i u.2 * H i v.2 := by
      change dot (square H) u v = (∑ x, H u.1 x * H v.1 x) * ∑ i, H i u.2 * H i v.2
      rw [← Design.product (v := H) u v]
      simp [dot, square, Design.block]
    rw [eq]
    by_cases e : u.1 = v.1
    · rw [Design.columns h u.2 v.2 (fun eq => ne (Prod.ext e eq)), mul_zero]
    · rw [h.ortho u.1 v.1 e, zero_mul]

theorem from_square (k : ℕ) (h : Design.Hadamard H) {n : ℕ}
    (size : 2^(k+1) * Fintype.card X ^ 2 = n + 1) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  have pos : 0 < Fintype.card X := by
    by_contra! e
    rw [show Fintype.card X = 0 by omega] at size
    simp at size
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  apply dyadic k (square_had h) (a := (x,x)) (b := (x,x)) _ _ hn he
  · intro i
    have one (z : ℤ) (s : Sign z) : z*z = 1 := by
      rcases s with rfl | rfl <;> decide
    have s := (square_had h).sign i (x,x)
    rw [one _ s]
    exact one _ (h.sign _ _)
  · rwa [Fintype.card_prod, ← pow_two]

theorem paley_square (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4=3)
    {n : ℕ} (size : 2^(k+1) * (p^e + 1)^2 = n + 1) (hn : 3 ≤ n) (hne : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  exact from_square k (Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq))
    (by rwa [Fintype.card_option, card]) hn hne

end Book.MarkedHadamard

namespace Book

theorem value_573_575 : IsBookRamsey 573 575 2297 :=
  MarkedHadamard.paley_square (n := 575) 11 1 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem value_2045_2047 : IsBookRamsey 2045 2047 8185 :=
  MarkedHadamard.paley_square (n := 2047) 31 1 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem value_3197_3199 : IsBookRamsey 3197 3199 12793 :=
  MarkedHadamard.paley_square (n := 3199) 19 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end Book

/-! ## MarkedCompletion -/

/-!
# Recovering the two deleted positions

For a symmetric sign matrix of order 2 modulo 4 with row sums one
plus its diagonal, nonpositive off-diagonal products determine every
row product. Consequently one can add two rows and columns to recover
a marked symmetric Hadamard matrix.
-/

namespace Book.MarkedHadamard
open Finset Barrier

variable {T : Type} [Fintype T] {C : T → T → ℤ}

def trace (C : T → T → ℤ) : ℤ := ∑ i, C i i

section Counting
variable [DecidableEq T]

private def defect (C : T → T → ℤ) (i j : T) : ℤ :=
  dot C i j + 1 + C i i * C j j - (if i = j then (Fintype.card T : ℤ) + 2 else 0)

private theorem bound (h : Board.Tile C) (size : Fintype.card T % 4 = 2) (i j : T) :
    defect C i j ≤ 0 := by
  unfold defect
  by_cases e : i = j
  · subst j
    have sq (k : T) : C i k * C i k = 1 := by
      rcases h.sign i k with a | a <;> rw [a] <;> decide
    simp [dot, sq]
    omega
  rw [ite_eq_right e, sub_zero]
  have hp := h.bound i j e
  have hm : dot C i j % 4 = (row C i + row C j - Fintype.card T) % 4 := by
    have eq := mod_sum 4 (fun k => C i k * C j k) (fun k => C i k + C j k - 1) (by
      intro k
      rcases h.sign i k with a | a <;> rcases h.sign j k with b | b <;>
        rw [a,b] <;> decide)
    simpa [dot, row, sum_add_distrib, sum_sub_distrib] using eq
  rw [h.rows, h.rows] at hm
  rcases h.sign i i with a | a <;> rcases h.sign j j with b | b <;>
    rw [a,b] at hm ⊢ <;> omega

private theorem total (h : Board.Tile C) :
    (∑ i, ∑ j, defect C i j) = trace C * trace C + 2 * trace C := by
  have sq (i : T) : row C i * row C i = 2 + 2 * C i i := by
    rw [h.rows]
    rcases h.sign i i with a | a <;> rw [a] <;> decide
  simp only [defect, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
    sum_dot C h.symm, sq, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  unfold trace
  ring

private theorem saturated (h : Board.Tile C) (size : Fintype.card T % 4 = 2) :
    (trace C = 0 ∨ trace C = -2) ∧ ∀ i j, defect C i j = 0 := by
  have upper (i : T) (_ : i ∈ univ) : (∑ j, defect C i j) ≤ 0 :=
    sum_nonpos fun j _ => bound h size i j
  have tot := sum_nonpos upper
  rw [total h] at tot
  have even : trace C % 2 = 0 := by
    have eq := mod_sum 2 (fun i => C i i) (fun _ => 1) (by
      intro i
      rcases h.sign i i with a | a <;> omega)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at eq
    unfold trace
    omega
  have opts : trace C = 0 ∨ trace C = -2 := by
    have lo : -2 ≤ trace C := by
      by_contra! e
      nlinarith
    have hi : trace C ≤ 0 := by nlinarith
    omega
  have zero : (∑ i, ∑ j, defect C i j) = 0 := by
    rw [total h]
    rcases opts with ht | ht <;> rw [ht] <;> decide
  refine ⟨opts,fun i j => ?_⟩
  have hr := (sum_eq_zero_iff_of_nonpos upper).mp zero i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonpos (fun k _ => bound h size i k)).mp hr j (mem_univ j)

theorem gram_exact (h : Board.Tile C) (size : Fintype.card T % 4 = 2) (i j : T) :
    dot C i j = (if i = j then (Fintype.card T : ℤ) + 2 else 0) - 1 - C i i * C j j := by
  have hh := (saturated h size).2 i j
  unfold defect at hh
  omega

end Counting

theorem trace_options (h : Board.Tile C) (size : Fintype.card T % 4 = 2) :
    trace C = 0 ∨ trace C = -2 := by
  classical
  exact (saturated h size).1

private theorem weighted (h : Board.Tile C) (size : Fintype.card T % 4 = 2) (i : T) :
    (∑ j, C i j * C j j) = 1 - (trace C + 1) * C i i := by
  classical
  have rhs : (∑ j, dot C i j) = 2 - C i i * trace C := by
    simp only [gram_exact h size, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ,
      ↓reduceIte, sum_const, nsmul_eq_mul, card_univ, trace]
    ring
  have lhs : (∑ j, dot C i j) = row C i + ∑ j, C i j * C j j := by
    unfold dot
    rw [sum_comm]
    unfold row
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    have eq : (∑ j, C j k) = row C k := sum_congr rfl fun j _ => h.symm j k
    rw [eq, h.rows]
    ring
  rw [h.rows] at lhs
  linarith

def complete (C : T → T → ℤ) : Index T → Index T → ℤ
  | none, none => -1
  | none, some none => -1
  | some none, none => -1
  | some none, some none => trace C + 1
  | none, some (some _) => 1
  | some (some _), none => 1
  | some none, some (some j) => C j j
  | some (some i), some none => C i i
  | some (some i), some (some j) => C i j

theorem complete_marked (h : Board.Tile C) (size : Fintype.card T % 4 = 2) :
    Marked (complete C) := by
  classical
  have s : Sign (trace C + 1) := by
    rcases trace_options h size with e | e <;> rw [e] <;> unfold Sign <;> decide
  refine ⟨⟨⟨?_,?_⟩,?_⟩,rfl,rfl,?_⟩
  · rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp only [complete]
    exact h.symm i j
  · rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp only [complete] <;>
      first | exact s | exact h.sign _ _ | exact Or.inr rfl | exact Or.inl rfl
  · rintro (_ | (_ | i)) (_ | (_ | j)) ne <;> try contradiction
    all_goals unfold dot; rw [Fintype.sum_option,Fintype.sum_option]
    · simp [complete, trace]
    · simpa [complete, row] using (show (-1 : ℤ) + (-C j j + row C j) = 0 by
        rw [h.rows]; ring)
    · simp [complete, trace]
    · simp only [complete, mul_one]
      simp_rw [mul_comm (C _ _) (C j _)]
      rw [weighted h size j]
      ring
    · simp only [complete, mul_one, mul_neg_one]
      change -1 + (-C i i + row C i) = 0
      rw [h.rows]
      ring
    · simp only [complete]
      rw [weighted h size i]
      ring
    · have e : i ≠ j := fun eq => ne (by rw [eq])
      change 1*1 + (C i i*C j j + dot C i j) = 0
      rw [gram_exact h size, ite_eq_right e]
      ring
  · intro i
    simp [old, complete]

theorem complete_core (C : T → T → ℤ) : core (complete C) = C := by
  funext i j
  simp [core, old, complete]

theorem tile_iff (size : Fintype.card T % 4 = 2) :
    Board.Tile C ↔ ∃ H : Index T → Index T → ℤ, Marked H ∧ core H = C := by
  constructor
  · exact fun h => ⟨complete C, complete_marked h size, complete_core C⟩
  · rintro ⟨H,h,rfl⟩
    exact tile h

end Book.MarkedHadamard

/-! ## MarkedPaley -/

/-!
# Products of reflected Paley matrices

When the field has order 7 modulo 8 the reflected Paley matrix has a
column equal to the diagonal and a column of ones. Both properties are
preserved by tensor products. To compute the quadratic character of two
we count solutions of x² + y² = 2 modulo eight.
-/

namespace Book.MarkedHadamard
open Finset Barrier

section Two

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Pair the nonexceptional summands indexed by x and −x. -/
private theorem pair_mod (f : F → ℤ) (even : ∀ x, f (-x) = f x)
    (fixed : ∀ x, -x = x → f x = 0) (four : ∀ x, f x % 4 = 0) :
    (∑ x, f x) % 8 = 0 := by
  let e := Fintype.equivFin F
  let g (x : F) := if e x < e (-x) then f x else 0
  have split (x : F) : f x = g x + g (-x) := by
    rcases lt_trichotomy (e x) (e (-x)) with l | h | r
    · simp only [g,neg_neg,ite_eq_left l,ite_eq_right (not_lt_of_ge l.le),add_zero]
    · have eq := (e.injective h).symm
      simp [g,eq,fixed x eq]
    · simp only [g,neg_neg,ite_eq_left r,ite_eq_right (not_lt_of_ge r.le),zero_add,even]
  have m : (∑ x, g x) % 4 = 0 := by
    have t := mod_sum 4 g (fun _ => 0) (by
      intro x
      unfold g
      split
      · exact four _
      · rfl)
    simpa using t
  have h : (∑ x, f x) = (∑ x, g x) + ∑ x, g x := by
    simp_rw [split, sum_add_distrib]
    exact congrArg ((∑ x, g x) + ·) (Equiv.sum_comp (Equiv.neg F) g)
  omega

theorem char_two (hq : Fintype.card F % 8 = 7) : quadraticChar F 2 = 1 := by
  have hc : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  have hn : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    omega
  have ne : (1 : F) ≠ -1 := by
    intro e
    rw [← e, map_one] at hn
    contradiction
  have two : (2 : F) ≠ 0 := by
    intro h
    exact ne (eq_neg_of_add_eq_zero_left (by rw [← one_add_one_eq_two] at h; exact h))
  let c := quadraticChar F
  have m : (∑ x : F, c (1+x) * c (1-x)) = 1 := by
    have d := paley_dot (F := F) hc (-1) 1 ne.symm
    unfold dot paley at d
    have f (x : F) : quadraticChar F (-1-x) = -c (1+x) := by
      rw [show -1-x = (-1 : F)*(1+x) by ring,map_mul,hn,neg_one_mul]
    simp_rw [f, neg_mul, sum_neg_distrib] at d
    exact neg_injective d
  have left : (∑ x : F, c (1+x)) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft (1 : F)) c).trans (quadraticChar_sum_zero hc)
  have right : (∑ x : F, c (1-x)) = 0 :=
    (Equiv.sum_comp (Equiv.subLeft (1 : F)) c).trans (quadraticChar_sum_zero hc)
  let t (x : F) := (1+c (1+x))*(1+c (1-x))
  have total : (∑ x, t x) = (Fintype.card F : ℤ) + 1 := by
    have eq (x : F) : t x = 1 + c (1+x) + c (1-x) + c (1+x)*c (1-x) := by
      unfold t
      ring
    simp [eq, sum_add_distrib,left,right,m]
  let a := 1 + c 2
  let rest (x : F) := t x - (if x = 0 then 4 else 0) -
    (if x = 1 then a else 0) - (if x = -1 then a else 0)
  have zero : rest 0 = 0 := by norm_num [rest,t,c]
  have even (x : F) : rest (-x) = rest x := by
    have eq : t (-x) = t x := by
      simp [t, sub_eq_add_neg, mul_comm]
    simp only [rest,eq,neg_eq_iff_eq_neg,neg_neg,neg_zero]
    ring
  have mod8 : (∑ x, rest x) % 8 = 0 := by
    apply pair_mod rest even
    · intro x hx
      by_cases h : x = 0
      · exact h.symm ▸ zero
      exact (ne (mul_right_cancel₀ h (by rw [one_mul, neg_one_mul,hx]))).elim
    · intro x
      by_cases h0 : x = 0
      · rw [h0,zero]; decide
      by_cases h1 : x = 1
      · rw [h1]
        simp [rest, t, ne, c, a, one_add_one_eq_two]
      by_cases hm : x = -1
      · rw [hm,even]
        simp [rest,t,ne,c,a,one_add_one_eq_two]
      have p : 1+x ≠ 0 := by
        intro e
        exact hm (eq_neg_of_add_eq_zero_right e)
      have q : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      simp only [rest,h0,h1,hm,↓reduceIte,sub_zero,t,c]
      rcases quadraticChar_dichotomy p with u | u <;>
        rcases quadraticChar_dichotomy q with v | v <;> rw [u,v] <;> decide
  simp only [rest,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,total] at mod8
  unfold a c at mod8
  rcases quadraticChar_dichotomy two with z | z <;> omega

end Two

section Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def reflection (x y : Option F) : ℤ :=
  Design.paleyH x (Option.map Neg.neg y)

theorem reflected_had (hq : Fintype.card F % 4 = 3) :
    Hadamard (reflection (F := F)) := by
  have h := Design.paley_hadamard (F := F) hq
  refine ⟨⟨?_,fun _ _ => h.sign _ _⟩,?_⟩
  · rintro (_ | x) (_ | y) <;> try rfl
    simp only [reflection,Option.map_some,Design.paleyH,paley,sub_neg_eq_add]
    have eq : x = -y ↔ y = -x := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
    simp only [add_comm x y,eq]
  · intro i j ij
    let e := Equiv.optionCongr (Equiv.neg F)
    exact (e.sum_comp (fun z => Design.paleyH i z * Design.paleyH j z)).trans (h.ortho i j ij)

theorem reflected_mark (hq : Fintype.card F % 8 = 7) (x : Option F) :
    reflection x x = reflection x none * reflection x (some 0) := by
  cases x with
  | none => rfl
  | some x =>
    have ne : (2 : F) ≠ 0 := by
      intro h
      have t := char_two hq
      rw [h] at t
      simp at t
    have eq : (x = -x) ↔ x = 0 := by
      rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right ne]
    simp only [reflection, Option.map_some, Option.map_none, Design.paleyH, paley, eq,
      neg_zero,sub_zero,sub_neg_eq_add,← two_mul,map_mul,char_two hq,one_mul]

end Paley
end Book.MarkedHadamard

/-! ## MarkedProduct -/

/-!
# Multiplication of marked orders

The marking holds everywhere for the orders in FullOrder. Besides
doubling and multiplying marked orders, we can multiply any one of
them by the square of an ordinary Hadamard order.
-/

namespace Book.MarkedHadamard
open Finset Barrier

def FullOrder (r : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (H : X → X → ℤ) (a b : X),
    Fintype.card X = r ∧ Hadamard H ∧ a ≠ b ∧ ∀ i, H i i = H i a * H i b

variable {r s : ℕ}

theorem FullOrder.exact_value (f : FullOrder r) {n : ℕ}
    (card : r = n + 1) (hn : 3 ≤ n) (he : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  obtain ⟨X,fX,H,a,b,hc,h,ne,mark⟩ := f
  exact from_positions h ne (s := 1) (Or.inr rfl) (fun i _ _ => by rw [one_mul, mark])
    (hc.trans card) hn he

theorem FullOrder.tensor (f : FullOrder r) {Y : Type} [Fintype Y]
    {K : Y → Y → ℤ} (g : Hadamard K) {p q : Y}
    (rule : ∀ j, K j j = K j p * K j q)
    (size : Fintype.card Y = s) : FullOrder (r*s) := by
  obtain ⟨X,fX,H,a,b,hc,h,ne,mark⟩ := f
  let M (u v : X × Y) := H u.1 v.1 * K u.2 v.2
  refine ⟨X × Y,inferInstance,M,(a,p),(b,q),?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,hc,size]
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro i j
      exact congrArg₂ (· * ·) (h.symm _ _) (g.symm _ _)
    · intro i j
      unfold M
      rcases h.sign i.1 j.1 with e | e <;> rcases g.sign i.2 j.2 with d | d <;>
        rw [e,d] <;> unfold Sign <;> decide
    · intro i j ij
      have eq : dot M i j = dot H i.1 j.1 * dot K i.2 j.2 := by
        unfold dot
        rw [Fintype.sum_prod_type,sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        unfold M
        ring
      rw [eq]
      by_cases e : i.1 = j.1
      · rw [g.orth _ _ (fun d => ij (Prod.ext e d)), mul_zero]
      · rw [h.orth _ _ e,zero_mul]
  · exact fun e => ne (congrArg Prod.fst e)
  · intro i
    simp only [M,mark,rule]
    ring

theorem FullOrder.mul (f : FullOrder r) (g : FullOrder s) : FullOrder (r*s) := by
  obtain ⟨Y,fY,K,p,q,hc,h,_,mark⟩ := g
  exact f.tensor h mark hc

theorem FullOrder.hadamard_square (f : FullOrder r) {Y : Type} [Fintype Y]
    {K : Y → Y → ℤ} (h : Design.Hadamard K) (pos : 0 < Fintype.card Y) :
    FullOrder (r * Fintype.card Y ^ 2) := by
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp pos
  apply f.tensor (square_had h) (p := (y,y)) (q := (y,y))
  · intro i
    have sq (z : ℤ) (s : Sign z) : z*z = 1 := by
      rcases s with rfl | rfl <;> decide
    rw [sq _ ((square_had h).sign i (y,y))]
    exact sq _ (h.sign _ _)
  · rw [Fintype.card_prod,pow_two]

theorem two_full : FullOrder 2 := by
  let H (i j : Bool) : ℤ := if i && j then -1 else 1
  refine ⟨Bool,inferInstance,H,false,true,Fintype.card_bool,?_,by decide,?_⟩
  · refine ⟨⟨?_,?_⟩,?_⟩
    · decide +kernel
    · unfold Sign; decide +kernel
    · decide +kernel
  · decide +kernel

theorem FullOrder.dyadic (f : FullOrder r) (k : ℕ) : FullOrder (2^k*r) := by
  induction k with
  | zero => simpa using f
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact two_full.mul ih

theorem FullOrder.pow (f : FullOrder r) (k : ℕ) : FullOrder (r^(k+1)) := by
  induction k with
  | zero => simpa using f
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul f

theorem full_paley (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 8 = 7) :
    FullOrder (p^e+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  refine ⟨Option (GaloisField p e),inferInstance,reflection,none,some 0,?_,?_,?_,?_⟩
  · rw [Fintype.card_option,card]
  · exact reflected_had (by rw [card]; omega)
  · simp
  · exact reflected_mark (by rw [card]; exact hq)

theorem dyadic_paley (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 8 = 7)
    {n : ℕ} (size : 2^k * (p^e+1) = n + 1) (hn : 3 ≤ n) (hne : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) :=
  ((full_paley p e hp he hq).dyadic k).exact_value size hn hne

end Book.MarkedHadamard

namespace Book

set_option maxRecDepth 6000

theorem value_413_415 : IsBookRamsey 413 415 1657 :=
  MarkedHadamard.dyadic_paley (n := 415) 103 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_637_639 : IsBookRamsey 637 639 2553 :=
  MarkedHadamard.dyadic_paley (n := 639) 79 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_669_671 : IsBookRamsey 669 671 2681 :=
  MarkedHadamard.dyadic_paley (n := 671) 167 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_893_895 : IsBookRamsey 893 895 3577 :=
  MarkedHadamard.dyadic_paley (n := 895) 223 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_1917_1919 : IsBookRamsey 1917 1919 7673 :=
  ((MarkedHadamard.full_paley 23 1 (by decide) (by decide) (by decide)).mul
    (MarkedHadamard.full_paley 79 1 (by decide) (by decide) (by decide))).exact_value
      (n := 1919) (by decide) (by decide) (by decide)

end Book
