import BookRamsey

/-! ## TwinNext -/

/-!
For q ≡ 3 modulo 4 a prime power, use the eight-layer construction with four
extra vertices. The ordinary and bipartite Ramsey parameters then agree
whenever 8q+5 fails the sum of two squares condition.
-/

namespace Book
namespace KTwo

theorem twin_next (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hr : p^e%4 = 3)
    (bad : ¬ ∃ a b : ℕ, 8*p^e+5 = a^2+b^2) :
    IsRamsey (2*p^e+2) (8*p^e+5) ∧ Bip.IsRamsey (2*p^e+2) (8*p^e+5) := by
  have lift := KLift.skew_next p e hp he hr
  rw [show 8*p^e+5 = 4*(2*p^e+1)+1 by omega] at bad ⊢
  exact ⟨lift.nonsquare (by omega) bad, lift.bip (by omega)⟩

/-- In particular, this holds for every exponent 1 mod 110 at p = 31. -/
theorem powers_thirty_one (j : ℕ) :
    let q := 31^(110*j+1)
    j < 2*q+2 ∧ IsRamsey (2*q+2) (8*q+5) ∧ Bip.IsRamsey (2*q+2) (8*q+5) := by
  have h : 31^(110*j+1)%484 = 31 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show (31:ℕ)^110%484=1 by decide,one_pow]
    rfl
  have large : j < 31^(110*j+1) :=
    lt_of_le_of_lt (by omega : j ≤ 110*j+1) (Nat.lt_pow_self (by decide : 1 < 31))
  dsimp only
  refine ⟨by omega, twin_next 31 _ (by decide) (by omega) (by omega) ?_⟩
  exact not_two_squares (p := 11) (by decide) (by decide) (by omega) (by norm_num; omega)

theorem value_64 : IsRamsey 64 253 := (powers_thirty_one 0).2.1

end KTwo
end Book

/-! ## TwinQuartic -/

/-!
# Eight by eight blocks for twin field orders

For a quartic character value a, the two coordinates give the signs
on one part of M a. Its square character supplies the remaining signs.
The finite identities below are the only block calculations used by
the construction. The involution on the columns pairs i with i xor 3.
-/

namespace Book.TwinQuartic

open Finset Quartic Fin.CommRing
open Eight (entry)

abbrev L := Fin 8
abbrev Block := L → L → ℤ

def C : Block := entry 0x7ed4b2e78edbbd17

def M (a : U) : Block :=
  if a = 0 then fun _ _ => 0
  else entry (if a = 1 then 0xb28118d4428e1724
    else if a = 2 then 0xdd78e1bbb41188d2
    else if a = 3 then 0x441e87222d77ee4b
    else 0x2be77e4ddbe871bd)

def prod (A B : Block) (i j : L) : ℤ := ∑ k, A i k * B j k

def diag (i j : L) : ℤ := if i = j then 1 else 0

def mate (i j : L) : ℤ := if i.val ^^^ 3 = j.val then 1 else 0

theorem C_symm : ∀ i j, C i j = C j i := by decide +kernel
theorem C_sign : ∀ i j, Sign (C i j) := by unfold Sign; decide +kernel
theorem C_row : ∀ i, row C i = 2 - 2 * C i i := by decide +kernel

theorem M_zero (i j : L) : M 0 i j = 0 := by rfl

theorem M_sign (a : U) (ha : a ≠ 0) (i j : L) : Sign (M a i j) := by
  rw [M, ite_eq_right ha]
  unfold entry Sign
  split <;> simp

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem M_skew : ∀ a i j, M (-a) i j = -M a j i := by decide +kernel

theorem M_expand : ∀ a i j,
    4 * M a i j = (2 * R a + Q a) * M 1 i j + (2 * I a - Q a) * M 2 i j +
      (-2 * I a - Q a) * M 3 i j + (-2 * R a + Q a) * M 4 i j := by
  decide +kernel

theorem C_orth : ∀ i j, prod C C i j = 8 * diag i j := by decide +kernel

theorem C_mixed : ∀ a i j, prod (M a) C i j = prod C (M (-a)) i j := by
  decide +kernel

set_option maxHeartbeats 18000000 in
/-- Pairing z with x+y-z removes all mixed terms. -/
theorem M_paired : ∀ a b i j,
    prod (M a) (M b) i j + prod (M (-b)) (M (-a)) i j =
      8 * ((diag i j + mate i j) * W a b + (diag i j - mate i j) * (Q a * Q b)) := by
  decide +kernel

end Book.TwinQuartic

/-! ## TwinCharacter -/

/-!
# Odd quartic characters

The construction uses the five integer symbols from Book.QBase.
The exponent (q-1)/4 is odd for q congruent to five modulo eight.
As in Book.QField, a nonsquare supplies the root of minus one.
The correlation argument of Book.QVertical is independent of parity.
-/

namespace Book.TwinQuartic
open Finset Quartic Fin.CommRing

variable {F : Type} [Field F]

structure OddChar (c : F → U) : Prop where
  zero : c 0 = 0
  one : c 1 = 1
  nz : ∀ x, x ≠ 0 → c x ≠ 0
  mul : ∀ x y, c (x*y) = c x * c y
  neg : ∀ x, c (-x) = -c x
  gen : ∃ j, c j = 2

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

/-- Existence over any finite field of order congruent to five modulo eight. -/
theorem odd_exists_field (F : Type) [Field F] [Fintype F] (hp : Fintype.card F % 8 = 5) :
    ∃ c : F → U, OddChar c ∧ ∃ i : F, i*i = -1 := by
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
  have he : Odd k := ⟨Fintype.card F / 8, by unfold k; omega⟩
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
    rw [hc, he.neg_pow, ← hc x]
    rw [show -c x = 4 * c x from by rw [show (4 : U) = -1 by decide, neg_one_mul],
      root_mul hi]
    change -rootValue i (c x) = (-1 : F) * rootValue i (c x)
    rw [neg_one_mul]
  · exact ⟨j, inj (hc j)⟩

variable [Fintype F] {c : F → U}

theorem OddChar.sums (h : OddChar c) :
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
theorem OddChar.at_zero (h : OddChar c) (t : F) :
    D (c t) = if t = 0 then (1 : ℤ) else 0 := by
  by_cases ht : t = 0
  · simp [ht, h.zero, D]
  · simp [ht, D, h.nz t ht]

theorem OddChar.sumD (h : OddChar c) : ∑ x, D (c x) = 1 := by
  simp [h.at_zero]

/-- A common proof for real-part and quadratic autocorrelation.
For t nonzero, x ↦ 1 + t/x is a permutation with 0 mapped to 1. -/
private theorem sum_auto (h : OddChar c) (f : U → U → ℤ) (g : U → ℤ)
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

theorem OddChar.sumW (h : OddChar c) (t : F) :
    (∑ x, W (c x) (c (x+t))) = (Fintype.card F : ℤ) * D (c t) - 1 :=
  sum_auto h W R (by decide +kernel) (by decide) diagW divW h.sums.1 t

theorem OddChar.sumQQ (h : OddChar c) (t : F) :
    (∑ x, Q (c x) * Q (c (x+t))) = (Fintype.card F : ℤ) * D (c t) - 1 :=
  sum_auto h (fun a b => Q a * Q b) Q (by decide +kernel) (by decide)
    diagQ divQ h.sums.2.2 t

end Book.TwinQuartic

/-! ## TwinKernel -/

/-! # Correlations of the odd quartic blocks and the skew first factor -/

namespace Book.TwinQuartic
open Finset Quartic Fin.CommRing

def delta {T : Type} [DecidableEq T] (x y : T) : ℤ := if x = y then 1 else 0

section QuarticKernel

variable {F : Type} [Field F] [Fintype F] {c : F → U}

theorem OddChar.M_sum (h : OddChar c) (i j : L) : (∑ t, M (c t) i j) = 0 := by
  have eq : 4 * (∑ t, M (c t) i j) = 0 := by
    rw [mul_sum]
    simp only [M_expand, sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum,
      h.sums.1, h.sums.2.1, h.sums.2.2]
    ring
  omega

theorem OddChar.M_row (h : OddChar c) (y : F) (i j : L) :
    (∑ z, M (c (y-z)) i j) = 0 :=
  ((Equiv.subLeft y).sum_comp (fun t => M (c t) i j)).trans (h.M_sum i j)

theorem OddChar.mixed_row (h : OddChar c) (y : F) (i j : L) :
    (∑ z, prod (M (c (y-z))) C i j) = 0 := by
  unfold prod
  rw [sum_comm]
  simp_rw [← sum_mul, h.M_row, zero_mul]
  simp

variable [DecidableEq F]

theorem OddChar.M_shift (h : OddChar c) (t : F) (i j : L) :
    (∑ w, prod (M (c w)) (M (c (w+t))) i j) =
      8 * ((Fintype.card F : ℤ) * D (c t) - 1) * diag i j := by
  let r := fun w => prod (M (c w)) (M (c (w+t))) i j
  have pair (w : F) : r w + r (-t-w) =
      8 * ((diag i j + mate i j) * W (c w) (c (w+t)) +
           (diag i j - mate i j) * (Q (c w) * Q (c (w+t)))) := by
    unfold r
    rw [show -t-w = -(w+t) by ring, show -(w+t)+t = -w by ring, h.neg, h.neg]
    exact M_paired _ _ _ _
  have eq := sum_congr (s₁ := (univ : Finset F)) rfl (fun w _ => pair w)
  have rev : (∑ w, r (-t-w)) = ∑ w, r w := (Equiv.subLeft (-t)).sum_comp r
  rw [sum_add_distrib, rev, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
      h.sumW t, h.sumQQ t] at eq
  change (∑ w, r w) = _
  linarith

theorem OddChar.M_corr (h : OddChar c) (y v : F) (i j : L) :
    (∑ z, prod (M (c (y-z))) (M (c (v-z))) i j) =
      8 * ((Fintype.card F : ℤ) * delta y v - 1) * diag i j := by
  have eq (z : F) : v-z = y-z + (v-y) := by ring
  have a := (Equiv.subLeft y).sum_comp
    (fun w => prod (M (c w)) (M (c (w+(v-y)))) i j)
  refine Eq.trans ?_ (a.trans ?_)
  · apply sum_congr rfl
    intro z _
    change _ = prod (M (c (y-z))) (M (c (y-z + (v-y)))) i j
    rw [eq z]
  simp only [h.M_shift, h.at_zero, sub_eq_zero, eq_comm (a := v) (b := y), delta]

end QuarticKernel

section First

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A doubly regular tournament in sign form suffices for the first factor. -/
structure SkewInput (A : X → X → ℤ) : Prop where
  zero : ∀ x, A x x = 0
  sign : ∀ x u, x ≠ u → Sign (A x u)
  skew : ∀ x u, A x u = -A u x
  sum : ∀ x, (∑ w, A x w) = 0
  gram : ∀ x u, (∑ w, A x w * A u w) = (Fintype.card X : ℤ) * delta x u - 1

theorem paley_input [Field X] (hp : Fintype.card X % 4 = 3) :
    SkewInput (paley (F := X)) := by
  have hX : ringChar X ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  have neg : quadraticChar X (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    omega
  have hs (x u : X) (h : x ≠ u) : Sign (paley x u) :=
    (quadraticChar_dichotomy (sub_ne_zero.mpr h)).symm
  refine ⟨by simp [paley], hs, ?_, ?_, ?_⟩
  · intro x u
    rw [paley, paley, show x-u = (-1 : X)*(u-x) by ring, map_mul, neg, neg_one_mul]
  · intro x
    exact ((Equiv.subLeft x).sum_comp (quadraticChar X)).trans (quadraticChar_sum_zero hX)
  · intro x u
    by_cases hx : x = u
    · subst u
      have term (w : X) : paley x w * paley x w = 1 - delta x w := by
        by_cases e : x = w
        · simp [e, paley, delta]
        rcases hs _ _ e with s | s <;> simp [s, delta, e]
      simp [term, delta, sum_sub_distrib]
    · simpa [delta, hx, dot] using paley_dot hX x u hx

end First
end Book.TwinQuartic

/-! ## TwinAxes -/

/-!
# The two coordinate axes

For vertices (x,y) and (u,v), the scalar correction on the axes is
T = [x=u] - [y=v] - [x=u][y=v]. Away from the axes a skew matrix
on the first factor multiplies an odd quartic block on the second.
-/

namespace Book.TwinQuartic
open Finset Quartic

variable {X F : Type} [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F]

def T (x u : X) (y v : F) : ℤ := delta x u - delta y v - delta x u * delta y v

private theorem sum_delta (x : X) : (∑ w, delta x w) = 1 := by simp [delta]

private theorem sum_delta2 (x u : X) : (∑ w, delta x w * delta u w) = delta x u := by
  simp [delta]

private theorem sum_pick (x : X) (g : X → ℤ) : (∑ w, delta x w * g w) = g x := by
  simp [delta]

private theorem sum_pick' (x : X) (g : X → ℤ) : (∑ w, g w * delta x w) = g x := by
  simp [delta]

theorem T_sum (x : X) (y : F) :
    (∑ w, ∑ z, T x w y z) = (Fintype.card F : ℤ) - Fintype.card X - 1 := by
  simp only [T, sum_sub_distrib, ← mul_sum, sum_delta, sum_const, card_univ, nsmul_eq_mul,
    mul_one]

theorem T_gram (x u : X) (y v : F) :
    (∑ w, ∑ z, T x w y z * T u w v z) =
      ((Fintype.card F : ℤ) - 2) * delta x u +
      ((Fintype.card X : ℤ) + 2) * delta y v + delta x u * delta y v - 2 := by
  have term (w : X) (z : F) :
      T x w y z * T u w v z =
      delta x w * delta u w + delta y z * delta v z +
      (delta x w * delta u w) * (delta y z * delta v z)
      - delta x w * delta v z - delta u w * delta y z
      - (delta x w * delta u w) * delta y z - (delta x w * delta u w) * delta v z
      + delta x w * (delta y z * delta v z) + delta u w * (delta y z * delta v z) := by
    unfold T
    ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_delta2,
    sum_delta, sum_const, card_univ, nsmul_eq_mul, mul_one]
  by_cases e : x = u <;> by_cases f : y = v <;> simp [delta, e, f] <;> ring

theorem T_cross {A : X → X → ℤ} (h : SkewInput A)
    (x u : X) (v : F) (g : F → ℤ) (hg : (∑ z, g z) = 0) :
    (∑ w, ∑ z, A x w * T u w v z * g z) = -A x u * g v := by
  have term (w : X) :
      (∑ z, A x w * T u w v z * g z) = A x w * (-g v) - A x w * delta u w * g v := by
    simp only [T, mul_sub, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hg, sum_pick]
    ring
  simp only [term, sum_sub_distrib, ← sum_mul, h.sum, sum_pick']
  ring

theorem prod_linear (B D : Block) (a b d e : ℤ) (i j : L) :
    (∑ k, (a * B i k + b * C i k) * (d * D j k + e * C j k)) =
      (a*d)*prod B D i j + (a*e)*prod B C i j +
      (d*b)*prod D C j i + (b*e)*prod C C i j := by
  unfold prod
  simp_rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

end Book.TwinQuartic

/-! ## TwinBook -/

/-!
# A twin-order construction for books two pages apart

Let X support a doubly regular tournament, and let F support an odd
quartic character. If |F| = |X| + 2, the array below has row products

  8 ((|X||F| + 1) [x = u] [y = v] - 1) [i = j].

The two signs on the diagonal give row sums zero and four.
-/

namespace Book.TwinQuartic
open Finset Quartic

variable {X F : Type} [Fintype X] [Field F] [Fintype F] [DecidableEq X] [DecidableEq F]

def mat (A : X → X → ℤ) (c : F → U) (a b : X × F × L) : ℤ :=
  A a.1 b.1 * M (c (a.2.1-b.2.1)) a.2.2 b.2.2 +
    T a.1 b.1 a.2.1 b.2.1 * C a.2.2 b.2.2

variable {A : X → X → ℤ} {c : F → U}

private theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

private theorem sign_neg {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> unfold Sign <;> decide

omit [Fintype F] in
theorem valid (h : SkewInput A) (g : OddChar c) : Valid (mat A c) := by
  constructor
  · rintro ⟨x,y,i⟩ ⟨u,v,j⟩
    have ht : T x u y v = T u x v y := by
      simp only [T, delta, eq_comm (a := x) (b := u), eq_comm (a := y) (b := v)]
    simp only [mat, ht, C_symm i j, h.skew x u, show y-v = -(v-y) by ring,
      g.neg, M_skew, neg_mul_neg]
  · rintro ⟨x,y,i⟩ ⟨u,v,j⟩ _
    by_cases a : x = u
    · subst u
      by_cases b : y = v
      · simpa [mat, T, delta, b, h.zero] using sign_neg (C_sign i j)
      · simpa [mat, T, delta, b, h.zero] using C_sign i j
    by_cases b : y = v
    · subst v
      simpa [mat, T, delta, a, g.zero, M_zero] using sign_neg (C_sign i j)
    simpa [mat, T, delta, a, b] using
      sign_mul (h.sign x u a) (M_sign _ (g.nz _ (sub_ne_zero.mpr b)) i j)

theorem rows (h : SkewInput A) (c : F → U)
    (twin : Fintype.card F = Fintype.card X + 2) (a : X × F × L) :
    row (mat A c) a = 2 + 2 * mat A c a a := by
  rcases a with ⟨x,y,i⟩
  have ct : (Fintype.card F : ℤ) = Fintype.card X + 2 := by omega
  unfold row
  simp only [mat, Fintype.sum_prod_type, sum_add_distrib, ← mul_sum]
  rw [← sum_mul, h.sum, zero_mul, zero_add]
  simp only [← sum_mul, T_sum, ct, h.zero, zero_mul, zero_add]
  have hr := C_row i
  unfold row at hr
  rw [hr]
  simp only [T, delta, ↓reduceIte]
  ring

omit [Fintype F] [DecidableEq F] in
private theorem mixed (g : OddChar c) (y v : F) (i j : L) :
    prod (M (c (y-v))) C i j = prod (M (c (v-y))) C j i := by
  rw [C_mixed, show v-y = -(y-v) by ring, g.neg]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

set_option maxHeartbeats 1600000 in
theorem gram (h : SkewInput A) (g : OddChar c)
    (twin : Fintype.card F = Fintype.card X + 2) (x u : X) (y v : F) (i j : L) :
    dot (mat A c) (x,y,i) (u,v,j) =
    8 * ((((Fintype.card X : ℤ) * Fintype.card F + 1) * delta x u * delta y v) - 1) *
      diag i j := by
  have ct : (Fintype.card F : ℤ) = Fintype.card X + 2 := by omega
  have aa : (∑ w, ∑ z, (A x w * A u w) *
      prod (M (c (y-z))) (M (c (v-z))) i j) =
      ((Fintype.card X : ℤ) * delta x u - 1) *
        (8 * ((Fintype.card F : ℤ) * delta y v - 1) * diag i j) := by
    simp_rw [← mul_sum, ← sum_mul, h.gram, g.M_corr]
  have at₁ := T_cross h x u v (fun z => prod (M (c (y-z))) C i j) (g.mixed_row y i j)
  have at₂ := T_cross h u x y (fun z => prod (M (c (v-z))) C j i) (g.mixed_row v j i)
  simp only [dot, Fintype.sum_prod_type, mat, prod_linear, sum_add_distrib]
  rw [aa, at₁, at₂, mixed g y v i j, h.skew u x]
  simp_rw [← sum_mul, T_gram, C_orth, ct]
  ring

theorem products (h : SkewInput A) (g : OddChar c)
    (twin : Fintype.card F = Fintype.card X + 2) (a b : X × F × L) (ne : a ≠ b) :
    dot (mat A c) a b ≤ 0 := by
  rcases a with ⟨x,y,i⟩
  rcases b with ⟨u,v,j⟩
  rw [gram h g twin]
  by_cases hi : i = j
  · subst j
    by_cases hx : x = u
    · subst u
      have hy : y ≠ v := by rintro rfl; exact ne rfl
      simp [delta, diag, hy]
    · simp [delta, diag, hx]
  · simp [diag, hi]

theorem exact_input (h : SkewInput A) (g : OddChar c)
    (twin : Fintype.card F = Fintype.card X + 2)
    {n : ℕ} (size : n = 2 * Fintype.card X * Fintype.card F + 1)
    (hn : 3 ≤ n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  have hv := valid h g
  have card : Fintype.card (X × F × L) + 4 = 4*n := by
    simp only [Fintype.card_prod, L, Fintype.card_fin, size]
    ring
  have e : n ≠ 6 := by
    rw [mul_assoc] at size
    omega
  refine ⟨gap_two_upper n hn e, fun m hm => ?_⟩
  apply witness hv _ _ (by omega)
  · intro x y hxy hcol
    have k := four_pages hv hxy hcol
    rw [rows h c twin x, rows h c twin y] at k
    have := products h g twin x y hxy
    omega
  · intro x y hxy hcol
    have k := four_pages hv hxy hcol
    rw [rows h c twin x, rows h c twin y] at k
    have := products h g twin x y hxy
    omega

end Book.TwinQuartic

/-! ## TwinFamily -/

/-!
# Twin prime powers and the value for 285 and 287 pages

The field orders need not themselves be prime. For example the pair
27 and 29 also satisfies the hypotheses.
-/

namespace Book
namespace TwinQuartic

theorem prime_powers (p e q f : ℕ)
    (hp : p.Prime) (he : e ≠ 0) (hq : q.Prime) (hf : f ≠ 0)
    (res : p^e % 8 = 3) (twin : q^f = p^e + 2) :
    IsBookRamsey (2 * p^e * q^f - 1) (2 * p^e * q^f + 1) (8 * p^e * q^f + 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  let _ := Fintype.ofFinite (GaloisField q f)
  have a : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have b : Fintype.card (GaloisField q f) = q^f := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q f hf]
  have first := paley_input (X := GaloisField p e) (by omega)
  obtain ⟨c,g,_⟩ := odd_exists_field (GaloisField q f) (by omega)
  have pos : 0 < p^e * q^f := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have h := exact_input first g (n := 2 * p^e * q^f + 1)
    (by omega) (by rw [a,b]) (by rw [mul_assoc]; omega)
  rw [show 2*p^e*q^f+1-2 = 2*p^e*q^f-1 by omega,
      show 4*(2*p^e*q^f+1)-3 = 8*p^e*q^f+1 by
        rw [show 4*(2*p^e*q^f+1) = 8*p^e*q^f+4 by ring]; omega] at h
  exact h

end TwinQuartic

theorem value_285_287 : IsBookRamsey 285 287 1145 :=
  TwinQuartic.prime_powers 11 1 13 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_1565_1567 : IsBookRamsey 1565 1567 6265 :=
  TwinQuartic.prime_powers 3 3 29 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Book

/-! ## TwinReverse -/

/-!
# Twin orders with the larger doubly regular tournament

The quartic field may be the smaller input. Reverse the signs on the
two axes and retain the original sign at their intersection.
-/

namespace Book.TwinQuartic.Reverse
open Finset Quartic

variable {X F : Type} [Fintype X] [Field F] [Fintype F] [DecidableEq X] [DecidableEq F]

def mat (A : X → X → ℤ) (c : F → U) (a b : X × F × L) : ℤ :=
  A a.1 b.1 * M (c (a.2.1-b.2.1)) a.2.2 b.2.2 +
    T a.2.1 b.2.1 a.1 b.1 * C a.2.2 b.2.2

variable {A : X → X → ℤ} {c : F → U}

private theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

private theorem sign_neg {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> unfold Sign <;> decide

omit [Fintype F] in
theorem valid (h : SkewInput A) (g : OddChar c) : Valid (mat A c) := by
  constructor
  · rintro ⟨x,y,i⟩ ⟨u,v,j⟩
    have ht : T y v x u = T v y u x := by
      simp only [T, delta, eq_comm (a := x) (b := u), eq_comm (a := y) (b := v)]
    simp only [mat, ht, C_symm i j, h.skew x u, show y-v = -(v-y) by ring,
      g.neg, M_skew, neg_mul_neg]
  · rintro ⟨x,y,i⟩ ⟨u,v,j⟩ _
    by_cases a : x = u
    · subst u
      by_cases b : y = v
      · simpa [mat, T, delta, b, h.zero] using sign_neg (C_sign i j)
      · simpa [mat, T, delta, b, h.zero] using sign_neg (C_sign i j)
    by_cases b : y = v
    · subst v
      simpa [mat, T, delta, a, g.zero, M_zero] using C_sign i j
    simpa [mat, T, delta, a, b] using
      sign_mul (h.sign x u a) (M_sign _ (g.nz _ (sub_ne_zero.mpr b)) i j)

theorem rows (h : SkewInput A) (c : F → U)
    (twin : Fintype.card X = Fintype.card F + 2) (a : X × F × L) :
    row (mat A c) a = 2 + 2 * mat A c a a := by
  rcases a with ⟨x,y,i⟩
  have ct : (Fintype.card X : ℤ) = Fintype.card F + 2 := by omega
  unfold row
  simp only [mat, Fintype.sum_prod_type, sum_add_distrib, ← mul_sum]
  rw [← sum_mul, h.sum, zero_mul, zero_add]
  have ts : (∑ w, ∑ z, T y z x w) = 1 := by rw [sum_comm, T_sum]; omega
  simp only [← sum_mul, ts, h.zero, zero_mul, zero_add]
  have hr := C_row i
  unfold row at hr
  rw [hr]
  simp only [T, delta, ↓reduceIte]
  ring

omit [Fintype F] [DecidableEq F] in
private theorem mixed (g : OddChar c) (y v : F) (i j : L) :
    prod (M (c (y-v))) C i j = prod (M (c (v-y))) C j i := by
  rw [C_mixed, show v-y = -(y-v) by ring, g.neg]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Field F] in
private theorem flip_cross (h : SkewInput A) (x u : X) (v : F)
    (g : F → ℤ) (hg : (∑ z, g z) = 0) :
    (∑ w, ∑ z, A x w * T v z u w * g z) = -A x u * g v := by
  have pick : (∑ z, delta v z * g z) = g v := by simp [delta]
  have pick' : (∑ w, A x w * delta u w) = A x u := by simp [delta]
  have term (w : X) :
      (∑ z, A x w * T v z u w * g z) = A x w * g v - A x w * delta u w * g v := by
    simp only [T, mul_comm (delta v _) (delta u w), mul_sub, sub_mul, mul_assoc,
      sum_sub_distrib, ← mul_sum, hg, pick]
    ring
  simp only [term, sum_sub_distrib, ← sum_mul, h.sum, pick']
  ring

set_option maxHeartbeats 1600000 in
theorem gram (h : SkewInput A) (g : OddChar c)
    (twin : Fintype.card X = Fintype.card F + 2) (x u : X) (y v : F) (i j : L) :
    dot (mat A c) (x,y,i) (u,v,j) =
    8 * ((((Fintype.card X : ℤ) * Fintype.card F + 1) * delta x u * delta y v) - 1) *
      diag i j := by
  have ct : (Fintype.card X : ℤ) = Fintype.card F + 2 := by omega
  have aa : (∑ w, ∑ z, (A x w * A u w) *
      prod (M (c (y-z))) (M (c (v-z))) i j) =
      ((Fintype.card X : ℤ) * delta x u - 1) *
        (8 * ((Fintype.card F : ℤ) * delta y v - 1) * diag i j) := by
    simp_rw [← mul_sum, ← sum_mul, h.gram, g.M_corr]
  have at₁ := flip_cross h x u v (fun z => prod (M (c (y-z))) C i j) (g.mixed_row y i j)
  have at₂ := flip_cross h u x y (fun z => prod (M (c (v-z))) C j i) (g.mixed_row v j i)
  simp only [dot, Fintype.sum_prod_type, mat, prod_linear, sum_add_distrib]
  rw [aa, at₁, at₂, mixed g y v i j, h.skew u x]
  have axis : (∑ w, ∑ z, T y z x w * T v z u w) =
      ((Fintype.card X : ℤ) - 2) * delta y v +
      ((Fintype.card F : ℤ) + 2) * delta x u + delta y v * delta x u - 2 := by
    rw [sum_comm, T_gram]
  simp_rw [← sum_mul, axis, C_orth, ct]
  ring

theorem products (h : SkewInput A) (g : OddChar c)
    (twin : Fintype.card X = Fintype.card F + 2) (a b : X × F × L) (ne : a ≠ b) :
    dot (mat A c) a b ≤ 0 := by
  rcases a with ⟨x,y,i⟩
  rcases b with ⟨u,v,j⟩
  rw [gram h g twin]
  by_cases hi : i = j
  · subst j
    by_cases hx : x = u
    · subst u
      have hy : y ≠ v := by rintro rfl; exact ne rfl
      simp [delta, diag, hy]
    · simp [delta, diag, hx]
  · simp [diag, hi]

theorem exact_input (h : SkewInput A) (g : OddChar c)
    (twin : Fintype.card X = Fintype.card F + 2)
    {n : ℕ} (size : n = 2 * Fintype.card X * Fintype.card F + 1)
    (hn : 3 ≤ n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  have hv := valid h g
  have card : Fintype.card (X × F × L) + 4 = 4*n := by
    simp only [Fintype.card_prod, L, Fintype.card_fin, size]
    ring
  have e : n ≠ 6 := by
    rw [mul_assoc] at size
    omega
  refine ⟨gap_two_upper n hn e, fun m hm => ?_⟩
  apply witness hv _ _ (by omega)
  · intro x y hxy hcol
    have k := four_pages hv hxy hcol
    rw [rows h c twin x, rows h c twin y] at k
    have := products h g twin x y hxy
    omega
  · intro x y hxy hcol
    have k := four_pages hv hxy hcol
    rw [rows h c twin x, rows h c twin y] at k
    have := products h g twin x y hxy
    omega

end Book.TwinQuartic.Reverse

/-! ## TwinOrders -/

/-!
# Normalizing a skew conference matrix

Delete one vertex after moving all signs in its row to +1. This
supplies the doubly regular tournament needed on either side of an
odd quartic field. The construction includes the composite order 15.
-/

namespace Book.TwinQuartic
open Finset

section Normalization
variable {T : Type} [Fintype T] [DecidableEq T] {H B : T → T → ℤ}

private abbrev Away (b : T) := {x : T // x ≠ b}

private def core (B : T → T → ℤ) (b : T) (x y : Away b) : ℤ :=
  B b x * B x y * B b y

private theorem split_sum (b : T) (f : T → ℤ) :
    (∑ i, f i) = f b + ∑ i : Away b, f i := by
  rw [← add_sum_erase _ f (mem_univ b)]
  congr 1
  exact sum_subtype (univ.erase b) (fun z => by simp) f

private theorem card_away (b : T) :
    Fintype.card (Away b) + 1 = Fintype.card T := by
  have h := split_sum b (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  omega

private theorem sq {a : ℤ} (h : Sign a) : a*a = 1 := by
  rcases h with rfl | rfl <;> decide

private theorem normalized (s : Amicable.Input H B) (b : T) :
    SkewInput (core B b) := by
  have mark (x : Away b) : Sign (B b x) := s.sign _ _ x.property.symm
  have ok (x y : Away b) (hne : x ≠ y) : Sign (core B b x y) :=
    Amicable.prod_sign (Amicable.prod_sign (mark x)
      (s.sign _ _ (fun h => hne (Subtype.ext h)))) (mark y)
  refine ⟨?_,ok,?_,?_,?_⟩
  · intro x
    simp [core, s.diag]
  · intro x y
    unfold core
    rw [s.skew x y]
    ring
  · intro x
    have h := s.orth x b x.property
    rw [dot, split_sum b, s.diag, mul_zero, zero_add] at h
    simp only [core, mul_assoc, ← mul_sum, h, mul_zero]
  · intro x y
    by_cases e : x = y
    · subst y
      have term (z : Away b) :
          core B b x z * core B b x z = 1 - delta x z := by
        by_cases hx : x = z
        · simp [core, hx, delta, s.diag]
        · simp [sq (ok x z hx), delta, hx]
      simp [term, sum_sub_distrib, delta]
    have hxy : x.val ≠ y.val := fun h => e (Subtype.ext h)
    have h := s.orth x y hxy
    rw [dot, split_sum b, s.skew x b, s.skew y b, neg_mul_neg] at h
    have term (z : Away b) :
        core B b x z * core B b y z = (B b x * B b y) * (B x z * B y z) := by
      unfold core
      calc
        _ = (B b x * B b y) * (B x z * B y z) * (B b z * B b z) := by ring
        _ = _ := by rw [sq (mark z), mul_one]
    simp only [term, ← mul_sum, delta, ite_eq_right e, mul_zero, zero_sub]
    have t : (∑ z : Away b, B x z * B y z) = -(B b x * B b y) := by omega
    rw [t]
    rcases mark x with u | u <;> rcases mark y with v | v <;> rw [u,v] <;> decide

end Normalization

/-- Either order of the two inputs is allowed. -/
theorem from_amicable {m : ℕ} (s : Amicable.Available (m+1)) (hm : 0 < m)
    (q f : ℕ) (hq : q.Prime) (hf : f ≠ 0) (res : q^f % 8 = 5)
    (twin : q^f = m+2 ∨ m = q^f+2) :
    IsBookRamsey (2*m*q^f-1) (2*m*q^f+1) (8*m*q^f+1) := by
  classical
  obtain ⟨T, fT, H, B, ht, h⟩ := s
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
  have size : Fintype.card (Away b) = m := by have := card_away b; omega
  let _ : Fact q.Prime := ⟨hq⟩
  let _ := Fintype.ofFinite (GaloisField q f)
  have card : Fintype.card (GaloisField q f) = q^f := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q f hf]
  obtain ⟨c,g,_⟩ := odd_exists_field (GaloisField q f) (by omega)
  have hn : 3 ≤ 2*m*q^f+1 := by
    have pos := Nat.mul_pos hm (pow_pos hq.pos f)
    rw [mul_assoc]
    omega
  have row : 2*m*q^f+1 = 2*Fintype.card (Away b)*Fintype.card (GaloisField q f)+1 := by
    rw [size, card]
  have ans : IsBookRamsey (2*m*q^f+1-2) (2*m*q^f+1) (4*(2*m*q^f+1)-3) := by
    rcases twin with t | t
    · exact exact_input (normalized h b) g (by omega) row hn
    · exact Reverse.exact_input (normalized h b) g (by omega) row hn
  rw [show 2*m*q^f+1-2 = 2*m*q^f-1 by omega,
    show 4*(2*m*q^f+1)-3 = 8*m*q^f+1 by
      rw [show 4*(2*m*q^f+1) = 8*m*q^f+4 by ring]; omega] at ans
  exact ans

theorem both_orders (p e q f : ℕ)
    (hp : p.Prime) (he : e ≠ 0) (hq : q.Prime) (hf : f ≠ 0)
    (res : q^f % 8 = 5) (twin : q^f = p^e+2 ∨ p^e = q^f+2) :
    IsBookRamsey (2*p^e*q^f-1) (2*p^e*q^f+1) (8*p^e*q^f+1) :=
  from_amicable (Amicable.available_paley p e hp he (by omega))
    (pow_pos hp.pos _) q f hq hf res twin

end Book.TwinQuartic

namespace Book

theorem value_389_391 : IsBookRamsey 389 391 1561 :=
  TwinQuartic.from_amicable (m := 15) (Amicable.available_dyadic 4)
    (by decide) 13 1 (by decide) (by decide) (by decide) (by decide)

end Book
