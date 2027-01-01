import BookRamsey
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import BookBipartite
import BookDoubling
import BookTiles

/-! ## BipGS -/

/-!
# A four-sequence skew conference construction

This is the Goethals–Seidel block layout, written using an additive group.
The first sequence has a zero at zero. One check of the sum of four
autocorrelations for each nonzero shift replaces the full matrix test.
-/

namespace Book.BipGS
open Finset

structure Quad (G : Type) where
  a : G → ℤ
  b : G → ℤ
  c : G → ℤ
  d : G → ℤ

namespace Quad

variable {G : Type} [AddCommGroup G] (q : Quad G)

def block (x : G) : Fin 4 → Fin 4 → ℤ :=
  ![![0, q.b x, q.c x, q.d x],
    ![-q.b x, 0, q.d (-x), -q.c (-x)],
    ![-q.c x, -q.d (-x), 0, q.b (-x)],
    ![-q.d x, q.c (-x), -q.b (-x), 0]]

def array (u v : Fin 4 × G) : ℤ :=
  (if u.1 = v.1 then q.a (v.2-u.2) else 0) + q.block (u.2+v.2) u.1 v.1

private def triple (x y : G) := q.b x * q.b y + q.c x * q.c y + q.d x * q.d y

def corr [Fintype G] (t : G) : ℤ :=
  ∑ z, (q.a z * q.a (z+t) + q.triple z (z+t))

structure Checks [Fintype G] : Prop where
  zero : q.a 0 = 0
  sign : ∀ x, x ≠ 0 → Sign (q.a x)
  sb : ∀ x, Sign (q.b x)
  sc : ∀ x, Sign (q.c x)
  sd : ∀ x, Sign (q.d x)
  skew : ∀ x, q.a (-x) = -q.a x
  bound : ∀ t, t ≠ 0 → q.corr t = 0

private theorem diagonal (x : G) (i : Fin 4) : q.block x i i = 0 := by
  fin_cases i <;> rfl

private theorem skew_block (x : G) (i j : Fin 4) :
    q.block x i j = -q.block x j i := by
  fin_cases i <;> fin_cases j <;> simp [block]

private def inner (x y : G) (i j : Fin 4) := ∑ k, q.block x i k * q.block y j k

set_option maxHeartbeats 900000 in
private theorem reflect (x y : G) (i j : Fin 4) :
    q.inner x y i j + q.inner (-y) (-x) i j =
    if i=j then q.triple x y + q.triple (-y) (-x) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [inner,block,triple,Fin.sum_univ_succ] <;> ring

variable [Fintype G] {q : Quad G}

private theorem negative {a : ℤ} (h : Sign a) : Sign (-a) := by
  rcases h with h | h <;> rw [h] <;> unfold Sign <;> decide

private theorem block_sign (h : q.Checks) (x : G) (i j : Fin 4) (e : i ≠ j) :
    Sign (q.block x i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (e rfl)
    | exact h.sb _
    | exact h.sc _
    | exact h.sd _
    | exact negative (h.sb _)
    | exact negative (h.sc _)
    | exact negative (h.sd _)

variable (q : Quad G)

omit [Fintype G] in
private theorem each (x y z : G) (i j : Fin 4) :
    (∑ k, q.array (i,x) (k,z) * q.array (j,y) (k,z)) =
    (if i=j then q.a (z-x)*q.a (z-y) else 0) +
    (q.a (z-x)*q.block (y+z) j i + q.block (x+z) i j*q.a (z-y)) +
      q.inner (x+z) (y+z) i j := by
  by_cases e : i=j
  · subst j
    simp [array,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite,inner]
    ring
  simp [array,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite,inner,e]
  ring

private theorem cancel (x y : G) (i j : Fin 4) :
    ∑ z, (q.a (z-x)*q.block (y+z) j i + q.block (x+z) i j*q.a (z-y)) = 0 := by
  rw [sum_add_distrib,
    ← Equiv.sum_comp (Equiv.addRight x) (fun z => q.a (z-x)*q.block (y+z) j i),
    ← Equiv.sum_comp (Equiv.addRight y) (fun z => q.block (x+z) i j*q.a (z-y)),
    ← sum_add_distrib]
  apply sum_eq_zero
  intro z _
  change q.a (z+x-x) * q.block (y+(z+x)) j i +
    q.block (x+(z+y)) i j * q.a (z+y-y) = 0
  rw [add_sub_cancel_right,add_sub_cancel_right,
    show y+(z+x) = x+(z+y) by abel,q.skew_block _ j i]
  ring

private theorem total (t : G) (i j : Fin 4) :
    (∑ z, q.inner z (z+t) i j) =
    if i=j then ∑ z, q.triple z (z+t) else 0 := by
  have rev (f : G → G → ℤ) : (∑ z, f (-(z+t)) (-z)) = ∑ z, f z (z+t) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.subLeft (-t)) (fun z => f z (z+t))]
    apply sum_congr rfl
    intro z _
    change f (-(z+t)) (-z) = f (-t-z) (-t-z+t)
    rw [show -t-z+t = -z by abel,show -t-z = -(z+t) by abel]
  have h := sum_congr (s₁ := univ) rfl (fun z _ => q.reflect z (z+t) i j)
  rw [sum_add_distrib,rev (fun a b => q.inner a b i j)] at h
  by_cases e : i=j
  · simp only [e,↓reduceIte,sum_add_distrib,rev q.triple] at h ⊢
    omega
  simp only [e,↓reduceIte,sum_const_zero] at h ⊢
  omega

private theorem product (x y : G) (i j : Fin 4) :
    dot q.array (i,x) (j,y) = if i=j then q.corr (y-x) else 0 := by
  have a : (∑ z, q.a (z-x) * q.a (z-y)) = ∑ z, q.a z * q.a (z+(y-x)) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight y)
      (fun z => q.a (z-x) * q.a (z-y))]
    apply sum_congr rfl
    intro z _
    change q.a (z+y-x) * q.a (z+y-y) = _
    rw [add_sub_cancel_right,show z+y-x = z+(y-x) by abel,mul_comm]
  have b : (∑ z, q.inner (x+z) (y+z) i j) =
      ∑ z, q.inner z (z+(y-x)) i j := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.subRight x)
      (fun z => q.inner (x+z) (y+z) i j)]
    apply sum_congr rfl
    intro z _
    change q.inner (x+(z-x)) (y+(z-x)) i j = _
    rw [show x+(z-x) = z by abel,show y+(z-x) = z+(y-x) by abel]
  unfold dot
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [each,sum_add_distrib]
  have t := q.cancel x y i j
  rw [sum_add_distrib] at t
  rw [t,add_zero,b,q.total]
  by_cases e : i=j <;> simp [e,a,corr,sum_add_distrib]

/-- The Goethals–Seidel array without its diagonal is a skew conference matrix. -/
theorem conference (h : q.Checks) : BipSkew.Conference q.array := by
  constructor
  · rintro ⟨i,x⟩
    simp [array,h.zero,q.diagonal]
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    by_cases a : i=j
    · subst j
      have ne : y-x ≠ 0 := sub_ne_zero.mpr (fun g => e (by rw [g]))
      simpa [array,q.diagonal] using h.sign _ ne
    simpa [array,a] using block_sign h (x+y) i j a
  · rintro ⟨i,x⟩ ⟨j,y⟩
    have s := h.skew (x-y)
    rw [neg_sub] at s
    simp only [array]
    rw [q.skew_block _ i j,add_comm x y,s]
    by_cases e : i=j
    · subst j
      simp only [↓reduceIte]
      ring
    simp [e,Ne.symm e]
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    rw [q.product]
    split
    · rename_i same
      apply h.bound
      exact sub_ne_zero.mpr (fun g => e (by rw [same,g]))
    · rfl

end Quad

private def term {v : ℕ} (s : ℕ) (i : Fin v) : ℤ :=
  if s.testBit i.val then -1 else 1

def words (v : ℕ) [NeZero v] (a b c d : ℕ) : Quad (Fin v) where
  a i := if i=0 then 0 else term a i
  b := term b
  c := term c
  d := term d

def Test (v : ℕ) [NeZero v] (a b c d : ℕ) : Prop :=
  let q := words v a b c d
  (∀ x, q.a (-x) = -q.a x) ∧ (∀ t, t ≠ 0 → q.corr t = 0)

theorem of_words (v : ℕ) [NeZero v] (a b c d : ℕ) (h : Test v a b c d) :
    BipSkew.Conference (words v a b c d).array := by
  have e (s : ℕ) (i : Fin v) : Sign (term s i) := by
    unfold term
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with ⟨l,r⟩
  apply Quad.conference
  exact ⟨by simp [words],fun i hi => by simpa [words,hi] using e a i,e b,e c,e d,l,r⟩

theorem value (v : ℕ) [NeZero v] (a b c d : ℕ) (h : Test v a b c d) :
    Bip.IsRamsey (4*v) (4*(4*v)-3) :=
  Bip.of_skew (of_words v a b c d h)
    (by have := NeZero.ne v; omega) (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])

end Book.BipGS

/-! ## BipGSWords -/

/-!
# Cyclic skew conference certificates for 260 and 292

The four words encode skew supplementary difference sets from the
SageMath tables, where they are attributed to Đoković. Each bit is
read from the low end. Index 0 in the first sequence is replaced by 0.
All cancellations and the cyclic correlations are checked in Lean.
https://github.com/sagemath/sage/blob/develop/src/sage/combinat/designs/difference_family.py
-/

namespace Book.Bip

section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem symmetric_corr {G : Type} [Fintype G] [AddCommGroup G]
    (q : BipGS.Quad G) (t : G) : q.corr (-t) = q.corr t := by
  unfold BipGS.Quad.corr
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight t)]
  apply Finset.sum_congr rfl
  intro z _
  change q.a (z+t)*q.a (z+t+(-t)) + (q.b (z+t)*q.b (z+t+(-t)) + q.c (z+t)*q.c (z+t+(-t)) +
    q.d (z+t)*q.d (z+t+(-t))) =
    q.a z*q.a (z+t) + (q.b z*q.b (z+t) + q.c z*q.c (z+t) + q.d z*q.d (z+t))
  rw [add_neg_cancel_right]
  ring

/-- Split the positive half of the shifts in four short ranges so
kernel checks have a small memory footprint. -/
private theorem short (v k : ℕ) [NeZero v] (a b c d : ℕ) (size : 8*k+1 = v)
    (skew : ∀ x, (BipGS.words v a b c d).a (-x) = -(BipGS.words v a b c d).a x)
    (half : ∀ t : Fin v, t ≠ 0 →
      (1 ≤ t.val ∧ t.val ≤ 4*k) ∨ (1 ≤ (-t).val ∧ (-t).val ≤ 4*k))
    (h₀ : ∀ i : Fin k, (BipGS.words v a b c d).corr ⟨i.val+1,by omega⟩ = 0)
    (h₁ : ∀ i : Fin k, (BipGS.words v a b c d).corr ⟨i.val+1+k,by omega⟩ = 0)
    (h₂ : ∀ i : Fin k, (BipGS.words v a b c d).corr ⟨i.val+1+2*k,by omega⟩ = 0)
    (h₃ : ∀ i : Fin k, (BipGS.words v a b c d).corr ⟨i.val+1+3*k,by omega⟩ = 0) :
    IsRamsey (4*v) (4*(4*v)-3) := by
  have first (z : Fin v) (hz : 1 ≤ z.val ∧ z.val ≤ 4*k) :
      (BipGS.words v a b c d).corr z = 0 := by
    by_cases u : z.val ≤ k
    · simpa only [show (⟨(z.val-1)+1,by omega⟩ : Fin v) = z by apply Fin.ext; dsimp; omega]
        using h₀ ⟨z.val-1,by omega⟩
    by_cases w : z.val ≤ 2*k
    · simpa only [show (⟨(z.val-1-k)+1+k,by omega⟩ : Fin v) = z by apply Fin.ext; dsimp; omega]
        using h₁ ⟨z.val-1-k,by omega⟩
    by_cases l : z.val ≤ 3*k
    · simpa only [show (⟨(z.val-1-2*k)+1+2*k,by omega⟩ : Fin v) = z by apply Fin.ext; dsimp; omega]
        using h₂ ⟨z.val-1-2*k,by omega⟩
    simpa only [show (⟨(z.val-1-3*k)+1+3*k,by omega⟩ : Fin v) = z by apply Fin.ext; dsimp; omega]
      using h₃ ⟨z.val-1-3*k,by omega⟩
  apply BipGS.value v a b c d
  refine ⟨skew,?_⟩
  intro t ht
  rcases half t ht with h | h
  · exact first t h
  · rw [← symmetric_corr]
    exact first (-t) h

theorem value_260 : IsRamsey 260 1037 :=
  short 65 8
    0x1c14ab632ce4ab5f0 0xb044dc6208f92982 0xae1f72dcb68acec 0x5d1c4e54fbf67e40
    rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem value_292 : IsRamsey 292 1165 :=
  short 73 9
    0x1ea334697985a74cea0 0x5cfc7ebc0eee62a800 0x1b6cf382b96b41666a0 0x144994861a589315f
    rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end
end Book.Bip

/-! ## Bip297 -/

namespace Book.Bip

set_option maxRecDepth 26000 in
set_option maxHeartbeats 18000000 in
theorem through_297_except_238 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 297) (ex : n ≠ 238) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 237
  · exact through_237 n lo small
  have hh : 239 ≤ n := by omega
  interval_cases n
  · exact pow_two_mul (q := 119) (through_237 120 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 239 1 (by decide) (by decide)
  · exact pow_two_mul (q := 120) (through_237 121 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 241 1 (by decide) (by decide)
  · exact pow_two_mul (q := 121) (through_237 122 (by decide) (by decide)) (by decide) 1
  · exact twice_power_plus_two 11 2 (by decide) (by decide)
  · exact pow_two_mul (q := 122) (through_237 123 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 491 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 123) (through_237 124 (by decide) (by decide)) (by decide) 1
  · exact value_248
  · exact pow_two_mul (q := 124) (through_237 125 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 499 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 125) (through_237 126 (by decide) (by decide)) (by decide) 1
  · exact twice_power_plus_two 5 3 (by decide) (by decide)
  · exact pow_two_mul (q := 126) (through_237 127 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 1013 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 127) (through_237 128 (by decide) (by decide)) (by decide) 1
  · exact twice_power_plus_two 127 1 (by decide) (by decide)
  · exact pow_two_mul (q := 128) (through_237 129 (by decide) (by decide)) (by decide) 1
  · exact twice_power_plus_two 2 7 (by decide) (by decide)
  · exact pow_two_mul (q := 129) (through_237 130 (by decide) (by decide)) (by decide) 1
  · exact value_260
  · exact pow_two_mul (q := 130) (through_237 131 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 523 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 131) (through_237 132 (by decide) (by decide)) (by decide) 1
  · exact twice_power_plus_two 131 1 (by decide) (by decide)
  · exact pow_two_mul (q := 132) (through_237 133 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 1061 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 133) (through_237 134 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 1069 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 134) (through_237 135 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 269 1 (by decide) (by decide)
  · exact pow_two_mul (q := 135) (through_237 136 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 271 1 (by decide) (by decide)
  · exact pow_two_mul (q := 136) (through_237 137 (by decide) (by decide)) (by decide) 1
  · exact value_274
  · exact pow_two_mul (q := 137) (through_237 138 (by decide) (by decide)) (by decide) 1
  · exact value_276
  · exact pow_two_mul (q := 138) (through_237 139 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 277 1 (by decide) (by decide)
  · exact pow_two_mul (q := 139) (through_237 140 (by decide) (by decide)) (by decide) 1
  · exact twice_power_plus_two 139 1 (by decide) (by decide)
  · exact pow_two_mul (q := 140) (through_237 141 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 281 1 (by decide) (by decide)
  · exact pow_two_mul (q := 141) (through_237 142 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 283 1 (by decide) (by decide)
  · exact pow_two_mul (q := 142) (through_237 143 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 571 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 143) (through_237 144 (by decide) (by decide)) (by decide) 1
  · exact twice_skew_prime_power 71 1 2 (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 144) (through_237 145 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 17 2 (by decide) (by decide)
  · exact pow_two_mul (q := 145) (through_237 146 (by decide) (by decide)) (by decide) 1
  · exact value_292
  · exact pow_two_mul (q := 146) (through_237 147 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 293 1 (by decide) (by decide)
  · exact pow_two_mul (q := 147) (through_237 148 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 1181 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 148) (through_237 149 (by decide) (by decide)) (by decide) 1

theorem odd_through_593_except_475 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 593)
    (odd : n % 2 = 1) (ex : n ≠ 475) : IsRamsey n (4*n-3) := by
  have t := through_297_except_238 (n/2+1) (by omega) (by omega) (by omega)
  rw [show 4*(n/2+1)-3 = 4*(n/2)+1 by omega] at t
  have a := pow_two_mul (q := n/2) t (by omega) 1
  rwa [show 2^1 * (n/2) + 1 = n by omega, show 4*(2^1 * (n/2))+1 = 4*n-3 by omega] at a

end Book.Bip
