import BookRamsey
import BookBipOdd

/-! ## BipMultiplierParity -/

/-!
# A congruence obstruction for Hadamard multipliers

Let C be a sign matrix with zero column sums and pairwise nonpositive
row products. If H is a Hadamard matrix of order 4u and Cᵀ H 1 = 0,
then u is not 3 modulo 4. This applies to both signs in the coupled
construction. The proof needs no classification of small matrices.
-/

namespace Book.BipMultiplier.Parity
open Finset

variable {I : Type} [Fintype I] {H C : I → I → ℤ}

/-- A vector in the left kernel, written as a scalar identity. -/
def orthogonal (C : I → I → ℤ) (v : I → ℤ) : Prop :=
  ∀ j, ∑ i, v i * C i j = 0

private theorem gram_zero {v : I → ℤ} (a : orthogonal C v) (i : I) :
    ∑ j, dot C i j * v j = 0 := by
  unfold dot
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp_rw [mul_assoc, mul_comm (C _ k) (v _)]
  rw [← mul_sum, a k, mul_zero]

/-- Nonpositive off-diagonal Gram products force the kernel to be
closed under squaring when it contains the constant vector. -/
theorem square {v : I → ℤ} (a : orthogonal C v)
    (one : orthogonal C (fun _ => 1))
    (off : ∀ i j, i ≠ j → dot C i j ≤ 0) :
    orthogonal C (fun i => v i ^ 2) := by
  have nn (i : I) : ∑ j, dot C i j * v j ^ 2 ≤ 0 := by
    have s : (∑ j, dot C i j * (v j - v i)^2) ≤ 0 := by
      apply sum_nonpos
      intro j _
      by_cases e : i=j
      · simp [e]
      exact mul_nonpos_of_nonpos_of_nonneg (off _ _ e) (sq_nonneg _)
    have t : (∑ j, dot C i j * (v j - v i)^2) =
        (∑ j, dot C i j * v j^2) - 2*v i*(∑ j, dot C i j * v j)
          + v i^2*(∑ j, dot C i j * 1) := by
      simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [t, gram_zero a, gram_zero one] at s
    simpa using s
  have total : (∑ k, (∑ i, v i^2*C i k)^2) ≤ 0 := by
    calc
      _ = ∑ i, v i^2 * (∑ j, dot C i j * v j^2) := by
        simp only [pow_two (∑ _, _),sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        simp only [mul_sum,dot,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (nn i)
  intro j
  have l := single_le_sum (f := fun k => (∑ i, v i^2*C i k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  exact sq_eq_zero_iff.mp (le_antisymm (l.trans total) (sq_nonneg _))

private theorem had_col (h : Design.Hadamard H) (j : I) :
    ∑ i, row H i * H i j = (Fintype.card I : ℤ) := by
  classical
  unfold row
  simp_rw [sum_mul]
  rw [sum_comm, sum_eq_single j]
  · have t (x : I) : H x j * H x j = 1 := by
      rcases h.sign x j with e|e <;> rw [e] <;> decide
    simp [t]
  · intro i _ e
    exact Design.columns h i j e
  · simp

private theorem had_norm (h : Design.Hadamard H) :
    ∑ i, row H i ^ 2 = (Fintype.card I : ℤ)^2 := by
  calc
    _ = ∑ j, ∑ i, row H i * H i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum,pow_two]; rfl
    _ = _ := by simp [had_col h, pow_two]

private theorem row_mod {u : ℕ} (h : Design.Hadamard H)
    (size : Fintype.card I = 4*u) (i j : I) : row H i % 4 = row H j % 4 := by
  by_cases e : i = j
  · rw [e]
  have a : 4 ∣ ∑ k, (H i k - H j k + 1 - H i k * H j k) := by
    apply dvd_sum
    intro k _
    rcases h.sign i k with r|r <;> rcases h.sign j k with t|t <;>
      rw [r,t] <;> decide
  have b := h.ortho i j e
  unfold dot at b
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,b,sum_const,card_univ,nsmul_eq_mul,
    mul_one,size] at a
  unfold row
  omega

private theorem mod_sq (z : ℤ) (h : z%4=2) : 32 ∣ z^2 - 4 := by
  rcases (show ∃ k : ℤ, z=8*k+2 ∨ z=8*k+6 from ⟨z/8,by omega⟩) with ⟨k,e|e⟩
  · exact ⟨2*k^2+k,by rw [e]; ring⟩
  · exact ⟨2*k^2+3*k+1,by rw [e]; ring⟩

/-- The obstruction holds even if the cross-product condition is imposed
only on the all-ones vector. -/
theorem obstruction (h : Design.Hadamard H) (full : Bip.Full C)
    (off : ∀ i j, i ≠ j → dot C i j ≤ 0)
    (col : ∀ j, row (Bip.tr C) j = 0) (kernel : orthogonal C (row H))
    {u : ℕ} (size : Fintype.card I = 4*u) : u%4 ≠ 3 := by
  intro bad
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have a : 2 ∣ ∑ k, (H j k - 1) := by
    apply dvd_sum
    intro k _
    rcases h.sign j k with r|r <;> rw [r] <;> decide
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,size] at a
  have odd : row H j % 4 = 2 := by
    by_contra e
    have t : row H j % 4 = 0 := by unfold row at e ⊢; omega
    have b : 8 ∣ ∑ i, (row H i * H i j - row H i * C i j) := by
      apply dvd_sum
      intro i _
      have s := (row_mod h size i j).trans t
      rcases h.sign i j with r|r <;> rcases full i j with f|f <;> rw [r,f] <;> omega
    rw [sum_sub_distrib,had_col h,kernel j,size] at b
    omega
  have z : orthogonal C (fun _ => 1) := by
    intro i
    simp only [one_mul]
    exact col i
  have y := square kernel z off
  have b : 64 ∣ ∑ i, ((row H i ^ 2 - 4) - (row H i ^ 2*C i j - 4*C i j)) := by
    apply dvd_sum
    intro i _
    have t := mod_sq (row H i) ((row_mod h size i j).trans odd)
    rcases full i j with f|f <;> rw [f] <;> omega
  have c : (∑ i, C i j) = 0 := col j
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,had_norm h,y j,
    ← mul_sum,c,sum_const,card_univ,nsmul_eq_mul,size] at b
  obtain ⟨k,hk⟩ : ∃ k : ℕ, u=4*k+3 := ⟨u/4,by omega⟩
  rw [hk] at b
  push_cast at b
  ring_nf at b
  omega

private theorem from_commute (r : ∀ i, row C i = 0)
    {t : ℤ} (ht : t ≠ 0) (a : ∀ i j,
      cross (Bip.tr H) (Bip.tr C) i j = t * cross (Bip.tr C) (Bip.tr H) i j) :
    orthogonal C (row H) := by
  intro i
  have s : (∑ j, cross (Bip.tr H) (Bip.tr C) i j) = 0 := by
    unfold cross Bip.tr
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    have z : (∑ j, C k j) = 0 := r k
    rw [← mul_sum,z,mul_zero]
  simp_rw [a] at s
  rw [← mul_sum] at s
  have v := (mul_eq_zero.mp s).resolve_left ht
  unfold cross Bip.tr at v
  rw [sum_comm] at v
  simpa only [sum_mul,mul_comm (C _ i),row] using v

theorem coupled {t : ℤ} (a : BipCoupled.Side t H C)
    (b : BipCoupled.Side t (Bip.tr H) (Bip.tr C)) (ht : t ≠ 0)
    {u : ℕ} (size : Fintype.card I = 4*u) : u%4 ≠ 3 :=
  obstruction a.had a.full a.good.off b.good.rows
    (from_commute a.good.rows ht b.commute) size

theorem multiplier (a : Side H C) (b : Side (Bip.tr H) (Bip.tr C))
    {u : ℕ} (size : Fintype.card I = 4*u) : u%4 ≠ 3 :=
  obstruction a.had a.full a.good.off b.good.rows
    (from_commute a.good.rows (t := 1) (by decide) (by simpa using b.commute)) size

theorem at_302 (a : Side H C) (b : Side (Bip.tr H) (Bip.tr C)) :
    Fintype.card I ≠ 28 ∧ Fintype.card I ≠ 172 := by
  constructor
  · intro e
    exact multiplier a b (u := 7) e rfl
  · intro e
    exact multiplier a b (u := 43) e rfl

theorem at_238 (a : Side H C) (b : Side (Bip.tr H) (Bip.tr C)) :
    Fintype.card I ≠ 12 ∧ Fintype.card I ≠ 316 := by
  constructor
  · intro e
    exact multiplier a b (u := 3) e rfl
  · intro e
    exact multiplier a b (u := 79) e rfl

end Book.BipMultiplier.Parity
