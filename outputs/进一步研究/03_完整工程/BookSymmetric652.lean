import BookRamsey
import BookSixth
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! ## Symmetric652 -/

/-!
# A symmetric Hadamard matrix of order 652

The entries below are constructed from six explicitly given ternary
functions on (ℤ/3ℤ)^4. The final statement uses Mathlib's predicates
on an ordinary integer matrix, indexed by Fin 652 on both axes.
-/

namespace Book.Symmetric
open Matrix Finset

variable {V : Type} [Fintype V] {H : V → V → ℤ}

theorem change_index {n : ℕ} (h : Barrier.Hadamard H) (e : Fin n ≃ V) :
    Barrier.Hadamard (fun i j => H (e i) (e j)) := by
  refine ⟨⟨fun i j => h.symm _ _,fun i j => h.sign _ _⟩,fun i j ne => ?_⟩
  exact (e.sum_comp (fun k => H (e i) k * H (e j) k)).trans
    (h.orth _ _ (e.injective.ne ne))

theorem to_matrix [DecidableEq V] (h : Barrier.Hadamard H) :
    (Matrix.of H).IsSymm ∧ (Matrix.of H).IsHadamard := by
  let A := Matrix.of H
  have s : A.IsSymm := Matrix.IsSymm.ext fun i j => h.symm j i
  have c : Aᴴ = A := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,s.apply i j]
  have prod : A * Aᴴ = (Fintype.card V : ℤ) • (1 : Matrix V V ℤ) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
    simp only [conjTranspose_apply,star_trivial,smul_eq_mul]
    by_cases e : i = j
    · subst j
      have z (k) : A i k * A i k = 1 := by
        change H i k * H i k = 1
        rcases h.sign i k with u|u <;> rw [u] <;> decide
      simp [z]
    · rw [ite_eq_right e,mul_zero]
      exact h.orth i j e
  refine ⟨s,⟨?_,prod,?_⟩⟩
  · intro i j
    rw [Unitary.mem_iff]
    rcases h.sign i j with u|u <;> norm_num [u]
  · rw [c] at prod
    change Aᴴ * A = _
    rw [c]
    exact prod

open Kiyasu.Ternary.Case163 in
def array652 := Kiyasu.Ternary.matrix a b c d e f

theorem construction652 : Barrier.Hadamard array652 :=
  Kiyasu.Ternary.hadamard Kiyasu.Ternary.Case163.checked

theorem size652 : Fintype.card (Kiyasu.Index Kiyasu.Ternary.Case163.G) = 652 := by
  simp [Kiyasu.Index,Kiyasu.L,Kiyasu.Ternary.Case163.G]

/-- A symmetric real-sign Hadamard matrix at order 4 · 163. -/
theorem order_652 :
    ∃ A : Matrix (Fin 652) (Fin 652) ℤ, A.IsSymm ∧ A.IsHadamard := by
  let e := (Fintype.equivFinOfCardEq size652).symm
  exact ⟨_,to_matrix (change_index construction652 e)⟩

end Book.Symmetric
