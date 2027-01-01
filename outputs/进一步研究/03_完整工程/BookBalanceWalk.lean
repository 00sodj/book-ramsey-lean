import BookRamsey
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Projective

/-! ## EvenBalanceWalk -/

/-!
# The first four traces of a regular graph

The fourth trace differs from the contribution of the backtracking
walks by a multiple of eight.  We count the two orderings of each
opposite pair of a four-cycle and the exchange of the pairs.
-/

namespace Book.EvenBalance
open Finset Matrix
variable {X : Type} [Fintype X]

/-- A symmetric zero-one matrix with zero diagonal and constant row sum. -/
structure Graph (A : Matrix X X ℤ) (k : ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  zero : ∀ i, A i i = 0
  bit : ∀ i j, A i j = 0 ∨ A i j = 1
  degree : ∀ i, (∑ j, A i j) = k

private theorem twice (f : X → X → ℤ) (s : ∀ i j, f i j = f j i)
    (z : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
      2 * ∑ i, ∑ j, if Fintype.equivFin X i < Fintype.equivFin X j then f i j else 0 := by
  let e := Fintype.equivFin X
  let g (i j : X) := if e i < e j then f i j else 0
  have h (i j : X) : f i j = g i j + g j i := by
    rcases lt_trichotomy (e i) (e j) with u|u|u
    · simp [g,u,not_lt.mpr u.le]
    · have := e.injective u
      subst j
      simp [g,z]
    · simp [g,u,not_lt.mpr u.le,s i j]
  calc
    _ = (∑ i, ∑ j, g i j) + ∑ i, ∑ j, g j i := by
      simp_rw [h, sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun i j => g j i),two_mul]

private theorem eight (f : X → X → X → X → ℤ)
    (s : ∀ i j a b, f i j a b = f j i a b)
    (z : ∀ i a b, f i i a b = 0)
    (r : ∀ i j a b, f i j a b = f a b i j)
    (d : ∀ i j, f i j i j = 0) :
    ∃ u : ℤ, (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = 8*u := by
  let e := Fintype.equivFin X
  let g (p q : X × X) : ℤ :=
    if e p.1 < e p.2 then if e q.1 < e q.2 then f p.1 p.2 q.1 q.2 else 0 else 0
  have gs (p q : X × X) : g p q = g q p := by
    by_cases u : e p.1 < e p.2 <;> by_cases v : e q.1 < e q.2 <;>
      simp [g,u,v,r p.1 p.2 q.1 q.2]
  have gz (p : X × X) : g p p = 0 := by simp [g,d]
  have a (i j : X) :
      (if e i < e j then ∑ a, ∑ b, f i j a b else 0) =
        2 * ∑ a, ∑ b, g (i,j) (a,b) := by
    by_cases l : e i < e j
    · have q := twice (f i j)
        (fun a b => by rw [r i j a b,s a b,r b a])
        (fun a => by rw [r,z])
      simpa [g,l,e] using q
    simp [g,l]
  have w := twice (fun i j => ∑ a, ∑ b, f i j a b)
    (fun i j => by simp_rw [s i j]) (fun i => by simp [z])
  rw [w]
  change ∃ u : ℤ, 2 * (∑ i, ∑ j, if e i < e j then ∑ a, ∑ b, f i j a b else 0) = 8*u
  refine ⟨∑ i, ∑ j, if Fintype.equivFin (X × X) i < Fintype.equivFin (X × X) j
    then g i j else 0, ?_⟩
  have t := twice g gs gz
  have w' : (∑ i, ∑ j, ∑ a, ∑ b, g (i,j) (a,b)) = ∑ p, ∑ q, g p q := by
    simp_rw [Fintype.sum_prod_type]
  simp only [a,← mul_sum]
  rw [w',t]
  ring

variable {A : Matrix X X ℤ} {k : ℤ}

theorem Graph.square (h : Graph A k) (i j : X) :
    (A*A) i j = ∑ a, A i a * A j a := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun a _ => by rw [h.symm a j]

theorem Graph.square_symm (h : Graph A k) (i j : X) :
    (A*A) i j = (A*A) j i := by
  rw [h.square,h.square j]
  exact sum_congr rfl fun a _ => mul_comm _ _

theorem Graph.square_diag (h : Graph A k) (i : X) : (A*A) i i = k := by
  rw [h.square,← h.degree i]
  exact sum_congr rfl fun a _ => by rcases h.bit i a with l|l <;> simp [l]

theorem Graph.square_sum (h : Graph A k) (i : X) :
    (∑ j, (A*A) i j) = k*k := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [← mul_sum,h.degree]
  rw [← sum_mul,h.degree]

theorem Graph.first (h : Graph A k) : A.trace = 0 := by
  simp [Matrix.trace,Matrix.diag,h.zero]

theorem Graph.second (h : Graph A k) : (A*A).trace = Fintype.card X * k := by
  simp [Matrix.trace, Matrix.diag,h.square_diag]

theorem Graph.third (h : Graph A k) : ∃ t : ℤ, (A*(A*A)).trace = 2*t := by
  let g i j := A i j * (A*A) j i
  have s (i j : X) : g i j = g j i := by
    simp only [g,h.symm i j,h.square_symm j i]
  have w := twice g s (by simp [g,h.zero])
  exact ⟨_,w⟩

theorem Graph.fourth (h : Graph A k) :
    ∃ t : ℤ, ((A*A)*(A*A)).trace = Fintype.card X * k * (2*k-1) + 8*t := by
  classical
  let P i j a := A i a * A j a
  let f (i j a b : X) : ℤ :=
    if i=j then 0 else if a=b then 0 else P i j a * P i j b
  have s (i j a b : X) : f i j a b = f j i a b := by
    simp only [f,P,eq_comm (a := i) (b := j),mul_comm (A i a) (A j a),mul_comm (A i b) (A j b)]
  have r (i j a b : X) : f i j a b = f a b i j := by
    by_cases u : i=j
    · simp [f,u]
    by_cases v : a=b
    · simp [f,v]
    simp only [f,u,v,↓reduceIte,P,h.symm i a,h.symm i b,h.symm j a,h.symm j b]
    ring
  have d (i j : X) : f i j i j = 0 := by simp [f,P,h.zero]
  obtain ⟨u,hu⟩ := eight f s (by simp [f]) r d
  have row (i j : X) : (∑ a, ∑ b, f i j a b) =
      (A*A) i j * (A*A) j i - (A*A) i j - if i=j then k*k-k else 0 := by
    by_cases t : i=j
    · subst j
      simp [f,h.square_diag]
    have u (a b : X) : f i j a b = P i j a * P i j b -
        if a=b then P i j a else 0 := by
      by_cases c : a=b
      · subst b
        rcases h.bit i a with l|l <;> rcases h.bit j a with m|m <;> simp [f,t,P,l,m]
      simp [f,t,c]
    rw [h.square_symm j i,ite_eq_right t,sub_zero,h.square]
    simp only [u,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← mul_sum,← sum_mul,P]
  refine ⟨u,?_⟩
  change (∑ i, ((A*A)*(A*A)) i i) = _
  have z (i : X) : (∑ j, ∑ a, ∑ b, f i j a b) =
      ((A*A)*(A*A)) i i - k*k - (k*k-k) := by
    simp only [row,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,h.square_sum]
    rw [Matrix.mul_apply]
  simp only [z,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hu
  linarith

end Book.EvenBalance

/-! ## EvenBalanceTrace -/

/-!
# Trace differences for an intertwining map

For two intertwined operators, their power traces differ by the
contributions on the cokernel and the kernel.  We realize the cokernel
on a complement to avoid any choice of eigenvalues.
-/

noncomputable section
namespace Book.EvenBalance
open Module LinearMap
variable {X Y U : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U]
  [Module ℚ X] [Module ℚ Y] [Module ℚ U]

private theorem through (A : End ℚ X) (T : End ℚ Y) (f : Y →ₗ[ℚ] X)
    (link : ∀ y, A (f y) = f (T y)) (k : ℕ) (y : Y) :
    (A^k) (f y) = f ((T^k) y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    change (A^k) (A (f y)) = f ((T^k) (T y))
    rw [link,ih]

variable [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y] [FiniteDimensional ℚ U]

private theorem parts (A : End ℚ X) (T : End ℚ Y) (D : End ℚ U)
    (i : Y →ₗ[ℚ] X) (l : X →ₗ[ℚ] Y) (g : X →ₗ[ℚ] U) (r : U →ₗ[ℚ] X)
    (li : ∀ y, l (i y) = y) (gr : ∀ u, g (r u) = u)
    (split : ∀ x, i (l x) + r (g x) = x)
    (left : ∀ y, A (i y) = i (T y)) (right : ∀ x, D (g x) = g (A x)) (k : ℕ) :
    trace ℚ X (A^k) = trace ℚ Y (T^k) + trace ℚ U (D^k) := by
  have e : A^k = ((A^k) ∘ₗ i) ∘ₗ l + ((A^k) ∘ₗ r) ∘ₗ g := by
    apply LinearMap.ext
    intro x
    change (A^k) x = (A^k) (i (l x)) + (A^k) (r (g x))
    rw [← map_add,split]
  have a : l ∘ₗ ((A^k) ∘ₗ i) = T^k := by
    apply LinearMap.ext
    intro y
    change l ((A^k) (i y)) = _
    rw [through A T i left,li]
  have d : g ∘ₗ ((A^k) ∘ₗ r) = D^k := by
    apply LinearMap.ext
    intro u
    change g ((A^k) (r u)) = _
    rw [← through D A g right,gr]
  rw [e,map_add,trace_comp_comm',trace_comp_comm' g,a,d]

private theorem inside (A : End ℚ X) (T : End ℚ Y) (f : Y →ₗ[ℚ] X)
    (inj : Function.Injective f) (link : ∀ y, A (f y) = f (T y)) :
    ∃ (W : Submodule ℚ X) (D : End ℚ W), ∀ k : ℕ,
      trace ℚ X (A^k) = trace ℚ Y (T^k) + trace ℚ W (D^k) := by
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr inj)
  have li (y : Y) : l (f y) = y := DFunLike.congr_fun hl y
  let g : X →ₗ[ℚ] l.ker := (LinearMap.id - f ∘ₗ l).codRestrict l.ker (by
    intro x
    change l (x - f (l x)) = 0
    rw [map_sub,li,sub_self])
  let D := g ∘ₗ A ∘ₗ l.ker.subtype
  refine ⟨l.ker,D,parts A T D f l g l.ker.subtype li ?_ ?_ link ?_⟩
  · intro u
    apply Subtype.ext
    change (u:X) - f (l u) = u
    rw [show l u = 0 from u.property,map_zero,sub_zero]
  · intro x
    change f (l x) + (x - f (l x)) = x
    abel
  · intro x
    have z (y : Y) : g (f y) = 0 := by
      apply Subtype.ext
      change f y - f (l (f y)) = 0
      rw [li,sub_self]
    change g (A (x - f (l x))) = g (A x)
    rw [map_sub,link,map_sub,z,sub_zero]

private theorem onto (A : End ℚ X) (D : End ℚ U) (g : X →ₗ[ℚ] U)
    (sur : Function.Surjective g) (right : ∀ x, D (g x) = g (A x)) :
    ∃ T : End ℚ g.ker, (∀ y : g.ker, (T y : X) = A y) ∧ ∀ k : ℕ,
      trace ℚ X (A^k) = trace ℚ g.ker (T^k) + trace ℚ U (D^k) := by
  obtain ⟨r,hr⟩ := g.exists_rightInverse_of_surjective (range_eq_top.mpr sur)
  have gr (u : U) : g (r u) = u := DFunLike.congr_fun hr u
  have closed (x : X) (hx : x ∈ g.ker) : A x ∈ g.ker := by
    change g (A x) = 0
    rw [← right,show g x=0 from hx,map_zero]
  let T := A.restrict closed
  let l : X →ₗ[ℚ] g.ker := (LinearMap.id - r ∘ₗ g).codRestrict g.ker (by
    intro x
    change g (x - r (g x)) = 0
    rw [map_sub,gr,sub_self])
  refine ⟨T,fun _ => rfl,parts A T D g.ker.subtype l g r ?_ gr ?_ (fun _ => rfl) right⟩
  · intro u
    apply Subtype.ext
    change (u:X) - r (g u) = u
    rw [show g u = 0 from u.property,map_zero,sub_zero]
  · intro x
    change (x - r (g x)) + r (g x) = x
    abel

/-- The difference is a trace on a complement minus a trace on the kernel. -/
theorem trace_gap (A : End ℚ X) (T : End ℚ Y) (f : Y →ₗ[ℚ] X)
    (link : ∀ y, A (f y) = f (T y)) :
    ∃ (W : Submodule ℚ X) (D : End ℚ W) (H : End ℚ f.ker),
      (∀ y : f.ker, (H y : Y) = T y) ∧ ∀ k : ℕ,
      trace ℚ X (A^k) - trace ℚ Y (T^k) =
        trace ℚ W (D^k) - trace ℚ f.ker (H^k) := by
  have stable (x : X) (hx : x ∈ f.range) : A x ∈ f.range := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨T y,(link y).symm⟩
  let B := A.restrict stable
  obtain ⟨W,D,hD⟩ := inside A B f.range.subtype Subtype.val_injective (fun _ => rfl)
  have total := onto T B f.rangeRestrict (surjective_rangeRestrict f)
    (fun y => Subtype.ext (link y))
  rw [ker_rangeRestrict] at total
  obtain ⟨H,hH,e⟩ := total
  refine ⟨W,D,H,hH,fun k => ?_⟩
  rw [hD,e]
  ring

end Book.EvenBalance

/-! ## EvenBalanceNewton -/

/-!
# A fourth-order trace relation in dimensions two and three

We expand the polynomial on small matrices directly. No assumptions about
diagonalizability or the splitting field of a characteristic polynomial are needed.
-/

noncomputable section
namespace Book.EvenBalance
open LinearMap Module

set_option maxHeartbeats 3800000 in
private theorem m2 (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M.trace ^ 4 - 6 * M.trace ^ 2 * (M ^ 2).trace + 3 * (M ^ 2).trace ^ 2 +
      8 * M.trace * (M ^ 3).trace - 6 * (M ^ 4).trace = 0 := by
  rw [show M ^ 4 = M ^ 2 * M ^ 2 by rw [← pow_add],
    show M ^ 3 = M * M ^ 2 by rw [← pow_succ'], pow_two M]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 3800000 in
private theorem m3 (M : Matrix (Fin 3) (Fin 3) ℚ) :
    M.trace ^ 4 - 6 * M.trace ^ 2 * (M ^ 2).trace + 3 * (M ^ 2).trace ^ 2 +
      8 * M.trace * (M ^ 3).trace - 6 * (M ^ 4).trace = 0 := by
  rw [show M ^ 4 = M ^ 2 * M ^ 2 by rw [← pow_add],
    show M ^ 3 = M * M ^ 2 by rw [← pow_succ'], pow_two M]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Newton's trace relation when the fourth elementary symmetric function vanishes. -/
theorem small_trace {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (D : End ℚ V) (d : finrank ℚ V = 2 ∨ finrank ℚ V = 3) :
    trace ℚ V D ^ 4 - 6 * trace ℚ V D ^ 2 * trace ℚ V (D ^ 2) +
      3 * trace ℚ V (D ^ 2) ^ 2 + 8 * trace ℚ V D * trace ℚ V (D ^ 3) -
      6 * trace ℚ V (D ^ 4) = 0 := by
  rcases d with d | d
  · let b := finBasisOfFinrankEq ℚ V d
    simp only [trace_eq_matrix_trace ℚ b, ← toMatrix_pow]
    exact m2 _
  · let b := finBasisOfFinrankEq ℚ V d
    simp only [trace_eq_matrix_trace ℚ b, ← toMatrix_pow]
    exact m3 _

end Book.EvenBalance

/-! ## EvenBalanceOdd -/

/-!
# A rational eigenvalue of an integral matrix has odd denominator

Only odd denominator is needed. We clear denominators of an eigenvector and
divide the resulting lattice vector by two until one coordinate is odd.
-/

noncomputable section
namespace Book.EvenBalance
open Finset LinearMap Module

variable {Y : Type} [Fintype Y]

private theorem primitive (U : Matrix Y Y ℤ) (s : ℚ) (j : Y)
    (n : ℕ) (v : Y → ℤ) (hv : v j ≠ 0) (hn : (v j).natAbs = n)
    (h : ∀ i, ∑ l, (U i l : ℚ) * (v l : ℚ) = s * (v i : ℚ)) :
    ∃ a b : ℤ, b % 2 = 1 ∧ (b : ℚ) * s = a := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases w : ∃ i, v i % 2 = 1
    · obtain ⟨i,hi⟩ := w
      refine ⟨∑ l, U i l * v l,v i,hi,?_⟩
      push_cast
      rw [h,mul_comm]
    let u := fun i => v i / 2
    have even (i : Y) : 2 * u i = v i := by
      have nw : v i % 2 ≠ 1 := fun e => w ⟨i,e⟩
      dsimp [u]
      omega
    have eq (i : Y) : (2 : ℚ) * (u i : ℚ) = (v i : ℚ) := by exact_mod_cast even i
    have hj := even j
    refine ih (u j).natAbs (by omega) u (by omega) rfl ?_
    intro i
    have small : (2 : ℚ) * ∑ l, (U i l : ℚ) * (u l : ℚ) =
        ∑ l, (U i l : ℚ) * (v l : ℚ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      rw [mul_left_comm,eq]
    rw [h] at small
    rw [← eq i] at small
    linarith

/-- Clear denominators in any rational eigenvector. -/
theorem odd_denominator (U : Matrix Y Y ℤ) (s : ℚ) (x : Y → ℚ) (hx : x ≠ 0)
    (link : ∀ i, ∑ l, (U i l : ℚ) * x l = s * x i) :
    ∃ a b : ℤ, b % 2 = 1 ∧ (b : ℚ) * s = a := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  let m := ∏ i, (x i).den
  have pm : 0 < m := prod_pos (fun i _ => Rat.den_pos (x i))
  have nz : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt pm
  have int (i : Y) : ∃ t : ℤ, (t : ℚ) = (m : ℚ) * x i := by
    have dv : (x i).den ∣ m := dvd_prod_of_mem (fun j => (x j).den) (mem_univ i)
    obtain ⟨r,hr⟩ := dv
    refine ⟨(r:ℤ) * (x i).num,?_⟩
    rw [hr]
    push_cast
    rw [mul_comm ((x i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose v hv using int
  have zn : v j ≠ 0 := by
    intro z
    have e := hv j
    rw [z,Int.cast_zero] at e
    exact mul_ne_zero nz hj e.symm
  refine primitive U s j _ v zn rfl ?_
  intro i
  simp only [hv]
  calc
    _ = (m : ℚ) * ∑ l, (U i l : ℚ) * x l := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [link]; ring

/-- Except on the zero space, any action on a line gives an eigenvector. -/
theorem tiny_kernel {W : Submodule ℚ (Y → ℚ)} (U : Matrix Y Y ℤ) (H : End ℚ W)
    (dim : finrank ℚ W ≤ 1)
    (h : ∀ y : W, ∀ i, ∑ l, (U i l : ℚ) * (y : Y → ℚ) l = (H y : Y → ℚ) i) :
    ∃ (s : ℚ) (a b : ℤ), b % 2 = 1 ∧ (b : ℚ) * s = a ∧
      ∀ m : ℕ, 0 < m → trace ℚ W (H ^ m) = s ^ m := by
  rcases Nat.eq_zero_or_pos (finrank ℚ W) with z | p
  · have := finrank_zero_iff.mp z
    refine ⟨0,0,1,rfl,by simp,fun m hm => ?_⟩
    rw [show H ^ m = 0 from Subsingleton.elim _ _,map_zero,zero_pow hm.ne']
  · have e : finrank ℚ W = 1 := by omega
    obtain ⟨s,hs,_⟩ := existsUnique_eq_smul_id_of_finrank_eq_one e H
    have := nontrivial_of_finrank_pos p
    obtain ⟨y,hy⟩ := exists_ne (0 : W)
    have hn : (y : Y → ℚ) ≠ 0 := fun w => hy (Subtype.ext w)
    have eigen (i : Y) : ∑ l, (U i l : ℚ) * (y : Y → ℚ) l = s * (y : Y → ℚ) i := by
      rw [h y,hs]
      rfl
    obtain ⟨a,b,hb,ha⟩ := odd_denominator U s y hn eigen
    refine ⟨s,a,b,hb,ha,fun m _ => ?_⟩
    have hs' : H = s • (1 : End ℚ W) := hs
    rw [hs',smul_pow,one_pow,map_smul,trace_one,e,Nat.cast_one,smul_eq_mul,mul_one]

end Book.EvenBalance
