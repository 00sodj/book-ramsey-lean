import BookRamsey
import BookBalanceWalk
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! ## EvenBalancePowers -/

/-!
# Odd powers of an adjacency matrix

A symmetric integral matrix M with even diagonal has
tr(M²)+tr(M) congruent to the sum of its entries modulo four.
Apply this to odd powers of a regular simple graph.
-/

namespace Book.EvenBalance
open Finset Matrix
variable {X : Type} [Fintype X]

private theorem double_sum (f : X → X → ℤ) (s : ∀ i j, f i j = f j i)
    (z : ∀ i, f i i = 0) : ∃ e : ℤ, ∑ i, ∑ j, f i j = 2 * e := by
  let u := Fintype.equivFin X
  let g (i j : X) := if u i < u j then f i j else 0
  have h (i j : X) : f i j = g i j + g j i := by
    rcases lt_trichotomy (u i) (u j) with v|v|v
    · simp [g,v,not_lt.mpr v.le]
    · have := u.injective v
      subst j
      simp [g,z]
    · simp [g,v,not_lt.mpr v.le,s i j]
  refine ⟨∑ i, ∑ j, g i j,?_⟩
  calc
    _ = (∑ i, ∑ j, g i j) + ∑ i, ∑ j, g j i := by simp_rw [h,sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun i j => g j i),two_mul]

private theorem even_product (x : ℤ) : x*x-x = 2*((x*x-x)/2) := by
  have e : ∃ a : ℤ, x*x-x = 2*a := by
    let t := x / 2
    have h : x = 2*t ∨ x = 2*t+1 := by dsimp [t]; omega
    rcases h with h|h
    · exact ⟨2*t*t-t,by rw [h]; ring⟩
    · exact ⟨2*t*t+t,by rw [h]; ring⟩
  omega

private theorem square_congruent (M : Matrix X X ℤ) (s : ∀ i j, M i j = M j i)
    (d : ∀ i, ∃ a : ℤ, M i i = 2*a) :
    ∃ e : ℤ, (M*M).trace + M.trace = (∑ i, ∑ j, M i j) + 4*e := by
  classical
  choose a ha using d
  let f (i j : X) := if i=j then 0 else (M i j * M i j - M i j)/2
  have sym (i j : X) : f i j = f j i := by simp only [f,s i j,eq_comm (a:=i) (b:=j)]
  obtain ⟨u,hu⟩ := double_sum f sym (by simp [f])
  have form (i j : X) : M i j * M j i - M i j =
      2*f i j + if i=j then 4*a i^2 - M i i else 0 := by
    by_cases h : i=j
    · subst j
      simp [f,ha]
      ring
    simp only [f,h,↓reduceIte,add_zero,s j i]
    exact even_product _
  have part (i : X) : (M*M) i i - ∑ j, M i j =
      2*(∑ j, f i j) + 4*a i^2 - M i i := by
    rw [Matrix.mul_apply,← sum_sub_distrib]
    simp only [form,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte]
    ring
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => part i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hu] at eq
  refine ⟨u + ∑ i, a i^2,?_⟩
  simp only [Matrix.trace,Matrix.diag_apply]
  linarith

variable [DecidableEq X] {A : Matrix X X ℤ} {k : ℤ}

private theorem power_symm (h : Graph A k) (t : ℕ) (i j : X) : (A^t) i j = (A^t) j i := by
  have e : A.transpose = A := Matrix.ext (fun i j => h.symm j i)
  have a : (A^t).transpose = A^t := by rw [Matrix.transpose_pow,e]
  exact congrArg (fun M : Matrix X X ℤ => M j i) a

private theorem power_rows (h : Graph A k) (t : ℕ) (i : X) :
    ∑ j, (A^t) i j = k^t := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ,pow_succ]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum,h.degree,← sum_mul,ih]

private theorem diag_even (h : Graph A k) (t : ℕ) (i : X) :
    ∃ c : ℤ, (A^(2*t+1)) i i = 2*c := by
  let f x y := (A^t) i x * A x y * (A^t) y i
  have s (x y : X) : f x y = f y x := by
    unfold f
    rw [power_symm h t x i,power_symm h t y i,h.symm y x]
    ring
  obtain ⟨u,hu⟩ := double_sum f s (by simp [f,h.zero])
  refine ⟨u,?_⟩
  rw [show 2*t+1 = (t+1)+t by omega,pow_add,pow_succ]
  simp only [Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  exact hu

/-- Odd walks have their partners under reversal. -/
theorem Graph.odd_trace (h : Graph A k) (t : ℕ) :
    ∃ c : ℤ, (A^(2*t+1)).trace = 2*c := by
  choose a ha using diag_even h t
  exact ⟨∑ i, a i, by simp only [Matrix.trace,Matrix.diag_apply,ha,← mul_sum]⟩

/-- Congruence modulo four between traces at an odd index and its double. -/
theorem Graph.paired_trace (h : Graph A k) (t : ℕ) :
    ∃ c : ℤ, (A^(2*(2*t+1))).trace + (A^(2*t+1)).trace =
      Fintype.card X * k^(2*t+1) + 4*c := by
  obtain ⟨u,hu⟩ := square_congruent (A^(2*t+1)) (power_symm h _) (diag_even h t)
  refine ⟨u,?_⟩
  rw [two_mul (2*t+1),pow_add]
  simpa only [power_rows h,sum_const,card_univ,nsmul_eq_mul] using hu

end Book.EvenBalance

/-! ## EvenBalanceParts -/

/-!
# An integral characteristic polynomial on each side of an exact sequence
-/

noncomputable section
namespace Book.EvenBalance
open Module LinearMap Polynomial
variable {X Y U : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U]
  [Module ℚ X] [Module ℚ Y] [Module ℚ U]
  [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y] [FiniteDimensional ℚ U]

theorem char_parts (A : End ℚ X) (T : End ℚ Y) (D : End ℚ U)
    (i : Y →ₗ[ℚ] X) (l : X →ₗ[ℚ] Y) (g : X →ₗ[ℚ] U) (r : U →ₗ[ℚ] X)
    (li : ∀ y, l (i y) = y) (gr : ∀ u, g (r u) = u)
    (split : ∀ x, i (l x) + r (g x) = x)
    (left : ∀ y, A (i y) = i (T y)) (right : ∀ x, D (g x) = g (A x)) :
    A.charpoly = T.charpoly * D.charpoly := by
  classical
  have gi (y : Y) : g (i y) = 0 := by
    have h := congrArg g (split (i y))
    rw [li,map_add,gr] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have lr (u : U) : l (r u) = 0 := by
    have h := congrArg l (split (r u))
    rw [gr,map_add,li] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  let e : (Y × U) ≃ₗ[ℚ] X := LinearEquiv.ofLinearMap (i.coprod r) (l.prod g)
    (LinearMap.ext split) (by
      apply LinearMap.ext
      rintro ⟨y,u⟩
      change (l (i y + r u), g (i y + r u)) = _
      rw [map_add,map_add,li,gr,gi,lr,add_zero,zero_add]
      rfl)
  let b := finBasis ℚ Y
  let c := finBasis ℚ U
  let a := (b.prod c).map e
  let P := toMatrix b b T
  let Q := toMatrix c b (l ∘ₗ A ∘ₗ r)
  let Z := toMatrix c c D
  have eq : toMatrix a a A = Matrix.fromBlocks P Q 0 Z := by
    have ia (j) : a (Sum.inl j) = i (b j) := by
      simp only [a,Basis.map_apply,Basis.prod_apply]
      change i (b j) + r 0 = _
      rw [map_zero,add_zero]
    have ra (j) : a (Sum.inr j) = r (c j) := by
      simp only [a,Basis.map_apply,Basis.prod_apply]
      change i 0 + r (c j) = _
      rw [map_zero,zero_add]
    have la (x : X) (j) : a.repr x (Sum.inl j) = b.repr (l x) j := by
      simp only [a,Basis.map_repr,LinearEquiv.trans_apply,Basis.prod_repr_inl]
      rfl
    have ga (x : X) (j) : a.repr x (Sum.inr j) = c.repr (g x) j := by
      simp only [a,Basis.map_repr,LinearEquiv.trans_apply,Basis.prod_repr_inr]
      rfl
    apply Matrix.ext
    rintro (s|s) (j|j)
    · rw [toMatrix_apply,la,ia,left,li]
      exact (toMatrix_apply b b T s j).symm
    · rw [toMatrix_apply,la,ra]
      exact (toMatrix_apply c b (l ∘ₗ A ∘ₗ r) s j).symm
    · rw [toMatrix_apply,ga,ia,left,gi,map_zero]
      rfl
    · rw [toMatrix_apply,ga,ra,← right,gr]
      exact (toMatrix_apply c c D s j).symm
  rw [← charpoly_toMatrix A a,eq,Matrix.charpoly_fromBlocks_zero₂₁]
  unfold P Z
  rw [charpoly_toMatrix,charpoly_toMatrix]

end Book.EvenBalance

/-! ## EvenBalanceSplit -/

/-!
# Splitting an intertwining map

Record the factors of the characteristic polynomial together with the
power traces, using the same complements for both identities.
-/

noncomputable section
namespace Book.EvenBalance.Factors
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
    (left : ∀ y, A (i y) = i (T y)) (right : ∀ x, D (g x) = g (A x)) :
    A.charpoly = T.charpoly * D.charpoly ∧ ∀ k : ℕ,
    trace ℚ X (A^k) = trace ℚ Y (T^k) + trace ℚ U (D^k) := by
  refine ⟨char_parts A T D i l g r li gr split left right, fun k => ?_⟩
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
    ∃ (W : Submodule ℚ X) (D : End ℚ W), A.charpoly = T.charpoly * D.charpoly ∧ ∀ k : ℕ,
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
    ∃ T : End ℚ g.ker, A.charpoly = T.charpoly * D.charpoly ∧ ∀ k : ℕ,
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
  refine ⟨T,parts A T D g.ker.subtype l g r ?_ gr ?_ (fun _ => rfl) right⟩
  · intro u
    apply Subtype.ext
    change (u:X) - r (g u) = u
    rw [show g u = 0 from u.property,map_zero,sub_zero]
  · intro x
    change (x - r (g x)) + r (g x) = x
    abel

/-- Kernel and cokernel factors, with a single common factor. -/
theorem split_gap (A : End ℚ X) (T : End ℚ Y) (f : Y →ₗ[ℚ] X)
    (link : ∀ y, A (f y) = f (T y)) :
    ∃ (W : Submodule ℚ X) (D : End ℚ W) (H : End ℚ f.ker),
      ∃ M : End ℚ f.range, A.charpoly = M.charpoly * D.charpoly ∧
      T.charpoly = H.charpoly * M.charpoly ∧ ∀ k : ℕ,
      trace ℚ X (A^k) - trace ℚ Y (T^k) =
        trace ℚ W (D^k) - trace ℚ f.ker (H^k) := by
  have stable (x : X) (hx : x ∈ f.range) : A x ∈ f.range := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨T y,(link y).symm⟩
  let B := A.restrict stable
  obtain ⟨W,D,cD,hD⟩ := inside A B f.range.subtype Subtype.val_injective (fun _ => rfl)
  have total := onto T B f.rangeRestrict (surjective_rangeRestrict f)
    (fun y => Subtype.ext (link y))
  rw [ker_rangeRestrict] at total
  obtain ⟨H,hH,e⟩ := total
  refine ⟨W,D,H,B,cD,hH,fun k => ?_⟩
  rw [hD,e]
  ring

end Book.EvenBalance.Factors

/-! ## EvenBalanceLift -/

/-!
# Lifting monic rational factors of integral characteristic polynomials

We include the needed case of integral closedness for the integers.
-/

noncomputable section
namespace Book.EvenBalance.Factors
open Polynomial

private theorem integer_closed : IsIntegrallyClosed ℤ := by
  apply (isIntegrallyClosed_iff ℚ).mpr
  intro x h
  obtain ⟨f,hf,hx⟩ := h
  let p : ℤ[X] := C (x.den:ℤ) * X - C x.num
  have h0 : (x.den:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt x.den_pos
  have h1 : (x.den:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt x.den_pos
  have lc : p.leadingCoeff = x.den := by
    have lt : (C x.num).degree < (C (x.den:ℤ) * X).degree := by
      apply lt_of_le_of_lt degree_C_le
      rw [degree_mul,degree_C h0,degree_X]
      simp
    unfold p
    rw [leadingCoeff_sub_of_degree_lt lt,leadingCoeff_C_mul_X]
  have pr : p.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro z hz
    have d := (C_dvd_iff_dvd_coeff z p).mp hz
    have dn : z ∣ x.num := by simpa [p,coeff_C_mul_X] using d 0
    have dd : z ∣ (x.den:ℤ) := by
      have h := d 1
      simp only [p,coeff_sub,coeff_C_mul_X,coeff_C] at h
      simpa using h
    have hdn : z.natAbs ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr dn
    have hdd : z.natAbs ∣ x.den := by simpa using Int.natAbs_dvd_natAbs.mpr dd
    have w := Nat.dvd_gcd hdn hdd
    rw [x.reduced.gcd_eq_one] at w
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one w)
  have rt : X - C x ∣ f.map (algebraMap ℤ ℚ) := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_map]
    exact hx
  have peq : p.map (algebraMap ℤ ℚ) = C (x.den:ℚ) * (X - C x) := by
    unfold p
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C,mul_sub,← map_mul]
    simp [Rat.den_mul_eq_num]
  have dv : p ∣ f := by
    apply pr.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ)
    rw [peq]
    obtain ⟨q,hq⟩ := rt
    refine ⟨C (x.den:ℚ)⁻¹ * q,?_⟩
    rw [hq]
    calc
      _ = C ((x.den:ℚ) * (x.den:ℚ)⁻¹) * ((X - C x) * q) := by
        rw [mul_inv_cancel₀ h1,map_one,one_mul]
      _ = _ := by rw [map_mul]; ring
  obtain ⟨q,hq⟩ := dv
  have l := hf.leadingCoeff
  rw [hq,leadingCoeff_mul,lc] at l
  have d : (x.den:ℤ) ∣ 1 := ⟨q.leadingCoeff,l.symm⟩
  have one : x.den = 1 := Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr d)
  refine ⟨x.num,?_⟩
  simpa [one] using (Rat.den_mul_eq_num x).symm

/-- All coefficients of a monic rational factor are integral. -/
theorem lift_factor {f : ℤ[X]} {g : ℚ[X]} (hf : f.Monic) (hg : g.Monic)
    (h : g ∣ f.map (Int.castRingHom ℚ)) :
    ∃ p : ℤ[X], p.map (Int.castRingHom ℚ) = g := by
  have := integer_closed
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf h
  rw [hg.leadingCoeff,map_one,mul_one] at hp
  exact ⟨p,hp⟩

end Book.EvenBalance.Factors

/-! ## EvenBalanceEval -/

/-!
# Low-order Newton identities in dimension four

Evaluating the characteristic polynomial at 0 and ±1 isolates the
quadratic and linear coefficients once the trace is known.
-/

noncomputable section
namespace Book.EvenBalance.Factors
open Module LinearMap Polynomial

private theorem det_four (A : Matrix (Fin 4) (Fin 4) ℚ) : A.det =
    (-1) ^ (0:ℕ) * A 0 0 * (
      A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
      A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
      A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1) ^ (1:ℕ) * A 0 1 * (
      A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
      A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1) ^ (2:ℕ) * A 0 2 * (
      A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
      A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1) ^ (3:ℕ) * A 0 3 * (
      A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
      A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
      A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  rfl

set_option maxHeartbeats 3500000 in
theorem eval_square (A : Matrix (Fin 4) (Fin 4) ℚ) :
    (A^2).trace = A.trace^2 + 2 + 2 * eval 0 A.charpoly -
      eval 1 A.charpoly - eval (-1) A.charpoly := by
  rw [pow_two A]
  simp only [Matrix.eval_charpoly,det_four,Matrix.sub_apply,Matrix.scalar_apply,
    Matrix.diagonal_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_four]
  norm_num
  ring

set_option maxHeartbeats 3500000 in
theorem eval_cube (A : Matrix (Fin 4) (Fin 4) ℚ) :
    2*(A^3).trace = -A.trace^3 + 3*A.trace*(A^2).trace +
      3*(eval (-1) A.charpoly - eval 1 A.charpoly - 2*A.trace) := by
  rw [show A^3 = A^2*A by rw [← pow_succ],pow_two A]
  simp only [Matrix.eval_charpoly,det_four,Matrix.sub_apply,Matrix.scalar_apply,
    Matrix.diagonal_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_four]
  norm_num
  ring

end Book.EvenBalance.Factors

/-! ## EvenBalanceMoments -/

/-!
# Power sums of quadratic and quartic factors
-/

noncomputable section
namespace Book.EvenBalance.Factors
open Module LinearMap Polynomial

def two (s b : ℤ) : ℤ[X] := X^2 - C s*X + C b

def four (s b c d : ℤ) : ℤ[X] := X^4 - C s*X^3 + C b*X^2 - C c*X + C d

theorem two_map (s b : ℤ) : (two s b).map (Int.castRingHom ℚ) =
    X^2 - C (s:ℚ)*X + C (b:ℚ) := by
  simp only [two,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,Int.coe_castRingHom]

theorem four_map (s b c d : ℤ) : (four s b c d).map (Int.castRingHom ℚ) =
    X^4 - C (s:ℚ)*X^3 + C (b:ℚ)*X^2 - C (c:ℚ)*X + C (d:ℚ) := by
  simp only [four,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,Int.coe_castRingHom]

/-- Power sums for a quartic. Pad a quadratic with two zero roots. -/
def moment (s b c d : ℤ) : ℕ → ℤ
  | 0 => 4
  | 1 => s
  | 2 => s^2-2*b
  | 3 => s^3-3*s*b+3*c
  | j+4 => s*moment s b c d (j+3) - b*moment s b c d (j+2) +
      c*moment s b c d (j+1) - d*moment s b c d j

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

private theorem tr_one {m : ℕ} [NeZero m] (D : End ℚ V)
    (size : finrank ℚ V = m) :
    trace ℚ V D = -D.charpoly.coeff (m-1) := by
  let b := finBasisOfFinrankEq ℚ V size
  rw [trace_eq_matrix_trace ℚ b,Matrix.trace_eq_neg_charpoly_coeff,Fintype.card_fin,
    charpoly_toMatrix]

private theorem quartic_step (D : End ℚ V) (s b c d : ℤ)
    (eq : D.charpoly = (four s b c d).map (Int.castRingHom ℚ)) (j : ℕ) :
    trace ℚ V (D^(j+4)) = (s:ℚ)*trace ℚ V (D^(j+3)) - b*trace ℚ V (D^(j+2)) +
      c*trace ℚ V (D^(j+1)) - d*trace ℚ V (D^j) := by
  have h := LinearMap.aeval_self_charpoly D
  rw [eq,four_map] at h
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C] at h
  have t := congrArg (fun x : End ℚ V => trace ℚ V (x * D^j)) h
  simp only [add_mul,sub_mul,zero_mul,smul_mul_assoc,← pow_add,← Algebra.smul_def,
    map_add,map_sub,map_zero,map_smul,smul_eq_mul] at t
  rw [Nat.add_comm j 4,Nat.add_comm j 3,Nat.add_comm j 2,pow_succ' D j]
  linarith

private theorem quadratic_step (H : End ℚ V) (s b : ℤ)
    (eq : H.charpoly = (two s b).map (Int.castRingHom ℚ)) (j : ℕ) :
    trace ℚ V (H^(j+2)) = (s:ℚ)*trace ℚ V (H^(j+1)) - b*trace ℚ V (H^j) := by
  have h := LinearMap.aeval_self_charpoly H
  rw [eq,two_map] at h
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C] at h
  have t := congrArg (fun x : End ℚ V => trace ℚ V (x * H^j)) h
  simp only [add_mul,sub_mul,zero_mul,smul_mul_assoc,← pow_add,← Algebra.smul_def,
    map_add,map_sub,map_zero,map_smul,smul_eq_mul] at t
  rw [Nat.add_comm j 2,pow_succ' H j]
  linarith

private theorem quartic_initial (D : End ℚ V) (s b c d : ℤ) (size : finrank ℚ V = 4)
    (eq : D.charpoly = (four s b c d).map (Int.castRingHom ℚ)) :
    trace ℚ V D = s ∧ trace ℚ V (D^2) = (s:ℚ)^2-2*b ∧
      trace ℚ V (D^3) = (s:ℚ)^3-3*s*b+3*c := by
  let a := finBasisOfFinrankEq ℚ V size
  have one : trace ℚ V D = s := by
    rw [tr_one D size,eq,four_map]
    simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    norm_num
  have p := eval_square (toMatrix a a D)
  have q := eval_cube (toMatrix a a D)
  simp only [toMatrix_pow,← trace_eq_matrix_trace,charpoly_toMatrix,eq,four_map,
    eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,one] at p q
  have sq : trace ℚ V (D^2) = (s:ℚ)^2 - 2*b := by rw [p]; ring
  rw [sq] at q
  refine ⟨one,sq,?_⟩
  linear_combination q / 2

/-- Trace powers on the four-dimensional defect space. -/
theorem quartic_moment (D : End ℚ V) (s b c d : ℤ) (size : finrank ℚ V = 4)
    (eq : D.charpoly = (four s b c d).map (Int.castRingHom ℚ)) (j : ℕ) :
    trace ℚ V (D^j) = (moment s b c d j : ℚ) := by
  obtain ⟨one,sq,cu⟩ := quartic_initial D s b c d size eq
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [moment,trace_one,size]
    | 1 => simpa [moment] using one
    | 2 => rw [moment,sq]; push_cast; rfl
    | 3 => rw [moment,cu]; push_cast; rfl
    | j+4 =>
      rw [quartic_step D s b c d eq,moment,ih _ (by omega),ih _ (by omega),
        ih _ (by omega),ih _ (by omega)]
      push_cast
      rfl

/-- Positive trace powers on the two-dimensional kernel. -/
theorem quadratic_moment (H : End ℚ V) (s b : ℤ) (size : finrank ℚ V = 2)
    (eq : H.charpoly = (two s b).map (Int.castRingHom ℚ)) (j : ℕ) (pos : 0 < j) :
    trace ℚ V (H^j) = (moment s b 0 0 j : ℚ) := by
  have one : trace ℚ V H = s := by
    rw [tr_one H size,eq,two_map]
    simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X,coeff_C]
    norm_num
  have sq : trace ℚ V (H^2) = (s:ℚ)^2 - 2*b := by
    have e := quadratic_step H s b eq 0
    norm_num [trace_one,size,one] at e
    rw [e]
    ring
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => omega
    | 1 => simpa [moment] using one
    | 2 => rw [moment,sq]; push_cast; rfl
    | 3 =>
      have e := quadratic_step H s b eq 1
      norm_num [sq,one] at e
      rw [moment,e]
      push_cast
      ring
    | j+4 =>
      rw [quadratic_step H s b eq (j+2),moment,ih _ (by omega) (by omega),
        ih _ (by omega) (by omega)]
      push_cast
      ring

end Book.EvenBalance.Factors
