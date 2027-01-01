import BookRamsey
import BookBalanceWalk
import BookSaturation

/-! ## EvenBalanceRank -/

/-!
# A nullity bound for intertwiners between regular graphs

Two simple k-regular graphs whose orders differ by two cannot be intertwined
by a rational map of nullity zero or one when k is 2 or 3 modulo 4. The fourth
trace constraint and Newton's relation force an impossible congruence.
-/

noncomputable section
namespace Book.EvenBalance
open LinearMap Module

private theorem bad_residue (k u v a b : ℤ) (r : k % 4 = 2 ∨ k % 4 = 3)
    (hb : b % 2 = 1) (e : 4*a*u = 3*b*(k*(k-1)) + 12*b*v) : False := by
  obtain ⟨m,hm⟩ : ∃ m : ℤ, k * (k-1) = 4*m+2 := by
    rcases r with r | r
    · have h : k = 4 * (k / 4) + 2 := by omega
      let j := k / 4
      refine ⟨4*j^2 + 3*j,?_⟩
      change k = 4*j+2 at h
      rw [h]
      ring
    · have h : k = 4 * (k / 4) + 3 := by omega
      let j := k / 4
      refine ⟨4*j^2 + 5*j + 1,?_⟩
      change k = 4*j+3 at h
      rw [h]
      ring
  let t := b / 2
  have ht : b = 2*t + 1 := by dsimp [t]; omega
  have z : 4 * (a*u - 3*b*v - 3*b*m - 3*t - 1) = 2 := by
    rw [hm] at e
    linear_combination e + 6 * ht
  omega

private theorem impossible_trace (k u v : ℤ) (s : ℚ) (a b : ℤ) (r : k % 4 = 2 ∨ k % 4 = 3)
    (hb : b % 2 = 1) (ha : (b : ℚ) * s = a)
    (e : s^4 - 6*s^2*(s^2 + 2*k) + 3*(s^2 + 2*k)^2 +
      8*s*(s^3 + 2*u) - 6*(s^4 + 2*k*(2*k-1) + 8*v) = 0) : False := by
  apply bad_residue k u v a b r hb
  have z : 4 * (a:ℚ) * u = 3*b*((k:ℚ)*(k-1)) + 12*b*v := by
    linear_combination (b:ℚ) / 4 * e - 4 * (u:ℚ) * ha
  exact_mod_cast z

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The rational operator attached to a rectangular integral matrix. -/
def operator (B : Matrix X Y ℤ) : (Y → ℚ) →ₗ[ℚ] (X → ℚ) :=
  Matrix.toLin' (B.map (Int.castRingHom ℚ))

omit [Fintype X] [DecidableEq X] in
theorem operator_apply (B : Matrix X Y ℤ) (x : Y → ℚ) (i : X) :
    operator B x i = ∑ j, (B i j : ℚ) * x j := rfl

private theorem tr_int (R : Matrix X X ℤ) (j : ℕ) :
    trace ℚ (X → ℚ) ((operator R)^j) = ((R^j).trace : ℚ) := by
  unfold operator
  rw [← Matrix.toLin'_pow,← Matrix.map_pow,trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X),
    LinearMap.toMatrix_eq_toMatrix']
  let M := (R^j).map (Int.castRingHom ℚ)
  change ((Matrix.toLin'.symm) (Matrix.toLin' M)).trace = _
  rw [LinearEquiv.symm_apply_apply]
  simp [M,Matrix.trace]

private theorem pow3 (R : Matrix X X ℤ) : R^3 = R*(R*R) := by
  rw [show R^3 = R*R^2 by rw [← pow_succ'], pow_two]

private theorem pow4 (R : Matrix X X ℤ) : R^4 = (R*R)*(R*R) := by
  rw [show R^4 = R^2*R^2 by rw [← pow_add], pow_two]

/-- No map with nullity at most one intertwines these two adjacency matrices. -/
theorem kernel_bound {R : Matrix X X ℤ} {U : Matrix Y Y ℤ} {k : ℤ}
    (hr : Graph R k) (hu : Graph U k) (r : k % 4 = 2 ∨ k % 4 = 3)
    (sizes : Fintype.card X = Fintype.card Y + 2)
    (f : (Y → ℚ) →ₗ[ℚ] (X → ℚ)) (link : ∀ y, operator R (f y) = f (operator U y)) :
    2 ≤ finrank ℚ f.ker := by
  by_contra bad
  have low : finrank ℚ f.ker ≤ 1 := by omega
  obtain ⟨W,D,H,hy,eq⟩ := trace_gap _ _ f link
  obtain ⟨s,a,b,hb,ha,ht⟩ := tiny_kernel U H (by omega) (by
    intro y i
    rw [hy]
    rfl)
  have sizes' : finrank ℚ W = finrank ℚ f.ker + 2 := by
    have e := eq 0
    simp only [pow_zero,trace_one,finrank_pi,sizes] at e
    have q : (finrank ℚ W : ℚ) = ((finrank ℚ f.ker + 2 : ℕ) : ℚ) := by
      push_cast at e ⊢
      linarith
    exact_mod_cast q
  have newton := small_trace D (by omega)
  have d (m : ℕ) (hm : 0 < m) : trace ℚ W (D ^ m) =
      s ^ m + ((R^m).trace : ℚ) - ((U^m).trace : ℚ) := by
    have e := eq m
    rw [ht _ hm,tr_int,tr_int] at e
    linarith
  have d1 : trace ℚ W D = s := by
    simpa only [pow_one,hr.first,hu.first,Int.cast_zero,add_zero,sub_zero] using d 1 (by decide)
  have d2 : trace ℚ W (D^2) = s^2 + 2*k := by
    rw [d _ (by decide),pow_two R,pow_two U,hr.second,hu.second,sizes]
    push_cast
    ring
  obtain ⟨u,hu'⟩ := hr.third
  obtain ⟨t,ht'⟩ := hu.third
  have d3 : trace ℚ W (D^3) = s^3 + 2*((u-t:ℤ):ℚ) := by
    rw [d _ (by decide),pow3,pow3,hu',ht']
    push_cast
    ring
  obtain ⟨v,hv⟩ := hr.fourth
  obtain ⟨w,hw⟩ := hu.fourth
  have d4 : trace ℚ W (D^4) = s^4 + 2*k*(2*k-1) + 8*((v-w:ℤ):ℚ) := by
    rw [d _ (by decide),pow4,pow4,hv,hw,sizes]
    push_cast
    ring
  rw [d1,d2,d3,d4] at newton
  exact impossible_trace k (u-t) (v-w) s a b r hb ha newton

theorem kernel_bound_matrix {R : Matrix X X ℤ} {U : Matrix Y Y ℤ} {k : ℤ}
    (hr : Graph R k) (hu : Graph U k) (r : k % 4 = 2 ∨ k % 4 = 3)
    (sizes : Fintype.card X = Fintype.card Y + 2)
    (B : Matrix X Y ℤ) (link : R * B = B * U) :
    2 ≤ finrank ℚ (operator B).ker := by
  apply kernel_bound hr hu r sizes
  intro y
  unfold operator
  rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,← Matrix.map_mul,
    ← Matrix.map_mul,link]

end Book.EvenBalance

/-! ## EvenBalanceGram -/

/-!
# A balanced rectangular cut in a regular witness

The red graph on the larger side and the blue graph on the smaller side
have the same valency.  Nonpositivity of mixed inner products gives an
entrywise inequality whose row sums vanish.  Thus the signed cut and
the unsigned colour incidences intertwine the two adjacency matrices.
-/

namespace Book.EvenBalance
open Finset Sum
variable {X : Type} [Fintype X]

private theorem internal (Q : X → X → ℤ) (k : ℤ)
    (h : Valid Q) (d : ∀ i, Q i i = 0)
    (rows : ∀ i, row Q i = Fintype.card X - 1 - 2*k) :
    ∃ A : Matrix X X ℤ, Graph A k ∧ ∀ i, ∀ v : X → ℤ,
      (∑ j, Q i j * v j) = (∑ j, v j) - v i - 2 * (∑ j, A i j * v j) := by
  classical
  let A : Matrix X X ℤ := Matrix.of fun i j => if Q i j = -1 then 1 else 0
  have form (i j : X) : Q i j = 1 - (if i = j then 1 else 0) - 2 * A i j := by
    by_cases z : i = j
    · subst j
      simp [A,d]
    rcases h.2 i j z with q | q <;> norm_num [A,q,z]
  have val (i : X) (v : X → ℤ) :
      (∑ j, Q i j * v j) = (∑ j, v j) - v i - 2 * (∑ j, A i j * v j) := by
    simp only [form,sub_mul,one_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,↓reduceIte,mul_assoc,← mul_sum]
  refine ⟨A,⟨?_,?_,?_,?_⟩,val⟩
  · intro i j
    simp only [A,Matrix.of_apply,h.1 i j]
  · intro i
    simp [A,d]
  · intro i j
    simp only [A,Matrix.of_apply]
    split <;> simp
  · intro i
    have e := val i (fun _ => 1)
    have g := rows i
    unfold row at g
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at e
    omega

variable {Y : Type} [Fintype Y]

/-- Mixed block, with the convention that blue is positive. -/
def block (K : X ⊕ Y → X ⊕ Y → ℤ) : Matrix X Y ℤ :=
  Matrix.of fun i j => K (inl i) (inr j)

/-- Row and column sums of the signed block vanish. -/
structure Balanced (K : X ⊕ Y → X ⊕ Y → ℤ) : Prop where
  rows : ∀ i, ∑ j, block K i j = 0
  cols : ∀ j, ∑ i, block K i j = 0

variable {K : X ⊕ Y → X ⊕ Y → ℤ} {n : ℕ}

private theorem left_graph (h : Saturation.Regular K n)
    (b : Balanced K) (x : Fintype.card X = 2*n) :
    ∃ R : Matrix X X ℤ, Graph R (n-1 : ℤ) ∧ ∀ i, ∀ v : X → ℤ,
      (∑ j, K (inl i) (inl j) * v j) =
        (∑ j, v j) - v i - 2 * (∑ j, R i j * v j) := by
  apply internal (fun i j => K (inl i) (inl j))
  · exact ⟨fun _ _ => h.valid.1 _ _,fun _ _ z =>
      h.valid.2 _ _ (fun e => z (Sum.inl.inj e))⟩
  · exact fun _ => h.diag _
  · intro i
    have s := h.rows (inl i)
    rw [row,Fintype.sum_sum_type] at s
    have f : ∑ j, K (inl i) (inr j) = 0 := b.rows i
    change (∑ z, K (inl i) (inl z)) = _
    omega

private theorem right_graph (h : Saturation.Regular K n)
    (b : Balanced K) (y : Fintype.card Y + 2 = 2*n) :
    ∃ U : Matrix Y Y ℤ, Graph U (n-1 : ℤ) ∧ ∀ i, ∀ v : Y → ℤ,
      (∑ j, -K (inr i) (inr j) * v j) =
        (∑ j, v j) - v i - 2 * (∑ j, U i j * v j) := by
  apply internal (fun i j => -K (inr i) (inr j))
  · refine ⟨fun _ _ => congrArg Neg.neg (h.valid.1 _ _),?_⟩
    intro i j z
    rcases h.valid.2 (inr i) (inr j) (fun e => z (Sum.inr.inj e)) with t|t <;>
      simp [Sign,t]
  · intro i
    rw [h.diag,neg_zero]
  · intro i
    have s := h.rows (inr i)
    rw [row,Fintype.sum_sum_type] at s
    have f : ∑ j, K (inr i) (inl j) = 0 := by
      simp_rw [h.valid.1 (inr i) (inl _)]
      exact b.cols i
    rw [row,sum_neg_distrib]
    omega

/-- In particular, every edge of the cut is saturated. -/
theorem Balanced.intertwine (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n) :
    ∃ (R : Matrix X X ℤ) (U : Matrix Y Y ℤ),
      Graph R (n-1 : ℤ) ∧ Graph U (n-1 : ℤ) ∧ R * block K = block K * U ∧
        ∀ i j, dot K (inl i) (inr j) = 0 := by
  obtain ⟨R,hr,L⟩ := left_graph h b x
  obtain ⟨U,hu,T⟩ := right_graph h b y
  let B := block K
  let g i j := (B * U) i j - (R * B) i j
  have mixed (i : X) (j : Y) : dot K (inl i) (inr j) = 2 * g i j := by
    have l := L i (fun a => B a j)
    have t := T j (fun a => B i a)
    rw [show ∑ a, B a j = 0 from b.cols j] at l
    rw [show ∑ a, B i a = 0 from b.rows i] at t
    have eq : (B * U) i j = ∑ a, U j a * B i a := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro a _
      rw [hu.symm a j,mul_comm]
    have part : dot K (inl i) (inr j) =
        (∑ a, K (inl i) (inl a) * B a j) - (∑ a, -K (inr j) (inr a) * B i a) := by
      rw [dot,Fintype.sum_sum_type]
      simp_rw [h.valid.1 (inr j) (inl _),neg_mul,sum_neg_distrib,sub_neg_eq_add]
      congr 1
      apply sum_congr rfl
      intro a _
      exact mul_comm _ _
    unfold g
    rw [part,l,t,eq,Matrix.mul_apply]
    ring
  have neg (i : X) (j : Y) : g i j ≤ 0 := by
    have a := h.off (inl i) (inr j) (by simp)
    rw [mixed] at a
    omega
  have rowg (i : X) : ∑ j, g i j = 0 := by
    have a : ∑ j, (B * U) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum,hu.degree,← sum_mul,show ∑ j, B i j = 0 from b.rows i,zero_mul]
    have c : ∑ j, (R * B) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum,show ∀ i, ∑ j, B i j = 0 from b.rows,mul_zero,sum_const_zero]
    rw [show (∑ j, g i j) = (∑ j, (B * U) i j) - ∑ j, (R * B) i j from
      sum_sub_distrib _ _,a,c,sub_self]
  have flat (i : X) (j : Y) : g i j = 0 :=
    (sum_eq_zero_iff_of_nonpos (s := univ) (f := g i) (fun j _ => neg i j)).mp
      (rowg i) j (mem_univ _)
  refine ⟨R,U,hr,hu,?_,fun i j => by rw [mixed,flat,mul_zero]⟩
  exact Matrix.ext (fun i j => (sub_eq_zero.mp (flat i j)).symm)

end Book.EvenBalance

/-! ## EvenBalance -/

/-!
# Rank bounds across balanced cuts

Split a regular witness into parts of sizes 2n and 2n-2. If each vertex
sees equally many edges of each colour across the cut, and n is 0 or 3
modulo 4, the signed cut matrix has rational nullity at least three.
The blue incidence matrix has rational nullity at least two.
-/

noncomputable section
namespace Book.EvenBalance
open Finset LinearMap Module

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  {K : X ⊕ Y → X ⊕ Y → ℤ} {n : ℕ}

/-- Unsigned incidence of the blue edges across the cut. -/
def blue (K : X ⊕ Y → X ⊕ Y → ℤ) : Matrix X Y ℤ :=
  Matrix.of fun i j => if block K i j = 1 then 1 else 0

private def shift (B : Matrix X Y ℤ) : Matrix X Y ℤ :=
  B + Matrix.of (fun _ _ => 1)

omit [Fintype X] in
private theorem shift_apply (B : Matrix X Y ℤ) (v : Y → ℚ) (i : X) :
    operator (shift B) v i = operator B v i + ∑ j, v j := by
  simp [operator_apply,shift,add_mul,sum_add_distrib]

private theorem shift_blue (h : Saturation.Regular K n) :
    (operator (shift (block K))).ker = (operator (blue K)).ker := by
  have entry (i : X) (j : Y) : shift (block K) i j = 2 * blue K i j := by
    have s : Sign (block K i j) := h.valid.2 (.inl i) (.inr j) (by simp)
    rcases s with z | z <;> norm_num [shift,blue,z]
  have eq (v : Y → ℚ) (i : X) :
      operator (shift (block K)) v i = 2 * operator (blue K) v i := by
    rw [operator_apply,operator_apply,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [entry]
    push_cast
    ring
  apply Submodule.ext
  intro v
  simp only [mem_ker,funext_iff,eq,Pi.zero_apply,mul_eq_zero]
  norm_num

private theorem shift_ker (B : Matrix X Y ℤ)
    (r : ∀ i, ∑ j, B i j = 0) (c : ∀ j, ∑ i, B i j = 0)
    (px : 0 < Fintype.card X) (py : 0 < Fintype.card Y) :
    (operator (shift B)).ker < (operator B).ker := by
  have col (v : Y → ℚ) : ∑ i, operator B v i = 0 := by
    simp only [operator_apply]
    rw [sum_comm]
    simp only [← sum_mul,← Int.cast_sum,c,Int.cast_zero,zero_mul,sum_const_zero]
  constructor
  · intro v hv
    have eq : operator (shift B) v = 0 := hv
    have s := congrArg (fun w : X → ℚ => ∑ i, w i) eq
    simp only [shift_apply,sum_add_distrib,col,zero_add,Pi.zero_apply,sum_const,
      card_univ,nsmul_eq_mul,mul_zero] at s
    have qx : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt px
    have z := (mul_eq_zero.mp s).resolve_left qx
    apply mem_ker.mpr
    funext i
    have e := congrFun eq i
    rwa [shift_apply,z,add_zero] at e
  · intro rev
    let v := fun _ : Y => (1 : ℚ)
    have flat : operator B v = 0 := by
      funext i
      simp only [operator_apply,v,mul_one,← Int.cast_sum,r,Int.cast_zero,Pi.zero_apply]
    have eq : operator (shift B) v = 0 := rev (mem_ker.mpr flat)
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp px
    have e := congrFun eq i
    have qy : (Fintype.card Y : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt py
    simp [shift_apply,flat,v,qy] at e

omit [DecidableEq Y] in
private theorem shift_link {R : Matrix X X ℤ} {U : Matrix Y Y ℤ}
    {k : ℤ} (hr : Graph R k) (hu : Graph U k) (B : Matrix X Y ℤ)
    (eq : R * B = B * U) : R * shift B = shift B * U := by
  unfold shift
  rw [Matrix.mul_add,Matrix.add_mul,eq]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,Matrix.of_apply,mul_one,one_mul,hr.degree]
  simp_rw [hu.symm _ j]
  exact (hu.degree j).symm

/-- Joint nullity restriction for the two natural cut matrices. -/
theorem Balanced.nullity (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n)
    (r : n % 4 = 0 ∨ n % 4 = 3) :
    2 ≤ finrank ℚ (operator (blue K)).ker ∧ 3 ≤ finrank ℚ (operator (block K)).ker := by
  classical
  obtain ⟨R,U,hr,hu,eq,_⟩ := b.intertwine h x y
  have small := kernel_bound_matrix hr hu (by omega) (by omega)
    (shift (block K)) (shift_link hr hu _ eq)
  have large := Submodule.finrank_lt_finrank_of_lt
    (shift_ker (block K) b.rows b.cols (by omega) (by omega))
  rw [← shift_blue h]
  exact ⟨small,by omega⟩

/-- Rational ranks of the incidence matrix and of the signed cut matrix. -/
theorem Balanced.rank_bounds (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n)
    (r : n % 4 = 0 ∨ n % 4 = 3) :
    finrank ℚ (operator (blue K)).range ≤ 2*n-4 ∧
    finrank ℚ (operator (block K)).range ≤ 2*n-5 := by
  obtain ⟨a,c⟩ := b.nullity h x y r
  have u := finrank_range_add_finrank_ker (operator (blue K))
  have v := finrank_range_add_finrank_ker (operator (block K))
  rw [finrank_pi] at u v
  omega

/-- At 254 vertices the signed 128-by-126 block has rank at most 123. -/
theorem Balanced.rank_64 (b : Balanced K) (h : Saturation.Regular K 64)
    (x : Fintype.card X = 128) (y : Fintype.card Y = 126) :
    finrank ℚ (operator (blue K)).range ≤ 124 ∧
    finrank ℚ (operator (block K)).range ≤ 123 :=
  b.rank_bounds h x (by omega) (by decide)

end Book.EvenBalance
