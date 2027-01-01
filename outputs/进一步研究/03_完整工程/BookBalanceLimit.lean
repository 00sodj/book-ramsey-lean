import BookRamsey
import BookBalanceTrace
import BookBalance
import Mathlib.Data.Int.ModEq

/-! ## EvenBalanceExtract -/

/-!
# Integral factors of degrees four and two for a kernel of dimension two
-/

noncomputable section
namespace Book.EvenBalance.Factors
open LinearMap Module Polynomial

private theorem nat_degree {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {p : ℤ[X]} {T : End ℚ V} (e : p.map (Int.castRingHom ℚ) = T.charpoly) :
    p.Monic ∧ p.natDegree = finrank ℚ V := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨monic_of_injective inj (by rw [e]; exact T.charpoly_monic),?_⟩
  rw [← natDegree_map_eq_of_injective inj,e,charpoly_natDegree]

private theorem degree_two (p : ℤ[X]) (hp : p.Monic) (hd : p.natDegree = 2) :
    ∃ s b : ℤ, p = two s b := by
  refine ⟨-p.coeff 1,p.coeff 0,?_⟩
  have c := hp.coeff_natDegree
  rw [hd] at c
  have e := p.as_sum_range_C_mul_X_pow
  rw [hd] at e
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,c,map_one,pow_zero,pow_one] at e
  unfold two
  rw [map_neg]
  linear_combination e

private theorem degree_four (p : ℤ[X]) (hp : p.Monic) (hd : p.natDegree = 4) :
    ∃ s b c d : ℤ, p = four s b c d := by
  refine ⟨-p.coeff 3,p.coeff 2,-p.coeff 1,p.coeff 0,?_⟩
  have c := hp.coeff_natDegree
  rw [hd] at c
  have e := p.as_sum_range_C_mul_X_pow
  rw [hd] at e
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,c,map_one,pow_zero,pow_one] at e
  unfold four
  rw [map_neg,map_neg]
  linear_combination e

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private theorem trace_int (R : Matrix X X ℤ) (j : ℕ) :
    trace ℚ (X → ℚ) ((operator R)^j) = ((R^j).trace : ℚ) := by
  unfold operator
  rw [← Matrix.toLin'_pow,← Matrix.map_pow,trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X),
    LinearMap.toMatrix_eq_toMatrix']
  let M := (R^j).map (Int.castRingHom ℚ)
  change ((Matrix.toLin'.symm) (Matrix.toLin' M)).trace = _
  rw [LinearEquiv.symm_apply_apply]
  simp [M,Matrix.trace]

/-- In nullity two, a single integral polynomial accounts for both nondefect parts. -/
theorem extract {R : Matrix X X ℤ} {U : Matrix Y Y ℤ} {k : ℤ}
    (hr : Graph R k) (hu : Graph U k) (sizes : Fintype.card X = Fintype.card Y + 2)
    (f : (Y → ℚ) →ₗ[ℚ] (X → ℚ)) (link : ∀ y, operator R (f y) = f (operator U y))
    (dim : finrank ℚ f.ker = 2) :
    ∃ (m : Polynomial ℤ) (s p b c d : ℤ),
      R.charpoly = m * four s b c d ∧ U.charpoly = two s p * m ∧
      ∀ j : ℕ, 0 < j → (R^j).trace - (U^j).trace =
        moment s b c d j - moment s p 0 0 j := by
  obtain ⟨W,D,H,M,cr,cu,t⟩ := split_gap _ _ f link
  have sz : finrank ℚ W = 4 := by
    have e := t 0
    simp only [pow_zero,trace_one,finrank_pi,sizes,dim] at e
    have w : (finrank ℚ W : ℚ) = 4 := by push_cast at e; linarith
    exact_mod_cast w
  unfold operator at cr cu
  rw [Matrix.charpoly_toLin',Matrix.charpoly_map] at cr cu
  obtain ⟨m,em⟩ := lift_factor R.charpoly_monic M.charpoly_monic ⟨D.charpoly,cr⟩
  obtain ⟨g,eg⟩ := lift_factor R.charpoly_monic D.charpoly_monic
    ⟨M.charpoly,cr.trans (mul_comm _ _)⟩
  obtain ⟨a,ea⟩ := lift_factor U.charpoly_monic H.charpoly_monic ⟨M.charpoly,cu⟩
  obtain ⟨hg,dg⟩ := nat_degree eg
  obtain ⟨ha,da⟩ := nat_degree ea
  obtain ⟨s,b,c,d,rfl⟩ := degree_four g hg (dg.trans sz)
  obtain ⟨v,p,rfl⟩ := degree_two a ha (da.trans dim)
  have diff (j : ℕ) (pos : 0 < j) : (R^j).trace - (U^j).trace =
      moment s b c d j - moment v p 0 0 j := by
    have e := t j
    rw [trace_int,trace_int,quartic_moment D s b c d sz eg.symm,
      quadratic_moment H v p dim ea.symm _ pos] at e
    exact_mod_cast e
  have z := diff 1 (by decide)
  simp only [pow_one,hr.first,hu.first,moment] at z
  have : v = s := by omega
  subst v
  refine ⟨m,s,p,b,c,d,?_,?_,diff⟩
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul,em,eg,cr]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul,em,ea,cu]

end Book.EvenBalance.Factors

/-! ## EvenBalanceResidues -/

/-!
# Congruences for the two residual factors

The graph identities reduce the calculation to 32 cases, corresponding
to the residues of s, p, c and d.  All cases are checked in the kernel.
-/

namespace Book.EvenBalance.Factors

def pairMoment (s b c d p : ℤ) (j : ℕ) :=
    moment s b c d (2*j) - moment s p 0 0 (2*j) +
    (moment s b c d j - moment s p 0 0 j)

private theorem moment_congr {s b c d s' b' c' d' : ℤ}
    (hs : s ≡ s' [ZMOD 4]) (hb : b ≡ b' [ZMOD 4]) (hc : c ≡ c' [ZMOD 4])
    (hd : d ≡ d' [ZMOD 4]) (j : ℕ) :
    moment s b c d j ≡ moment s' b' c' d' j [ZMOD 4] := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [moment,moment]
    | 1 => rw [moment,moment]; exact hs
    | 2 =>
      rw [moment,moment]
      exact (hs.pow 2).sub (hb.mul_left 2)
    | 3 =>
      rw [moment,moment]
      exact ((hs.pow 3).sub ((hs.mul_left 3).mul hb)).add (hc.mul_left 3)
    | j+4 =>
      simp only [moment]
      exact (((hs.mul (ih _ (by omega))).sub (hb.mul (ih _ (by omega)))).add
        (hc.mul (ih _ (by omega)))).sub (hd.mul (ih _ (by omega)))

private theorem pair_congr {s b c d p s' b' c' d' p' : ℤ}
    (hs : s ≡ s' [ZMOD 4]) (hb : b ≡ b' [ZMOD 4]) (hc : c ≡ c' [ZMOD 4])
    (hd : d ≡ d' [ZMOD 4]) (hp : p ≡ p' [ZMOD 4]) (j : ℕ) :
    pairMoment s b c d p j ≡ pairMoment s' b' c' d' p' j [ZMOD 4] := by
  have z : (0:ℤ) ≡ 0 [ZMOD 4] := Int.ModEq.refl _
  exact ((moment_congr hs hb hc hd (2*j)).sub (moment_congr hs hp z z (2*j))).add
    ((moment_congr hs hb hc hd j).sub (moment_congr hs hp z z j))

set_option maxHeartbeats 3200000 in
private theorem table :
    ∀ (a : Fin 2) (u : Fin 4) (v w : Fin 2),
      let s : ℤ := 2*a.val
      let p : ℤ := u.val
      let c : ℤ := 2*v.val
      let d : ℤ := 2*w.val + (1-p%2)
      pairMoment s (p+1) c d p 3 % 4 = 2 →
      pairMoment s (p+1) c d p 5 % 4 = 2 →
      pairMoment s (p+1) c d p 7 % 4 = 2 →
      s = 0 ∧ p % 2 = 1 ∧ c = 0 := by
  decide +kernel

theorem restrict_residues {s b c d p : ℤ}
    (es : s % 2 = 0) (ec : c % 2 = 0)
    (eb : b % 4 = (p+1) % 4) (ed : d % 2 = 1-p%2)
    (h3 : pairMoment s b c d p 3 % 4 = 2)
    (h5 : pairMoment s b c d p 5 % 4 = 2)
    (h7 : pairMoment s b c d p 7 % 4 = 2) :
    s % 4 = 0 ∧ p % 2 = 1 ∧ c % 4 = 0 ∧ d % 2 = 0 := by
  let a : Fin 2 := ⟨(s%4/2).toNat,by omega⟩
  let u : Fin 4 := ⟨(p%4).toNat,by omega⟩
  let v : Fin 2 := ⟨(c%4/2).toNat,by omega⟩
  let w : Fin 2 := ⟨(d%4/2).toNat,by omega⟩
  have hs : s ≡ 2*a.val [ZMOD 4] := by unfold Int.ModEq; dsimp [a]; omega
  have hp : p ≡ u.val [ZMOD 4] := by unfold Int.ModEq; dsimp [u]; omega
  have hc : c ≡ 2*v.val [ZMOD 4] := by unfold Int.ModEq; dsimp [v]; omega
  have hb : b ≡ (u.val : ℤ)+1 [ZMOD 4] := by unfold Int.ModEq; dsimp [u]; omega
  have hd : d ≡ 2*w.val + (1-(u.val:ℤ)%2) [ZMOD 4] := by
    unfold Int.ModEq
    dsimp [w,u]
    omega
  have eq (j : ℕ) := pair_congr hs hb hc hd hp j
  unfold Int.ModEq at eq
  rw [eq] at h3 h5 h7
  have z := table a u v w h3 h5 h7
  dsimp [a,u,v] at z
  omega

end Book.EvenBalance.Factors

/-! ## EvenBalanceLimit -/

/-!
# Residual characteristic factors in nullity two

When the valency is 3 modulo 4, the quartic residual factor is X^4 modulo
two, the quadratic one is X^2+1. This also controls two coefficients
modulo four. In particular the larger graph has even determinant.
-/

noncomputable section
namespace Book.EvenBalance.Factors
open Module LinearMap Polynomial

private theorem first_residues (k s p b c d u v w : ℤ)
    (hk : k % 4 = 3)
    (h2 : moment s b c d 2 - moment s p 0 0 2 = 2*k)
    (h3 : moment s b c d 3 - moment s p 0 0 3 = 2*u)
    (h4 : moment s b c d 4 - moment s p 0 0 4 = 2*k*(2*k-1)+8*v)
    (h5 : moment s b c d 5 - moment s p 0 0 5 = 2*w) :
    b = p-k ∧ s % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 1-p%2 := by
  simp only [moment] at h2 h3 h4 h5
  have hb : b = p-k := by linarith
  subst b
  have g3 : 3*(c+s*k) = 2*u := by linear_combination h3
  have g4 : 4*(d+k*p) = 4*s*(c+s*k) - 2*(k*(k-1)) - 8*v := by
    linear_combination -h4
  have g5 : 5*((s^2-p+k)*(c+s*k) - s*(d+k*p)) = 2*w := by
    linear_combination h5
  obtain ⟨t,ht⟩ : ∃ t : ℤ, c+s*k = 2*t := by exact ⟨(c+s*k)/2,by omega⟩
  obtain ⟨z,hz⟩ : ∃ z : ℤ, k*(k-1) = 4*z+2 := by
    let l := k/4
    have h : k=4*l+3 := by dsimp [l]; omega
    exact ⟨4*l^2+5*l+1,by rw [h]; ring⟩
  rw [ht,hz] at g4
  let r := s*t-z-v-1
  have hr : d+k*p = 2*r+1 := by dsimp [r]; linarith
  rw [ht,hr] at g5
  have a : 2*(5*((s^2-p+k)*t-s*r)-w) = 5*s := by linear_combination g5
  have es : s % 2 = 0 := by omega
  have ec : c = 2*(t-(s/2)*k) := by
    have h : s = 2*(s/2) := by omega
    linear_combination ht - k*h
  have ed : d+p = 2*(r-(k/2)*p)+1 := by
    have h : k = 2*(k/2)+1 := by omega
    linear_combination hr - p*h
  exact ⟨rfl,es,by omega,by omega⟩

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {R : Matrix X X ℤ} {U : Matrix Y Y ℤ} {k : ℤ}

private theorem lower_moments (hr : Graph R k) (hu : Graph U k)
    (sizes : Fintype.card X = Fintype.card Y + 2) (hk : k % 4 = 3)
    {s p b c d : ℤ}
    (diff : ∀ j : ℕ, 0 < j → (R^j).trace - (U^j).trace =
      moment s b c d j - moment s p 0 0 j) :
    b = p-k ∧ s % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 1-p%2 := by
  obtain ⟨a,ha⟩ := hr.odd_trace 1
  obtain ⟨a',ha'⟩ := hu.odd_trace 1
  obtain ⟨e,he⟩ := hr.fourth
  obtain ⟨e',he'⟩ := hu.fourth
  obtain ⟨w,hw⟩ := hr.odd_trace 2
  obtain ⟨w',hw'⟩ := hu.odd_trace 2
  apply first_residues k s p b c d (a-a') (e-e') (w-w') hk
  · rw [← diff 2 (by decide),pow_two,pow_two,hr.second,hu.second,sizes]
    push_cast
    ring
  · rw [← diff 3 (by decide)]
    change (R^(2*1+1)).trace - (U^(2*1+1)).trace = _
    rw [ha,ha']
    ring
  · rw [← diff 4 (by decide),show R^4 = (R*R)*(R*R) by
        rw [← pow_two R,← pow_add],show U^4 = (U*U)*(U*U) by rw [← pow_two U,← pow_add],
        he,he',sizes]
    push_cast
    ring
  · rw [← diff 5 (by decide)]
    change (R^(2*2+1)).trace - (U^(2*2+1)).trace = _
    rw [hw,hw']
    ring

private theorem pair_graph (hr : Graph R k) (hu : Graph U k)
    (sizes : Fintype.card X = Fintype.card Y + 2) (hk : k % 4 = 3)
    {s p b c d : ℤ}
    (diff : ∀ j : ℕ, 0 < j → (R^j).trace - (U^j).trace =
      moment s b c d j - moment s p 0 0 j) (t : ℕ) :
    pairMoment s b c d p (2*t+1) % 4 = 2 := by
  obtain ⟨a,ha⟩ := hr.paired_trace t
  obtain ⟨a',ha'⟩ := hu.paired_trace t
  have e : pairMoment s b c d p (2*t+1) = 2*k^(2*t+1) + 4*(a-a') := by
    unfold pairMoment
    rw [← diff _ (by omega),← diff _ (by omega)]
    rw [sizes] at ha
    push_cast at ha
    linear_combination ha - ha'
  have ok : k ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
  have p2 : k^(2*t+1) ≡ 1 [ZMOD 2] := by simpa only [one_pow] using ok.pow (2*t+1)
  unfold Int.ModEq at p2
  omega

/-- Restrictions in the first permitted dimension. The polynomial m is integral. -/
theorem nullity_two (hr : Graph R k) (hu : Graph U k)
    (sizes : Fintype.card X = Fintype.card Y + 2) (hk : k % 4 = 3)
    (f : (Y → ℚ) →ₗ[ℚ] (X → ℚ)) (link : ∀ y, operator R (f y) = f (operator U y))
    (dim : finrank ℚ f.ker = 2) :
    ∃ (m : Polynomial ℤ) (s p c d : ℤ),
      R.charpoly = m * four s (p-k) c d ∧ U.charpoly = two s p * m ∧
        s % 4 = 0 ∧ p % 2 = 1 ∧ c % 4 = 0 ∧ d % 2 = 0 := by
  obtain ⟨m,s,p,b,c,d,cr,cu,diff⟩ := extract hr hu sizes f link dim
  obtain ⟨rfl,es,ec,ed⟩ := lower_moments hr hu sizes hk diff
  have paired := pair_graph hr hu sizes hk diff
  exact ⟨m,s,p,c,d,cr,cu,restrict_residues es ec (by omega) ed
    (paired 1) (paired 2) (paired 3)⟩

theorem odd_determinant (hr : Graph R k) (hu : Graph U k)
    (sizes : Fintype.card X = Fintype.card Y + 2) (hk : k % 4 = 3)
    (odd : R.det % 2 = 1) (f : (Y → ℚ) →ₗ[ℚ] (X → ℚ))
    (link : ∀ y, operator R (f y) = f (operator U y)) :
    3 ≤ finrank ℚ f.ker := by
  have lo := kernel_bound hr hu (.inr hk) sizes f link
  by_contra h
  obtain ⟨m,s,p,c,d,cr,_,_,_,_,ed⟩ := nullity_two hr hu sizes hk f link (by omega)
  have t : R.det = (-1)^Fintype.card X * eval 0 m * d := by
    rw [Matrix.det_eq_sign_charpoly_coeff,cr,coeff_zero_eq_eval_zero,eval_mul]
    simp [four,mul_assoc]
  have e : d = 2*(d/2) := by omega
  have u : R.det = 2*((-1)^Fintype.card X * eval 0 m * (d/2)) := by
    linear_combination t + ((-1:ℤ)^Fintype.card X * eval 0 m) * e
  omega

end Book.EvenBalance.Factors

/-! ## EvenBalanceColors -/

/-!
# Identifying the two internal adjacency matrices

The factor restrictions depend on the actual larger graph. Keep its explicit
entries, and compare the two cut kernels directly.
-/

noncomputable section
namespace Book.EvenBalance
open Finset Sum LinearMap Module

private def adjacency {V : Type} (A : V → V → ℤ) : Matrix V V ℤ :=
  Matrix.of fun i j => if A i j = -1 then 1 else 0

private theorem adjacency_formula {V : Type} [Fintype V] (A : V → V → ℤ)
    (h : Valid A) (z : ∀ i, A i i = 0) (k : ℤ)
    (r : ∀ i, row A i = Fintype.card V - 1 - 2*k) :
    Graph (adjacency A) k ∧
    ∀ (i : V) (v : V → ℤ), (∑ j, A i j * v j) =
      (∑ j, v j) - v i - 2*(∑ j, adjacency A i j * v j) := by
  classical
  have form (i j : V) : A i j = 1 - (if i = j then 1 else 0) - 2 * adjacency A i j := by
    by_cases d : i = j
    · subst j
      simp [adjacency,z]
    rcases h.2 i j d with q | q <;> norm_num [adjacency,q,d]
  have act (i : V) (v : V → ℤ) : (∑ j, A i j * v j) =
      (∑ j, v j) - v i - 2*(∑ j, adjacency A i j * v j) := by
    simp only [form,sub_mul,one_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,↓reduceIte,mul_assoc,← mul_sum]
  refine ⟨⟨?_,?_,?_,?_⟩,act⟩
  · intro i j
    simp only [adjacency,Matrix.of_apply,h.1 i j]
  · intro i
    simp [adjacency,z]
  · intro i j
    simp only [adjacency,Matrix.of_apply]
    split <;> simp
  · intro i
    have e := act i (fun _ => 1)
    have g := r i
    unfold row at g
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at e
    omega

variable {X Y : Type} [Fintype X] [Fintype Y] {K : X ⊕ Y → X ⊕ Y → ℤ} {n : ℕ}

/-- Red adjacency on the larger side. -/
def redOnLeft (K : X ⊕ Y → X ⊕ Y → ℤ) : Matrix X X ℤ :=
  adjacency (fun i j => K (inl i) (inl j))

/-- Blue adjacency on the smaller side. -/
def blueOnRight (K : X ⊕ Y → X ⊕ Y → ℤ) : Matrix Y Y ℤ :=
  adjacency (fun i j => -K (inr i) (inr j))

private theorem twice_blue (h : Saturation.Regular K n) (i : X) (j : Y) :
    2*blue K i j = block K i j + 1 := by
  have s : Sign (block K i j) := h.valid.2 (.inl i) (.inr j) (by simp)
  rcases s with z|z <;> norm_num [blue,z]

private theorem unsigned_link (h : Saturation.Regular K n)
    {R : Matrix X X ℤ} {U : Matrix Y Y ℤ} {k : ℤ}
    (hr : Graph R k) (hu : Graph U k) (eq : R * block K = block K * U) :
    R * blue K = blue K * U := by
  apply Matrix.ext
  intro i j
  have a : 2 * (R * blue K) i j = (R * block K) i j + k := by
    rw [Matrix.mul_apply,mul_sum,Matrix.mul_apply,← hr.degree i,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [mul_left_comm,twice_blue h]
    ring
  have b : 2 * (blue K * U) i j = (block K * U) i j + k := by
    rw [Matrix.mul_apply,mul_sum,Matrix.mul_apply,← hu.degree j,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [← mul_assoc,twice_blue h,hu.symm j t]
    ring
  rw [eq] at a
  omega

theorem Balanced.actual (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n) :
    Graph (redOnLeft K) (n-1 : ℤ) ∧ Graph (blueOnRight K) (n-1 : ℤ) ∧
      redOnLeft K * blue K = blue K * blueOnRight K := by
  let P := fun i j => K (inl i) (inl j)
  let Q := fun i j => -K (inr i) (inr j)
  have hp : Valid P := ⟨fun _ _ => h.valid.1 _ _,fun _ _ z =>
    h.valid.2 _ _ (fun e => z (Sum.inl.inj e))⟩
  have hq : Valid Q := by
    refine ⟨fun _ _ => congrArg Neg.neg (h.valid.1 _ _),?_⟩
    intro i j z
    rcases h.valid.2 (inr i) (inr j) (fun e => z (Sum.inr.inj e)) with t|t <;>
      simp [Q,Sign,t]
  have px (i : X) : row P i = Fintype.card X - 1 - 2*(n-1:ℤ) := by
    have s := h.rows (inl i)
    rw [row,Fintype.sum_sum_type] at s
    have f : ∑ j, K (inl i) (inr j) = 0 := b.rows i
    change (∑ j, K (inl i) (inl j)) = _
    omega
  have qy (i : Y) : row Q i = Fintype.card Y - 1 - 2*(n-1:ℤ) := by
    have s := h.rows (inr i)
    rw [row,Fintype.sum_sum_type] at s
    have f : ∑ j, K (inr i) (inl j) = 0 := by
      simp_rw [h.valid.1 (inr i) (inl _)]
      exact b.cols i
    unfold row Q
    rw [sum_neg_distrib]
    omega
  obtain ⟨hr,L⟩ := adjacency_formula P hp (fun _ => h.diag _) _ px
  obtain ⟨hu,T⟩ := adjacency_formula Q hq (by simp [Q,h.diag]) _ qy
  obtain ⟨_,_,_,_,_,flat⟩ := b.intertwine h x y
  refine ⟨hr,hu,unsigned_link h hr hu ?_⟩
  apply Matrix.ext
  intro i j
  have l := L i (fun t => block K t j)
  have t := T j (block K i)
  rw [b.cols] at l
  rw [b.rows] at t
  have d : (∑ a, P i a * block K a j) - (∑ a, Q j a * block K i a) = 0 := by
    rw [← flat i j,dot,Fintype.sum_sum_type]
    unfold P Q
    simp_rw [h.valid.1 (inr j) (inl _),neg_mul,sum_neg_distrib,sub_neg_eq_add]
    congr 1
    apply sum_congr rfl
    intro a _
    exact mul_comm _ _
  have eq : (block K * adjacency Q) i j = ∑ a, adjacency Q j a * block K i a := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro a _
    rw [hu.symm a j,mul_comm]
  rw [l,t] at d
  change (adjacency P * block K) i j = (block K * adjacency Q) i j
  rw [eq,Matrix.mul_apply]
  omega

variable [DecidableEq Y]

theorem Balanced.strict (b : Balanced K) (h : Saturation.Regular K n)
    (px : 0 < Fintype.card X) (py : 0 < Fintype.card Y) :
    finrank ℚ (operator (blue K)).ker < finrank ℚ (operator (block K)).ker := by
  have act (v : Y → ℚ) (i : X) :
      2 * operator (blue K) v i = operator (block K) v i + ∑ j, v j := by
    rw [operator_apply,operator_apply,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have e : 2 * (blue K i j:ℚ) = (block K i j:ℚ) + 1 := by
      exact_mod_cast twice_blue h i j
    rw [← mul_assoc,e]
    ring
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · intro v hv
    have eq : operator (blue K) v = 0 := hv
    have col : ∑ i, operator (block K) v i = 0 := by
      simp only [operator_apply]
      rw [sum_comm]
      simp only [← sum_mul,← Int.cast_sum,b.cols,Int.cast_zero,zero_mul,sum_const_zero]
    have s := sum_congr (s₁:=univ) rfl (fun i _ => act v i)
    simp only [eq,Pi.zero_apply,mul_zero,sum_const_zero,sum_add_distrib,col,
      zero_add,sum_const,card_univ,nsmul_eq_mul] at s
    have qx : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt px
    have z := (mul_eq_zero.mp s.symm).resolve_left qx
    apply mem_ker.mpr
    funext i
    have e := act v i
    rw [eq,z,Pi.zero_apply,mul_zero,add_zero] at e
    exact e.symm
  · intro rev
    let v := fun _ : Y => (1 : ℚ)
    have flat : operator (block K) v = 0 := by
      funext i
      simp only [operator_apply,v,mul_one,← Int.cast_sum,b.rows,Int.cast_zero,Pi.zero_apply]
    have eq : operator (blue K) v = 0 := rev (mem_ker.mpr flat)
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp px
    have e := act v i
    have qy : (Fintype.card Y : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt py
    rw [eq,flat] at e
    simp [v] at e
    exact qy e.symm

end Book.EvenBalance

/-! ## EvenBalanceBoundary -/

/-!
# The equality case of the balanced-cut rank bound

For n divisible by 4, equality in either bound forces the residual quartic
and quadratic congruences. A larger-side red graph with odd determinant
therefore saves one more dimension.
-/

noncomputable section
namespace Book.EvenBalance
open Module LinearMap Factors

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {K : X ⊕ Y → X ⊕ Y → ℤ} {n : ℕ}

private theorem actual_link (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n) (v : Y → ℚ) :
    operator (redOnLeft K) (operator (blue K) v) =
      operator (blue K) (operator (blueOnRight K) v) := by
  obtain ⟨_,_,eq⟩ := b.actual h x y
  unfold operator
  rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,← Matrix.map_mul,
    ← Matrix.map_mul,eq]

theorem Balanced.equality_factors (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n)
    (r : n % 4 = 0)
    (top : finrank ℚ (operator (blue K)).range = 2*n-4 ∨
      finrank ℚ (operator (block K)).range = 2*n-5) :
    ∃ (m : Polynomial ℤ) (s p c d : ℤ),
      (redOnLeft K).charpoly = m * four s (p-((n:ℤ)-1)) c d ∧
      (blueOnRight K).charpoly = two s p * m ∧
        s % 4 = 0 ∧ p % 2 = 1 ∧ c % 4 = 0 ∧ d % 2 = 0 := by
  obtain ⟨hr,hu,_⟩ := b.actual h x y
  apply nullity_two hr hu (by omega) (by omega) (operator (blue K)) (actual_link b h x y)
  have z := (b.nullity h x y (.inl r)).1
  have a := finrank_range_add_finrank_ker (operator (blue K))
  have c := finrank_range_add_finrank_ker (operator (block K))
  rw [finrank_pi] at a c
  have lt := b.strict h (by omega) (by omega)
  omega

/-- An odd determinant strengthens both rank bounds by one. -/
theorem Balanced.rank_of_odd_det (b : Balanced K) (h : Saturation.Regular K n)
    (x : Fintype.card X = 2*n) (y : Fintype.card Y + 2 = 2*n)
    (r : n % 4 = 0) (odd : (redOnLeft K).det % 2 = 1) :
    finrank ℚ (operator (blue K)).range ≤ 2*n-5 ∧
    finrank ℚ (operator (block K)).range ≤ 2*n-6 := by
  obtain ⟨hr,hu,_⟩ := b.actual h x y
  have lo := odd_determinant hr hu (by omega) (by omega) odd
    (operator (blue K)) (actual_link b h x y)
  have lt := b.strict h (by omega) (by omega)
  have a := finrank_range_add_finrank_ker (operator (blue K))
  have c := finrank_range_add_finrank_ker (operator (block K))
  rw [finrank_pi] at a c
  omega

theorem Balanced.rank_64_of_odd_det (b : Balanced K) (h : Saturation.Regular K 64)
    (x : Fintype.card X = 128) (y : Fintype.card Y = 126)
    (odd : (redOnLeft K).det % 2 = 1) :
    finrank ℚ (operator (blue K)).range ≤ 123 ∧
    finrank ℚ (operator (block K)).range ≤ 122 :=
  b.rank_of_odd_det h x (by omega) (by decide) odd

end Book.EvenBalance
