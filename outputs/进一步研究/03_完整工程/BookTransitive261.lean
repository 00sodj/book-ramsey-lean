import BookRamsey
import BookQuasi
import Mathlib.GroupTheory.Subgroup.Simple
import BookPeriods
import BookNormal
import Mathlib.LinearAlgebra.StdBasis
import BookVariance
import BookPrimeCounting
import BookShortOrbit

/-! ## KSimple261 -/

/-!
# A transitive action of smallest order is simple
-/

namespace Book.ConfPrime
open Equiv PrimeCycle
variable {X : Type} [Fintype X] {S : X → X → ℤ}

theorem simple261 (size : Fintype.card X = 261) (s : Conference S)
    {G : Subgroup (Perm X)} (a : Acts S G) :
    ∃ H : Subgroup (Perm X), H ≤ G ∧ Acts S H ∧ IsSimpleGroup H := by
  classical
  have non : Nontrivial G := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
    have d := a.divides x
    rw [size] at d
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [← Nat.card_eq_fintype_card]
    exact (lt_of_lt_of_le (by decide : 1 < 261) (Nat.le_of_dvd Nat.card_pos d))
  by_cases ok : ∀ N : Subgroup G, N.Normal → N=⊥ ∨ N=⊤
  · exact ⟨G,le_rfl,a,{ toNontrivial := non, eq_bot_or_eq_top_of_normal := fun N _ => ok N inferInstance }⟩
  push Not at ok
  obtain ⟨N,norm,lo,hi⟩ := ok
  let J := N.map G.subtype
  have sub : J ≤ G := Subgroup.map_subtype_le N
  have small : Nat.card J < Nat.card G := by
    apply Subgroup.card_lt_of_lt
    refine lt_of_le_of_ne sub ?_
    intro eq
    exact hi (Subgroup.map_subtype_inj.mp (by
      rw [Subgroup.map_top,Subgroup.range_subtype]
      exact eq))
  have j : Acts S J := by
    refine ⟨?_,fun g => a.keep ⟨g.val,sub g.property⟩⟩
    intro x y
    obtain ⟨g,w⟩ := quasiprimitive261 size s a N norm lo x y
    exact ⟨⟨g.val.val,g.val,g.property,rfl⟩,w⟩
  obtain ⟨K,k,t,u⟩ := simple261 size s j
  exact ⟨K,k.trans sub,t,u⟩
termination_by Nat.card G
decreasing_by exact small

end Book.ConfPrime

/-! ## ConferenceProjection -/

/-!
# The two eigenspaces of a conference matrix

For a square root u of the order v, the matrix
    (v I − J + u S) / (2 v)
projects onto the u-eigenspace. A preserving permutation acts on its
image. We compute the resulting character by reading off the diagonal.
-/

noncomputable section
namespace Book.ConfPrime
open Period Finset Equiv Module
variable {X K : Type} [Field K] {G : Subgroup (Perm X)} {u : K}

def permRep (K : Type) [Field K] (G : Subgroup (Perm X)) : Rep K G (X → K) where
  toFun g := {
    toFun := fun f i => f (g.val⁻¹ i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype X] [DecidableEq X] {S : X → X → ℤ}

def numerator (S : X → X → ℤ) (u : K) : Matrix X X K := fun i j =>
  (if i=j then 261 else 0)-1+u*(S i j:K)

def plane (S : X → X → ℤ) (u : K) : End K (X → K) :=
  (522:K)⁻¹ • (numerator S u).toLin'

private theorem dot_value (size : Fintype.card X = 261) (s : Conference S) (K : Type) [Field K]
    (i j : X) :
    (∑ k, (S i k:K)*(S k j:K)) = (if i=j then 261 else 0)-1 := by
  have pair : dot S i j = (if i=j then (261:ℤ) else 0)-1 := by
    by_cases e : i=j
    · subst j
      rw [square_diag s.valid s.diag,size,ite_eq_left rfl]
      norm_num
    rw [s.corr _ _ e,ite_eq_right e]
    rfl
  have w := congrArg (fun x : ℤ => (x:K)) pair
  simp only [dot,Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite,Int.cast_ofNat,
    Int.cast_zero,Int.cast_one] at w
  rw [← w]
  exact sum_congr rfl fun k _ => by rw [s.valid.1 k j]

theorem numerator_square (size : Fintype.card X = 261) (s : Conference S) (sq : u^2=261) :
    numerator S u * numerator S u = (522:K) • numerator S u := by
  have bal (i : X) : (∑ k, (S i k : K))=0 := by
    rw [← Int.cast_sum,show (∑ k, S i k) = 0 from s.balanced i,Int.cast_zero]
  have col (j : X) : (∑ k, numerator S u k j)=0 := by
    simp only [numerator,sum_add_distrib,sum_sub_distrib,s.valid.1 _ j,← mul_sum,bal]
    simp [size]
  have rowprod (i j : X) :
      (∑ k, (S i k:K)*numerator S u k j) =
      (S i j:K)*261 + u*((if i=j then (261:K) else 0)-1) := by
    have re (k : X) : (S i k:K)*numerator S u k j =
        (if k=j then (S i k:K)*261 else 0) - (S i k:K) + u*((S i k:K)*(S k j:K)) := by
      rw [numerator,mul_add,mul_sub,mul_one,mul_ite,mul_zero,mul_left_comm (S i k:K) u]
    simp only [re,sum_add_distrib,sum_sub_distrib,← mul_sum,bal,dot_value size s K]
    simp
  ext i j
  have re (k : X) : numerator S u i k * numerator S u k j =
      (if i=k then 261*numerator S u k j else 0)-numerator S u k j +
        u*((S i k:K)*numerator S u k j) := by
    change ((if i=k then 261 else 0)-1+u*(S i k:K))*_ = _
    rw [add_mul,sub_mul,ite_mul,zero_mul,one_mul,mul_assoc]
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [re,sum_add_distrib,sum_sub_distrib,← mul_sum,col,rowprod]
  rw [Finset.sum_ite_eq univ i,ite_eq_left (mem_univ i),numerator,
    mul_add u,← mul_assoc u u,← pow_two,sq]
  by_cases e : i=j <;> simp [e] <;> ring

variable [CharZero K]

theorem plane_slice (size : Fintype.card X = 261) (s : Conference S) (a : Acts S G)
    (sq : u^2=261) : Slice (permRep K G) (plane S u) := by
  constructor
  · have eq := congrArg Matrix.toLin' (numerator_square size s sq)
    rw [Matrix.toLin'_mul,map_smul] at eq
    change (numerator S u).toLin' * (numerator S u).toLin' = _ at eq
    unfold IsIdempotentElem plane
    rw [smul_mul_assoc,mul_smul_comm,eq,inv_smul_smul₀ (by norm_num : (522:K)≠0)]
  intro g
  rw [plane,smul_mul_assoc,mul_smul_comm]
  apply congrArg ((522:K)⁻¹ • ·)
  apply LinearMap.ext
  intro f
  funext i
  change (∑ j, numerator S u i j * f (g.val⁻¹ j)) =
    ∑ j, numerator S u (g.val⁻¹ i) j * f j
  apply Fintype.sum_equiv g.val⁻¹
  intro j
  have keep : S (g.val⁻¹ i) (g.val⁻¹ j) = S i j := a.keep g⁻¹ i j
  simp only [numerator,keep,(g.val⁻¹).injective.eq_iff]

omit [CharZero K] in
theorem plane_entry (g : G) :
    LinearMap.trace K (X → K) (plane S u * permRep K G g) =
      (522:K)⁻¹ * ∑ i, numerator S u i (g.val i) := by
  rw [plane,smul_mul_assoc,map_smul,smul_eq_mul,LinearMap.trace_eq_matrix_trace K (Pi.basisFun K X)]
  apply congrArg ((522:K)⁻¹ * ·)
  rw [Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,mul_apply_eq_comp,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
  have bit (j : X) :
      permRep K G g (Pi.basisFun K X i) j = if j=g.val i then 1 else 0 := by
    change Pi.basisFun K X i (g.val⁻¹ j) = _
    rw [Pi.basisFun_apply,Pi.single_apply]
    simp [Equiv.symm_apply_eq]
  simp only [bit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true]

end Book.ConfPrime

/-! ## KFrequency261 -/

/-!
# The multiplicities in a conference eigenspace in degree 261

The zero frequency has multiplicity four. The remaining 126 dimensions
cannot be partitioned into orbits of length four. One equality between
nonzero frequencies propagates to all frequencies by integer circular
convolution. In particular all 28 nonzero frequencies disagree with
their doubles.
-/

namespace Book.Frequency261
open Finset FrequencyCount PrimeCycle Period
private abbrev F := ZMod 29
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem zero_four {k : ℕ} (small : k ≤ 130) (t : ℤ)
    (eq : (15138*((k:ℤ)-4))^2 = 261*t^2) : k=4 := by
  have v11 : ∀ a b : ZMod 11, (15138*(a-4))^2 = 261*b^2 → a=4 := by decide
  have v19 : ∀ a b : ZMod 19, (15138*(a-4))^2 = 261*b^2 → a=4 := by decide
  have e11 := congrArg (fun x : ℤ => (x : ZMod 11)) eq
  have e19 := congrArg (fun x : ℤ => (x : ZMod 19)) eq
  push_cast at e11 e19
  have final : ∀ x : Fin 131, (x.val:ZMod 11)=4 → (x.val:ZMod 19)=4 → x.val=4 := by decide
  exact final ⟨k,by omega⟩ (v11 k t e11) (v19 k t e19)

private def step (x : F) : ZMod 4 :=
  ![0,0,0,0,0,3,0,1,0,1,3,0,1,3,1,3,1,3,2,1,3,2,3,2,1,2,2,2,2] ⟨x.val,x.val_lt⟩

private theorem no_four (m : F → ℕ) (tot : ∑ i, m i=130) (four : m 0=4)
    (same : ∀ i, m i = m (12*i)) : False := by
  have shift : ∀ i, step (12*i) = step i + 1 - (if i=0 then 1 else 0) := by decide
  let f (i : F) := step i * (m i:ZMod 4)
  have w := Equiv.sum_comp (Equiv.mulLeft₀ (12:F) (by decide)) f
  have move (i : F) : f (12*i) = f i + m i - (if i=0 then (m 0:ZMod 4) else 0) := by
    unfold f
    rw [shift,← same i,sub_mul,add_mul,one_mul]
    by_cases h : i=0 <;> simp [h]
  change (∑ i, f (12*i)) = ∑ i, f i at w
  simp only [move,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,tot,four] at w
  have eq : (130 : ZMod 4) = 4 := by
    apply add_left_cancel (a := ∑ i, f i)
    simpa using (sub_eq_iff_eq_add.mp w)
  exact (by decide : (130:ZMod 4) ≠ 4) eq

theorem cannot_cycle (m : F → ℕ) (tot : ∑ i, m i=130) (four : m 0=4)
    {a : F} (pow : a=2 ∨ a=12 ∨ a=17) (same : ∀ i, m i=m (a*i)) : False := by
  have w (k : ℕ) (i : F) : m i = m (a^k*i) := by
    induction k with
    | zero => rw [pow_zero,one_mul]
    | succ k ih => exact ih.trans (by rw [pow_succ',mul_assoc]; exact same _)
  apply no_four m tot four
  rcases pow with eq|eq|eq <;> subst a
  · simpa only [show (2:F)^7=12 by decide] using w 7
  · exact same
  simpa only [show (17:F)^3=12 by decide] using w 3

variable {K : Type} [Field K] [CharZero K] {z u : K} {q : Seq 29} {m : F → ℕ}

structure Profile (m : F → ℕ) (q : Seq 29) (u z : K) : Prop where
  total : (∑ i, m i)=130
  sq : u^2=261
  ord : orderOf z=29
  val : ∀ i, 15138 * (m i : K) = (if i=0 then 60552 else 68121) + u * coeff q z (-i)

theorem Profile.four (a : Profile m q u z) : m 0 = 4 := by
  have low : m 0 ≤ 130 := by
    rw [← a.total]
    exact single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have e := a.val 0
  simp only [coeff,neg_zero,mul_zero,ConfPrime.phase,ZMod.val_zero,pow_zero,mul_one,
    ← Int.cast_sum,ite_true] at e
  have step : (15138:K) * ((m 0:K)-4) = u * ((∑ i, q i : ℤ) : K) := by
    rw [mul_sub,e]
    ring
  apply zero_four low (∑ i, q i)
  have w := congrArg (fun x : K => x^2) step
  change _ = (u * ((∑ i, q i : ℤ) : K)) ^ 2 at w
  rw [mul_pow u,a.sq] at w
  apply Int.cast_injective (α := K)
  push_cast
  simpa only [Int.cast_sum] using w

theorem Profile.twice (a : Profile m q u z) (i : F) (ne : i ≠ 0) : m i ≠ m (2*i) := by
  intro w
  have two : (2:F) ≠ 0 := by decide
  have nz : u ≠ 0 := by
    intro v
    have k := a.sq
    rw [v] at k
    norm_num at k
  have equal : coeff q z (-i) = coeff q z (2*(-i)) := by
    have h := a.val i
    rw [w,a.val,ite_eq_right ne,ite_eq_right (mul_ne_zero two ne),← mul_neg] at h
    exact mul_left_cancel₀ nz (add_left_cancel h.symm)
  have all := shift_coeff q (show z^29=1 by rw [← a.ord,pow_orderOf_eq_one])
    (show z≠1 by intro t; have v:=a.ord; rw [t,orderOf_one] at v; contradiction)
    two (neg_ne_zero.mpr ne) equal
  apply cannot_cycle m a.total a.four (Or.inl rfl)
  intro t
  by_cases h : t=0
  · simp [h]
  apply Nat.cast_injective (R := K)
  apply mul_left_cancel₀ (show (15138:K) ≠ 0 by norm_num)
  rw [a.val,a.val,ite_eq_right h,ite_eq_right (mul_ne_zero two h),all (-t),mul_neg]

theorem Profile.cost (a : Profile m q u z) : B m = 28 := by
  have e : univ.filter (fun i => m i ≠ m (2*i)) = univ.erase (0:F) := by
    ext i
    by_cases h : i=0
    · simp [h]
    simp [h,a.twice i h]
  rw [B,e,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

end Book.Frequency261

/-! ## KProfile261 -/

/-!
# A free 29-element on the conference eigenspace

The trace of the projected permutation supplies the integer circular
sequence. Its Fourier coefficients determine the eigenvalue multiplicities.
-/

namespace Book.Frequency261
open Finset PrimeCycle Period Equiv
private abbrev FreqIndex := ZMod 29
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {K G V : Type} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {h : G} {z u : K} {q : Seq 29}

omit [CharZero K] [FiniteDimensional K V] in
private theorem sum_value (ρ : Rep K G V) (hz : orderOf z=29)
    (tr : ∀ t : FreqIndex, 522 * char ρ (turn h t) =
      ((if t=0 then 68121 else 0)-261)+u*(q t:K))
    (i : FreqIndex) :
    522 * (∑ t : FreqIndex, root z (-(t*i))*char ρ (turn h t)) =
      (if i=0 then 60552 else 68121) + u * coeff q z (-i) := by
  have eq (t : FreqIndex) :
      522 * (root z (-(t*i))*char ρ (turn h t)) =
      ((if t=0 then 68121 else 0) - 261*root z (t*(-i))) +
       u*((q t:K)*root z (t*(-i))) := by
    rw [mul_left_comm,tr,mul_neg]
    by_cases e : t=0
    · simp [e]
    rw [ite_eq_right e]
    ring
  rw [mul_sum]
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,cycle_sum hz,neg_eq_zero]
  have e : coeff q z (-i) = ∑ t : FreqIndex, (q t:K) * root z (t*(-i)) := rfl
  rw [e]
  by_cases v : i=0 <;> simp [v]
  ring

theorem of_trace (ρ : Rep K G V) (o : orderOf h=29) (hz : orderOf z=29)
    (sq : u^2=261) (zero : q 0 = 0)
    (tr : ∀ t : FreqIndex, 522 * char ρ (turn h t) =
      ((if t=0 then 68121 else 0)-261)+u*(q t:K)) :
    Profile (mult ρ h z) q u z := by
  have pow : h^29=1 := by rw [← o,pow_orderOf_eq_one]
  refine ⟨?_,sq,hz,?_⟩
  · have e := tr 0
    rw [char_turn ρ pow hz] at e
    simp only [zero_mul,root_zero,mul_one,← Nat.cast_sum,ite_true,zero,
      Int.cast_zero,mul_zero,add_zero] at e
    apply Nat.cast_injective (R := K)
    apply mul_left_cancel₀ (show (522:K)≠0 by norm_num)
    rw [e]
    norm_num
  intro i
  rw [cast_mult ρ pow hz,← sum_value ρ hz tr i]
  push_cast
  ring

theorem Profile.no_conjugate {ρ : Rep K G V} (o : orderOf h=29)
    (a : Profile (mult ρ h z) q u z) {b : FreqIndex} (v : b=12 ∨ b=17) (g : G) :
    g*h*g⁻¹ ≠ turn h b := by
  intro e
  have nb : b≠0 := by rcases v with t|t <;> rw [t] <;> decide
  have pow : h^29=1 := by rw [← o,pow_orderOf_eq_one]
  have tr (t : FreqIndex) : char ρ (turn h (t*b)) = char ρ (turn h t) := by
    have eq : turn h (t*b) = (turn h b)^t.val := by
      rw [Period.turn,ZMod.val_mul,← pow_eq_pow_mod _ pow,pow_mul,Period.turn,pow_right_comm]
    rw [eq,← e,conj_pow,char_conj,Period.turn]
  apply cannot_cycle _ a.total a.four (Or.inr v)
  intro i
  apply Nat.cast_injective (R := K)
  rw [cast_mult ρ pow a.ord,cast_mult ρ pow a.ord]
  apply congrArg (((29:ℕ):K)⁻¹ * ·)
  symm
  apply Fintype.sum_equiv (Equiv.mulRight₀ b nb)
  intro t
  change _ = root z (-(t*b*i)) * char ρ (turn h (t*b))
  rw [tr,mul_assoc]

end Book.Frequency261

namespace Book.ConfPrime
open Period Equiv Finset PrimeCycle
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K] [CharZero K]
    {G : Subgroup (Perm X)} {S : X → X → ℤ} {u z : K}

theorem plane_profile (size : Fintype.card X=261) (s : Conference S)
    (a : Acts S G) (sq : u^2=261) (hz : orderOf z=29) (h : G) (o : orderOf h=29)
    (motion : ∀ x, h.val x ≠ x) :
    ∃ q : Seq 29, Frequency261.Profile
      (mult (plane_slice size s a sq).rep h z) q u z := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let q (t : ZMod 29) := ∑ i, S i ((turn h t).val i)
  have zero : q 0=0 := by simp [q,s.diag]
  have oh : orderOf h.val=29 := by simpa using o
  refine ⟨q,Frequency261.of_trace _ o hz sq zero ?_⟩
  intro t
  have fixed : (∑ i, if i=(turn h t).val i then (261:K) else 0) =
      if t=0 then 68121 else 0 := by
    by_cases e : t=0
    · subst t
      simp [size]
      norm_num
    have ne (i : X) : i ≠ (turn h t).val i := by
      intro b
      apply e
      apply move_injective oh (motion i)
      exact b.symm.trans (move_zero _ _).symm
    simp [e,ne]
  rw [Slice.trace,plane_entry,mul_inv_cancel_left₀ (by norm_num : (522:K)≠0)]
  simp only [numerator,sum_add_distrib,sum_sub_distrib,← mul_sum,← Int.cast_sum,
    fixed,sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  rfl

end Book.ConfPrime

/-! ## KTransitive261 -/

/-!
# No vertex-transitive conference graph on 261 points

At a 29-element the multiplicities in a conference eigenspace disagree
with their doubles at 28 frequencies. The group-theoretic upper bound
is only 16. Quasiprimitivity allows us to apply that bound to a simple
transitive subgroup.
-/

namespace Book
namespace ConfPrime
open Equiv PrimeCycle Period
variable {X : Type} [Fintype X] {S : X → X → ℤ} {G : Subgroup (Perm X)}

theorem exclude_simple261 (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) [IsSimpleGroup G] : False := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨h,o⟩ := exists_prime_orderOf_dvd_card' (G := G) 29
    (dvd_trans (by rw [size]; decide) (a.divides x))
  have oh : orderOf h.val=29 := by simpa using o
  have motion := free (r := 9) s (a.keep h) oh size (by decide)
  obtain ⟨τ,add,hh⟩ := CentralShift.tau size h o motion
  let K := AlgebraicClosure ℚ
  obtain ⟨z,hz⟩ := primitive K 29
  obtain ⟨u,sq⟩ := IsAlgClosed.exists_pow_nat_eq (261:K) (n := 2) (by decide)
  obtain ⟨q,p⟩ := plane_profile size s a sq hz h o motion
  have norm (g : G) (mem : g*h*g⁻¹ ∈ Subgroup.zpowers h) :
      g*h*g⁻¹=h ∨ g*h*g⁻¹=h⁻¹ := by
    rcases normalize261 size s a h o g mem with w|w|w|w
    · exact Or.inl w
    · exact Or.inr w
    · exact (p.no_conjugate o (Or.inl rfl) g (by
        rw [w,Period.turn,show (12:ZMod 29).val=12 by decide])).elim
    exact (p.no_conjugate o (Or.inr rfl) g (by
      rw [w,Period.turn,show (17:ZMod 29).val=17 by decide])).elim
  have ban : NoPair K h := by
    intro d y cy ny σ faith sum
    obtain ⟨N,normN,non,ab⟩ := ShortOrbit.abelian_normal h y o cy ny σ faith sum
    exact non (no_abelian_normal size s a N normN ab)
  have upper := frequency_bound ban o (a.once size s) norm τ add hh hz
    (plane_slice size s a sq).rep
  rw [p.cost,p.four] at upper
  contradiction

theorem intransitive261 (size : Fintype.card X=261) (s : Conference S) :
    ¬homogeneous S := by
  intro tr
  have a : Acts S (autos S) := by
    refine ⟨?_,fun g => g.property⟩
    intro x y
    obtain ⟨g,t,w⟩ := tr x y
    exact ⟨⟨g,t⟩,w⟩
  obtain ⟨G,_,act,simple⟩ := simple261 size s a
  exact exclude_simple261 size s act

end ConfPrime

namespace KTwo

theorem transitive_66 : TransitiveForces 261 66 := by
  intro X _ c size
  apply forced_of_asymmetry (n := 66) size (by decide)
  exact fun _ => ConfPrime.intransitive261 size

theorem transitive_seven (n : ℕ)
    (h : n=37 ∨ n=52 ∨ n=56 ∨ n=62 ∨ n=66 ∨ n=67 ∨ n=77) :
    TransitiveForces (4*n-3) n := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact transitive_37
  · exact transitive_52
  · exact transitive_56
  · exact transitive_62
  · exact transitive_66
  · exact transitive_67
  exact transitive_77

end KTwo
end Book
