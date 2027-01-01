import BookRamsey
import BookPeriods
import BookPrimeCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Subgroup.Simple

/-! ## PeriodReduce -/

/-!
# Reduction to irreducible actions

Averaging any projection onto a stable subspace gives an invariant
projection. The disagreement count is subadditive under the resulting
decomposition into two smaller actions.
-/

noncomputable section
namespace Book.Period
open Finset Module FrequencyCount
variable {K G V : Type} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] {ρ : Rep K G V}

theorem Stable.average {P : Submodule K V} (keep : Stable ρ P) :
    ∃ A : End K V, Slice ρ A ∧ LinearMap.range A = P := by
  classical
  obtain ⟨Q,c⟩ := P.exists_isCompl
  let n := Fintype.card G
  let A : End K V := (n:K)⁻¹ • ∑ g, ρ g * P.projection Q c * ρ g⁻¹
  have proj : LinearMap.IsProj P A := by
    constructor
    · intro x
      unfold A
      rw [LinearMap.smul_apply,LinearMap.sum_apply]
      exact P.smul_mem _ (P.sum_mem (fun g _ => keep g _ (P.projection_apply_mem c _)))
    intro x hx
    have eq (g : G) : (ρ g * P.projection Q c * ρ g⁻¹) x = x := by
      rw [mul_apply_eq_comp,mul_apply_eq_comp,P.projection_apply_of_mem_left c (keep _ x hx),
        ← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
    unfold A
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,eq,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul K]
    exact inv_smul_smul₀ (show (n:K)≠0 by exact_mod_cast Fintype.card_pos.ne') x
  refine ⟨A,⟨proj.isIdempotentElem,?_⟩,proj.range⟩
  intro g
  unfold A
  rw [smul_mul_assoc,mul_smul_comm,sum_mul,mul_sum]
  apply congrArg ((n:K)⁻¹ • ·)
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro t
  change _ = ρ (g*t)*P.projection Q c*ρ (g*t)⁻¹*ρ g
  rw [mul_inv_rev,map_mul,map_mul]
  simp only [mul_assoc,← map_mul,inv_mul_cancel,mul_one]
  rw [map_mul,mul_assoc]

variable [FiniteDimensional K V]

theorem split_smaller (hyp : ¬ Simple ρ) :
    ∃ A : End K V, Slice ρ A ∧ finrank K (LinearMap.range A) < finrank K V ∧
      finrank K (LinearMap.range (1-A)) < finrank K V := by
  unfold Simple at hyp
  push Not at hyp
  obtain ⟨P,keep,lo,hi⟩ := hyp
  obtain ⟨A,t,eq⟩ := keep.average
  refine ⟨A,t,Submodule.finrank_lt (by rwa [eq]),?_⟩
  have h := t.size
  have non : finrank K (LinearMap.range A) ≠ 0 := by rwa [ne_eq,Submodule.finrank_eq_zero,eq]
  omega

theorem reduce29 {h : G} {z : K} (o : h^29=1) (hz : orderOf z=29)
    (small : ∀ {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (σ : Rep K G W), Simple σ → B (mult σ h z) ≤ 4 * mult σ h z (0:ZMod 29))
    {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (ρ : Rep K G U) : B (mult ρ h z) ≤ 4 * mult ρ h z (0:ZMod 29) := by
  by_cases irr : Simple ρ
  · exact small ρ irr
  obtain ⟨A,t,l,r⟩ := split_smaller irr
  have i := reduce29 o hz small t.rep
  have j := reduce29 o hz small t.complement.rep
  have u := B_add (mult t.rep h z) (mult t.complement.rep h z)
  have m := t.mult_add o hz
  change B (mult ρ h z) ≤ 4 * (mult ρ h z : ZMod 29 → ℕ) 0
  rw [m,Pi.add_apply]
  omega
termination_by finrank K U
decreasing_by
  · exact l
  · exact r

end Book.Period

/-! ## PeriodTwist -/

/-!
# Characters on individual eigenspaces

A cyclic subgroup with a homomorphic retraction from a subgroup of
its centralizer allows the characters of all its eigenspaces to be
compared after a scalar twist.
-/

noncomputable section
namespace Book.Period
open Finset Module
variable {K G C V : Type} [Group G] [Group C] [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} [NeZero n] {h : G} {z : K}

structure Rotation (C : Type) [Group C] (h : G) (n : ℕ) where
  j : C →* G
  a : C
  oa : a^n = 1
  ja : j a = h
  comm : ∀ c, Commute (j c) h
  τ : C → ZMod n
  add : ∀ c d, τ (c*d) = τ c + τ d
  unit : τ a = 1

namespace Rotation
variable (r : Rotation C h n)

include r in
omit [NeZero n] in
theorem power : h^n=1 := by
  rw [← r.ja,← map_pow,r.oa,map_one]

omit [NeZero n] in
@[simp] theorem zero : r.τ 1=0 := by
  have w := r.add 1 1
  rw [one_mul] at w
  exact (left_eq_add.mp w)

omit [NeZero n] in
theorem neg (c : C) : r.τ c⁻¹ = -r.τ c := by
  exact eq_neg_of_add_eq_zero_left (by rw [← r.add,inv_mul_cancel,r.zero])

theorem turn_tau (t : ZMod n) : r.τ (turn r.a t) = t := by
  have m (k : ℕ) : r.τ (r.a^k)=k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,r.add,ih,r.unit,Nat.cast_succ]
  rw [turn,m,ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem turn_j (t : ZMod n) : r.j (turn r.a t) = turn h t := by
  rw [turn,map_pow,r.ja,turn]

def lift (ρ : Rep K G V) (hz : orderOf z=n) (i : ZMod n) : Rep K C V where
  toFun c := root z (-(r.τ c*i)) • ρ (r.j c)
  map_one' := by simp
  map_mul' c d := by
    rw [r.add,add_mul,neg_add,root_add hz,map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

variable [CharZero K]

theorem summand (ρ : Rep K G V) (hz : orderOf z=n) (i : ZMod n) :
    Slice (r.lift ρ hz i) (spec ρ h z i) := by
  refine ⟨spec_idem ρ r.power hz i,?_⟩
  intro c
  change _ * (root z _ • ρ (r.j c)) = (root z _ • ρ (r.j c)) * _
  rw [mul_smul_comm,smul_mul_assoc,(spec_comm (z := z) ρ i (r.comm c)).eq]

def piece (ρ : Rep K G V) (hz : orderOf z=n) (c : C) (i : ZMod n) :=
  char (r.summand ρ hz i).rep c

variable [FiniteDimensional K V]

theorem piece_one (ρ : Rep K G V) (hz : orderOf z=n) (i : ZMod n) :
    r.piece ρ hz 1 i = (mult ρ h z i:K) := by
  rw [piece,char,map_one,LinearMap.trace_one]
  rfl

theorem wave_piece (ρ : Rep K G V) (hz : orderOf z=n) (c : C) (t : ZMod n) :
    wave z (r.piece ρ hz c) t = char ρ (r.j (c * turn r.a (t-r.τ c))) := by
  rw [wave,char,map_mul,r.turn_j,map_mul]
  symm
  rw [← mul_one (ρ (r.j c) * _),← spec_sum ρ h hz,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,spec_shift ρ r.power hz,mul_smul_comm,map_smul,smul_eq_mul,piece,Slice.trace]
  change _ = _ * LinearMap.trace K V (spec ρ h z i * (root z (-(r.τ c*i)) • ρ (r.j c)))
  rw [LinearMap.trace_mul_comm,mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,
    ← root_add hz,sub_mul,sub_eq_add_neg]

theorem point (ρ : Rep K G V) (hz : orderOf z=n) (c : C) :
    (∑ ij : ZMod n × ZMod n, (r.piece ρ hz c ij.1 - r.piece ρ hz c ij.2) *
        (r.piece ρ hz c⁻¹ ij.1-r.piece ρ hz c⁻¹ ij.2)) =
      2 * ∑ t : ZMod n, if r.τ (c * turn r.a t)=0 then 0 else
        char ρ (r.j (c * turn r.a t)) * char ρ (r.j (c * turn r.a t))⁻¹ := by
  rw [wave_distance hz]
  apply congrArg ((2:K)*·)
  symm
  apply Fintype.sum_equiv (Equiv.addLeft (r.τ c))
  intro t
  change _ = if r.τ c+t=0 then 0 else
    wave z (r.piece ρ hz c) (r.τ c+t) * wave z (r.piece ρ hz c⁻¹) (-(r.τ c+t))
  rw [r.add,r.turn_tau,r.wave_piece ρ hz,r.wave_piece ρ hz,add_sub_cancel_left,r.neg,
    show -(r.τ c+t) - -r.τ c = -t by abel]
  have inv : (r.j (c*turn r.a t))⁻¹ = r.j (c⁻¹*turn r.a (-t)) := by
    rw [map_mul,map_mul,map_inv,r.turn_j,r.turn_j,turn_neg r.power,mul_inv_rev]
    exact ((r.comm c).pow_right t.val).inv_inv.symm.eq
  rw [inv]

theorem summed [Fintype C] (ρ : Rep K G V) (hz : orderOf z=n) :
    (∑ ij : ZMod n × ZMod n, ∑ c : C,
      (r.piece ρ hz c ij.1 - r.piece ρ hz c ij.2) *
      (r.piece ρ hz c⁻¹ ij.1-r.piece ρ hz c⁻¹ ij.2)) =
      (2*(n:K)) * ∑ c : C, if r.τ c=0 then 0 else char ρ (r.j c) * char ρ (r.j c)⁻¹ := by
  let f (c : C) := if r.τ c=0 then 0 else char ρ (r.j c) * char ρ (r.j c)⁻¹
  have each (t : ZMod n) : ∑ c, f (c*turn r.a t) = ∑ c, f c :=
    Equiv.sum_comp (Equiv.mulRight (turn r.a t)) f
  rw [sum_comm]
  simp only [r.point ρ hz,← mul_sum]
  rw [sum_comm]
  change (2:K) * (∑ t : ZMod n, ∑ c, f (c*turn r.a t)) = _ * ∑ c, f c
  simp only [each,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_assoc]

end Rotation
end Book.Period

/-! ## PeriodVariance -/

/-!
# A variance bound on the multiplicities at a 29-element

Each ordered pair of distinct multiplicities costs at least one unit
of character distance. The sum of the distances is bounded by 58
times the index of the centralizer in the normalizer.
-/

noncomputable section
namespace Book.Period
open Module Finset FrequencyCount PrimePack
variable {K G V : Type} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {h : G} {z : K}

omit [CharZero K] [FiniteDimensional K V] in
theorem char_conj (ρ : Rep K G V) (g x : G) : char ρ (g*x*g⁻¹) = char ρ x := by
  rw [char,map_mul ρ,map_mul ρ,LinearMap.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,
    map_one,one_mul,char]

theorem char_inv_mult (ρ : Rep K G V) (o : orderOf h = 29) (hz : orderOf z=29)
    {g : G} (inv : g*h*g⁻¹=h⁻¹) (i : ZMod 29) : mult ρ h z (-i) = mult ρ h z i := by
  have pow : h^29=1 := by rw [← o,pow_orderOf_eq_one]
  have eq (t : ZMod 29) : char ρ (turn h (-t)) = char ρ (turn h t) := by
    rw [turn_neg pow,turn,← inv_pow,← inv,conj_pow,char_conj]
  apply Nat.cast_injective (R := K)
  rw [cast_mult ρ pow hz,cast_mult ρ pow hz]
  apply congrArg ((29:K)⁻¹ * ·)
  apply Fintype.sum_equiv (Equiv.neg _)
  intro t
  change _ = root z (-(-t*i)) * char ρ (turn h (-t))
  rw [eq,neg_mul,mul_neg]

variable [IsAlgClosed K]

theorem Rotation.distance {D : Type} [Group D] [Fintype D] (r : Rotation D h 29)
    (ρ : Rep K G V) (hz : orderOf z=29) :
    ∃ d : ℕ, P (mult ρ h z) ≤ d ∧
      (Fintype.card D:K)*(d:K) =
        58 * ∑ c : D, if r.τ c=0 then 0 else char ρ (r.j c) * char ρ (r.j c)⁻¹ := by
  choose m eq zero using fun a : ZMod 29 × ZMod 29 =>
    difference (r.summand ρ hz a.1).rep (r.summand ρ hz a.2).rep
  refine ⟨∑ a, m a,?_,?_⟩
  · rw [P,card_filter]
    refine sum_le_sum fun a _ => ?_
    split_ifs with neq
    · have pos : m a ≠ 0 := by
        intro b
        have w : r.piece ρ hz 1 a.1 = r.piece ρ hz 1 a.2 := zero a b 1
        rw [r.piece_one ρ hz,r.piece_one ρ hz] at w
        exact neq (Nat.cast_injective (R := K) w)
      exact Nat.pos_of_ne_zero pos
    exact Nat.zero_le _
  rw [Nat.cast_sum,mul_sum]
  calc
    _ = ∑ ij : ZMod 29 × ZMod 29, ∑ c : D,
        (r.piece ρ hz c ij.1 - r.piece ρ hz c ij.2) *
        (r.piece ρ hz c⁻¹ ij.1-r.piece ρ hz c⁻¹ ij.2) :=
      sum_congr rfl fun ij _ => (eq ij).symm
    _ = _ := by rw [r.summed ρ hz]; norm_num

variable [Fintype G] [Nontrivial V] {ρ : Rep K G V}

theorem Simple.variance (irr : Simple ρ) (o : orderOf h=29)
    (only : ¬(29*29 ∣ Nat.card G))
    (norm : ∀ g : G, g*h*g⁻¹ ∈ Subgroup.zpowers h → g*h*g⁻¹=h ∨ g*h*g⁻¹=h⁻¹)
    (τ : C h → ZMod 29) (add : ∀ c d, τ (c*d) = τ c + τ d)
    (hh : ∀ u : C h, u.val = h → τ u = 1) (hz : orderOf z = 29) :
    P (mult ρ h z) ≤ 116 ∧
    (P (mult ρ h z) ≤ 58 ∨ ∀ i : ZMod 29, mult ρ h z (-i)=mult ρ h z i) := by
  classical
  let a : C h := ⟨h,Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩
  let r : Rotation (C h) h 29 :=
    ⟨(C h).subtype,a,Subtype.ext (show h^29=1 by rw [← o,pow_orderOf_eq_one]),rfl,
      fun c => Subgroup.mem_centralizer_singleton_iff.mp c.property,τ,add,hh a rfl⟩
  let w (x : G) := char ρ x * char ρ x⁻¹
  have inv (g y : G) : w (g*y*g⁻¹) = w y := by
    unfold w
    rw [char_conj,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,char_conj]
  obtain ⟨e,T,cases,pack⟩ := packing h o only norm τ add hh w inv
  obtain ⟨d,lo,s⟩ := r.distance ρ hz
  let b := ∑ c : C h, if τ c=0 then 0 else w c.val
  let N := Fintype.card G
  let L := Fintype.card (C h)
  change (L:K)*(d:K) = 58*b at s
  rw [Nat.card_eq_fintype_card] at pack
  change (N:K)*b = (e:K)*L*∑ y ∈ T, w y at pack
  have nz : (L:K) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have line : ((58*e:ℕ):K)*(∑ y ∈ T, w y) = (N:K) * (d:K) := by
    push_cast
    apply mul_left_cancel₀ nz
    calc
      _ = 58*((e:K)*L*∑ y ∈ T, w y) := by ring
      _ = (N:K)*(L*d) := by rw [pack.symm,s]; ring
      _ = _ := by ring
  have outside : ((58*e:ℕ):K) * (∑ y ∈ Tᶜ, char ρ y * char ρ y⁻¹) =
      (((N:ℤ)*(58*e-d):ℤ):K) := by
    have full : (∑ y ∈ T, w y) + (∑ y ∈ Tᶜ, w y) = (N:K) :=
      (sum_add_sum_compl T w).trans irr.norm
    rw [show (∑ y ∈ Tᶜ, char ρ y * char ρ y⁻¹) = _ from
      (eq_sub_of_add_eq' full),mul_sub,line]
    push_cast
    ring
  have pos := outside_nonneg ρ Tᶜ (58*e) outside
  have p : (0:ℤ) < N := by exact_mod_cast Fintype.card_pos
  have bd := nonneg_of_mul_nonneg_right pos p
  rcases cases with v|⟨v,g,inverse⟩
  · exact ⟨by omega,Or.inl (by omega)⟩
  exact ⟨by omega,Or.inr (char_inv_mult ρ o hz inverse)⟩

end Book.Period

/-! ## PeriodPair -/

/-!
# Only a single inverse pair can escape the multiplicity bound

For a simple group, a nontrivial representation is faithful. If the
support of a 29-element consists of a single pair of inverse roots,
its matrix and inverse have scalar sum.
-/

noncomputable section
namespace Book.Period
open Module Finset FrequencyCount PrimePack
variable {K G V : Type} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {h : G} {z : K}

def NoPair (K : Type) [Field K] (h : G) : Prop :=
  ∀ {d : ℕ} (y : K), y^29=1 → y ≠ 1 →
    ∀ σ : G →* Matrix (Fin d) (Fin d) K, Function.Injective σ →
      σ h + σ h⁻¹ = (y+y⁻¹) • (1:Matrix (Fin d) (Fin d) K) → False

theorem inverse_sum (ρ : Rep K G V) (o : orderOf h = 29) (hz : orderOf z=29)
    {i : ZMod 29} (small : ∀ j, j ≠ i → j ≠ -i → mult ρ h z j = 0) :
    ρ h + ρ h⁻¹ = (root z i + (root z i)⁻¹) • (1:End K V) := by
  have pow : h^29=1 := by rw [← o,pow_orderOf_eq_one]
  have each (j : ZMod 29) :
      (ρ h + ρ h⁻¹) * spec ρ h z j =
        (root z i + (root z i)⁻¹) • spec ρ h z j := by
    by_cases pair : j=i ∨ j= -i
    · have e : root z j + (root z j)⁻¹ = root z i + (root z i)⁻¹ := by
        rcases pair with e|e
        · rw [e]
        rw [e,root_neg hz,inv_inv,add_comm]
      have v := spec_shift ρ pow hz 1 j
      have w := spec_shift ρ pow hz (-1) j
      rw [turn_one pow,one_mul] at v
      rw [turn_neg pow,turn_one pow,neg_mul,one_mul,root_neg hz] at w
      rw [add_mul,v,w,← add_smul,e]
    have t : spec ρ h z j = 0 := by
      apply LinearMap.range_eq_bot.mp
      exact Submodule.finrank_eq_zero.mp (small j (fun e => pair (Or.inl e)) (fun e => pair (Or.inr e)))
    rw [t,mul_zero,smul_zero]
  rw [← mul_one (ρ h + ρ h⁻¹),← spec_sum ρ h hz,mul_sum,smul_sum]
  exact sum_congr rfl fun j _ => each j

theorem NoPair.exclude [IsSimpleGroup G] [Nontrivial V] (ban : NoPair K h)
    (ρ : Rep K G V) (o : orderOf h = 29) (hz : orderOf z=29) {i : ZMod 29}
    (ne : i≠0) (small : ∀ j, j ≠ i → j ≠ -i → mult ρ h z j = 0) : False := by
  have faith : Function.Injective ρ := by
    apply ρ.ker_eq_bot_iff.mp
    by_contra not
    have full := (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_left not
    have triv (g : G) : ρ g = 1 := MonoidHom.mem_ker.mp (by rw [full]; exact Subgroup.mem_top _)
    have one : spec ρ h z (0:ZMod 29) = 1 := by
      simp only [spec,triv,mul_zero,neg_zero,root_zero,one_smul,sum_const,card_univ,ZMod.card]
      rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (by norm_num : ((29:ℕ):K)≠0)]
    have zero := small 0 ne.symm (Ne.symm (neg_ne_zero.mpr ne))
    unfold mult at zero
    rw [one,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at zero
    exact one_ne_zero zero
  let f := LinearMap.toMatrixAlgEquiv (finBasis K V)
  let σ := f.toMonoidHom.comp ρ
  have e := congrArg f (inverse_sum ρ o hz small)
  rw [map_add,map_smul,map_one] at e
  have root29 : (root z i)^29 = 1 := by
    rw [root,pow_right_comm,show z^29=1 by rw [← hz,pow_orderOf_eq_one],one_pow]
  exact ban (root z i) root29 (mt (root_one_iff hz i).mp ne) σ
    (f.injective.comp faith) e

variable [Fintype G] [IsAlgClosed K] [IsSimpleGroup G]

theorem frequency_bound (ban : NoPair K h) (o : orderOf h=29)
    (only : ¬(29*29 ∣ Nat.card G))
    (norm : ∀ g : G, g*h*g⁻¹ ∈ Subgroup.zpowers h → g*h*g⁻¹=h ∨ g*h*g⁻¹=h⁻¹)
    (τ : C h → ZMod 29) (add : ∀ c d, τ (c*d) = τ c + τ d)
    (hh : ∀ u : C h, u.val = h → τ u = 1) (hz : orderOf z = 29) (ρ : Rep K G V) :
    B (mult ρ h z) ≤ 4 * mult ρ h z (0:ZMod 29) := by
  apply reduce29 (by rw [← o,pow_orderOf_eq_one]) hz
  intro W _ _ _ σ irr
  rcases subsingleton_or_nontrivial W with sub|non
  · have zero (i : ZMod 29) : mult σ h z i = 0 := by
      exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    simp [B,zero]
  obtain ⟨u,v⟩ := irr.variance o only norm τ add hh hz
  rcases bound _ u v with low|⟨i,ne,p⟩
  · exact low
  exact (ban.exclude σ o hz ne p).elim

end Book.Period
