import BookRamsey
import BookAutomorphisms
import BookPrimeCycles
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import BookTransitive
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import BookPrimeCounting
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! ## PrimeTrace -/

/-!
# Integer traces of prime cycles

A vanishing linear combination of all p-th roots with integer
coefficients and coefficient sum zero has all coefficients zero.
We transfer a singular circulant matrix back to the integers and use
cancellation for circular convolution.
-/

namespace Book.PrimeCycle
open ConfPrime Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharZero K] {z : K}

theorem integer_root {a : Seq p} (s : ∑ i, a i = 0) (hz : z^p = 1) (nz : z ≠ 1)
    (v : ∑ i, (a i : K) * phase z i = 0) : a = 0 := by
  let M : Matrix (ZMod p) (ZMod p) ℤ := fun i j => a (j-i) + 1
  have mv : (Int.castRingHom K).mapMatrix M *ᵥ phase z = 0 := by
    funext i
    rw [mulVec,dotProduct,Pi.zero_apply]
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    change ∑ j, ((a (i+j-i)+1:ℤ):K) * phase z (i+j) = 0
    simp only [add_sub_cancel_left,Int.cast_add,Int.cast_one,phase_add hz nz]
    calc
      _ = phase z i * ((∑ j, (a j : K) * phase z j) + ∑ j : ZMod p, phase z j) := by
        rw [← sum_add_distrib,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [v,phase_sum hz nz,add_zero,mul_zero]
  have ne : (phase z : ZMod p → K) ≠ 0 := by
    intro e
    simpa [phase] using congrFun e 0
  have det : M.det = 0 := by
    have h := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,ne,mv⟩
    rw [← RingHom.map_det,Int.coe_castRingHom] at h
    change (M.det : K) = 0 at h
    exact_mod_cast h
  obtain ⟨u,nu,q⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  have form (j : ZMod p) : conv u a j + ∑ i, u i = 0 := by
    simpa [conv,vecMul,dotProduct,M,mul_add,sum_add_distrib] using congrFun q j
  have su : ∑ i, u i = 0 := by
    have eq := Finset.sum_congr (s₁ := univ) rfl (fun i _ => form i)
    simp only [sum_add_distrib,conv_sum,s,mul_zero,zero_add,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hp.out.ne_zero)
  have cv : conv u a = 0 := funext fun j => by simpa [su] using form j
  exact cancel_sum ((conv_comm a u).trans cv) (fun h => nu (flat_zero h su)) s

def coeff (q : Seq p) (z : K) (t : ZMod p) : K :=
  ∑ j, (q j : K) * phase z (j*t)

theorem shift_coeff (q : Seq p) (hz : z^p=1) (nz : z ≠ 1) {r i : ZMod p}
    (nr : r ≠ 0) (ni : i ≠ 0) (w : coeff q z i = coeff q z (r*i)) (t : ZMod p) :
    coeff q z t = coeff q z (r*t) := by
  let f : Seq p := fun j => q (j*r)
  have s : ∑ j, (f-q) j = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.mulRight₀ r nr) q
  have rwq (k : ZMod p) : coeff q z k = ∑ j, (f j : K) * phase z (j*(r*k)) := by
    unfold coeff
    symm
    apply Fintype.sum_equiv (Equiv.mulRight₀ r nr)
    intro j
    simp [f,mul_assoc]
  let y := phase z (r*i)
  have ph (j : ZMod p) : phase y j = phase z (j*(r*i)) := by
    have o : orderOf z = p :=
      (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz)).resolve_left
        (fun h => nz (orderOf_eq_one_iff.mp h))
    have b := pow_mod_orderOf z (j.val*(r*i).val)
    rw [o] at b
    unfold y phase
    rw [ZMod.val_mul j,b,pow_right_comm,← pow_mul]
  have hy : y^p = 1 := by unfold y phase; rw [pow_right_comm,hz,one_pow]
  have ny : y ≠ 1 := by
    intro e
    have o : orderOf z = p :=
      (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz)).resolve_left
        (fun h => nz (orderOf_eq_one_iff.mp h))
    have b := orderOf_dvd_of_pow_eq_one (show z^(r*i).val=1 from e)
    rw [o] at b
    have t := Nat.eq_zero_of_dvd_of_lt b (r*i).val_lt
    apply mul_ne_zero nr ni
    simpa using congrArg (fun u : ℕ => (u : ZMod p)) t
  have v : ∑ j, ((f-q) j : K) * phase y j = 0 := by
    simp only [Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib,sub_eq_zero,ph]
    rw [← rwq,w]
    rfl
  have e := sub_eq_zero.mp (integer_root s hy ny v)
  rw [rwq t,e]
  rfl

end Book.PrimeCycle

/-! ## PeriodBlocks -/

/-!
# Trace and projections of a periodic linear operator

Only the fixed cardinalities of cyclic groups and finite sums are
used. The ground field can be any characteristic-zero field containing
a root of the required order.
-/

noncomputable section
namespace Book.Period
open Finset Module
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {n : ℕ} [NeZero n] {h : G} {z : K}

abbrev Rep (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V] :=
  G →* Module.End K V

def root (z : K) (i : ZMod n) : K := z^i.val

def turn (h : G) (t : ZMod n) : G := h^t.val

omit [NeZero n] in
@[simp] theorem root_zero (z : K) : root z (0 : ZMod n) = 1 := by simp [root]
omit [NeZero n] in
@[simp] theorem turn_zero (h : G) : turn h (0 : ZMod n) = 1 := by simp [turn]

theorem root_add (hz : orderOf z = n) (s t : ZMod n) :
    root z (s+t) = root z s * root z t := by
  have w := pow_mod_orderOf z (s.val+t.val)
  rw [hz] at w
  rw [root,ZMod.val_add,w,pow_add]
  rfl

theorem turn_add (o : h^n=1) (s t : ZMod n) :
    turn h (s+t) = turn h s * turn h t := by
  rw [turn,ZMod.val_add,← pow_eq_pow_mod _ o,pow_add]
  rfl

theorem root_ne_zero (hz : orderOf z = n) (i : ZMod n) : root z i ≠ 0 := by
  have nz : z ≠ 0 := by
    intro e
    have o : z^n=1 := by rw [← hz,pow_orderOf_eq_one]
    rw [e,zero_pow (NeZero.ne n)] at o
    exact zero_ne_one o
  exact pow_ne_zero i.val nz

theorem root_neg (hz : orderOf z = n) (i : ZMod n) : root z (-i) = (root z i)⁻¹ := by
  apply mul_right_cancel₀ (root_ne_zero hz i)
  rw [← root_add hz,neg_add_cancel,root_zero,inv_mul_cancel₀ (root_ne_zero hz i)]

theorem root_one_iff (hz : orderOf z = n) (i : ZMod n) :
    root z i = 1 ↔ i = 0 := by
  refine ⟨fun e => ?_,fun w => by rw [w,root_zero]⟩
  have d := orderOf_dvd_of_pow_eq_one (show z^i.val=1 from e)
  rw [hz] at d
  have t := Nat.eq_zero_of_dvd_of_lt d i.val_lt
  simpa using congrArg (fun k : ℕ => (k:ZMod n)) t

theorem cycle_sum (hz : orderOf z = n) (i : ZMod n) :
    (∑ t : ZMod n, root z (t*i)) = if i=0 then (n:K) else 0 := by
  by_cases h : i=0
  · simp [h,ZMod.card]
  rw [ite_eq_right h]
  have s := Equiv.sum_comp (Equiv.addLeft (1:ZMod n)) (fun t => root z (t*i))
  change (∑ t, root z ((1+t)*i)) = ∑ t, root z (t*i) at s
  simp only [add_mul,one_mul,root_add hz,← mul_sum] at s
  exact (mul_eq_zero.mp (show (root z i-1) * (∑ t, root z (t*i))=0 by
    rw [sub_mul,one_mul,s,sub_self])).resolve_left (sub_ne_zero.mpr (mt (root_one_iff hz i).mp h))

def spec (ρ : Rep K G V) (h : G) (z : K) (i : ZMod n) : End K V :=
  (n:K)⁻¹ • ∑ t : ZMod n, root z (-(t*i)) • ρ (turn h t)

def mult (ρ : Rep K G V) (h : G) (z : K) (i : ZMod n) : ℕ :=
  finrank K (LinearMap.range (spec ρ h z i))

def char (ρ : Rep K G V) (g : G) := LinearMap.trace K V (ρ g)

theorem spec_shift (ρ : Rep K G V) (o : h^n=1) (hz : orderOf z = n) (s i : ZMod n) :
    ρ (turn h s) * spec ρ h z i = root z (s*i) • spec ρ h z i := by
  unfold spec
  rw [mul_smul_comm,smul_comm (root z (s*i)),mul_sum]
  apply congrArg ((n:K)⁻¹ • ·)
  rw [smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft s)
  intro t
  change _ = root z (s*i) • (root z (-((s+t)*i)) • ρ (turn h (s+t)))
  rw [mul_smul_comm,smul_smul,← root_add hz,turn_add o,map_mul,add_mul,
    show s*i + -(s*i + t*i) = -(t*i) by abel]

theorem spec_comm (ρ : Rep K G V) (i : ZMod n) {g : G} (comm : Commute g h) :
    Commute (ρ g) (spec ρ h z i) := by
  change ρ g * _ = _ * ρ g
  rw [spec,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul]
  apply congrArg ((n:K)⁻¹ • ·)
  refine sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul,turn,(comm.pow_right t.val).eq]

variable [CharZero K]

theorem spec_idem (ρ : Rep K G V) (o : h^n=1) (hz : orderOf z = n) (i : ZMod n) :
    IsIdempotentElem (spec ρ h z i) := by
  have nz : (n : K) ≠ 0 := by exact_mod_cast NeZero.ne n
  change spec ρ h z i * _ = _
  conv_lhs => lhs; rw [spec]
  rw [smul_mul_assoc,sum_mul]
  simp only [smul_mul_assoc,spec_shift ρ o hz,smul_smul,← root_add hz,
    neg_add_cancel,root_zero,one_smul,sum_const,card_univ,ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ nz]

theorem spec_sum (ρ : Rep K G V) (h : G) (hz : orderOf z = n) :
    (∑ i : ZMod n, spec ρ h z i) = 1 := by
  have nz : (n : K) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold spec
  rw [← smul_sum,sum_comm]
  simp only [show ∀ i t : ZMod n, -(t*i) = i*(-t) from fun i t => by ring,
    ← sum_smul,cycle_sum hz,neg_eq_zero,ite_smul,zero_smul]
  simp [inv_smul_smul₀ nz]

theorem spec_trace [FiniteDimensional K V] (ρ : Rep K G V) (o : h^n=1) (hz : orderOf z = n)
    (i : ZMod n) : LinearMap.trace K V (spec ρ h z i) = (mult ρ h z i : K) :=
  ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr (spec_idem ρ o hz i)).trace

theorem char_turn [FiniteDimensional K V] (ρ : Rep K G V) (o : h^n=1) (hz : orderOf z = n)
    (t : ZMod n) :
    char ρ (turn h t) = ∑ i : ZMod n, (mult ρ h z i : K) * root z (t*i) := by
  unfold char
  rw [← mul_one (ρ _),← spec_sum ρ h hz,mul_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [spec_shift ρ o hz,map_smul,spec_trace ρ o hz,smul_eq_mul,mul_comm]

theorem cast_mult [FiniteDimensional K V] (ρ : Rep K G V) (o : h^n=1) (hz : orderOf z = n)
    (i : ZMod n) : (mult ρ h z i : K) =
      (n:K)⁻¹ * ∑ t : ZMod n, root z (-(t*i)) * char ρ (turn h t) := by
  rw [← spec_trace ρ o hz,spec,map_smul,map_sum]
  simp only [char,map_smul,smul_eq_mul]

end Book.Period

/-! ## PeriodRoot -/

/-!
# Sums of a periodic character and of its inverse

A character and its value on the inverse element have the same integer
multiplicities, with inverse powers of a shared root of unity. Thus the
positivity lemma applies without a complex embedding.
-/

noncomputable section
namespace Book.Period
open Finset Module Polynomial
variable {K G V : Type} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]
    {n : ℕ} [NeZero n] {h : G} {z : K}

theorem primitive (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) [NeZero n] :
    ∃ z : K, orderOf z = n := by
  classical
  let f : K[X] := X^n - 1
  have sep : Separable f := separable_X_pow_sub_C 1 (by exact_mod_cast NeZero.ne n) one_ne_zero
  have c : Fintype.card (f.rootSet K) = n := by
    rw [card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _)]
    unfold f
    rw [← C_1,natDegree_X_pow_sub_C]
  have pow (x : f.rootSet K) : x.val^n = 1 := by
    have w := aeval_eq_zero_of_mem_rootSet x.property
    simpa [f,sub_eq_zero] using w
  let u (x : f.rootSet K) := rootsOfUnity.mkOfPowEq x.val (pow x)
  have inj : Function.Injective u := by
    intro x y p
    exact Subtype.ext (congrArg (fun g : rootsOfUnity n K => (g.val : K)) p)
  have low := Nat.card_le_card_of_injective u inj
  rw [Nat.card_eq_fintype_card (α := f.rootSet K),c] at low
  obtain ⟨a,h⟩ := IsCyclic.exists_generator (α := rootsOfUnity n K)
  refine ⟨(a.val:K),?_⟩
  rw [orderOf_units,Subgroup.orderOf_coe,orderOf_eq_card_of_forall_mem_zpowers h]
  exact le_antisymm (card_rootsOfUnity K n) low

omit [NeZero n] in
theorem turn_one (o : h^n=1) : turn h (1 : ZMod n) = h := by
  rw [turn,ZMod.val_one_eq_one_mod,← pow_eq_pow_mod _ o,pow_one]

theorem turn_neg (o : h^n=1) (i : ZMod n) : turn h (-i) = (turn h i)⁻¹ := by
  apply mul_right_cancel (b := turn h i)
  rw [← turn_add o,neg_add_cancel,turn_zero,inv_mul_cancel]

theorem root_pair [FiniteDimensional K V] (ρ : Rep K G V) (o : h^n=1) (hz : orderOf z=n) :
    ∃ w : Fin n → ℤ, char ρ h = ∑ i, (w i:K)*z^i.val ∧
      char ρ h⁻¹ = ∑ i, (w i:K)*(z^i.val)⁻¹ := by
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  have val (i : Fin n) : (e i).val=i.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  have u := char_turn ρ o hz (1:ZMod n)
  have v := char_turn ρ o hz (-1:ZMod n)
  rw [turn_one o,← e.sum_comp] at u
  rw [turn_neg o,turn_one o,← e.sum_comp] at v
  refine ⟨fun i => mult ρ h z (e i),?_,?_⟩
  · simpa only [Int.cast_natCast,one_mul,root,val] using u
  simp only [neg_mul,one_mul,root_neg hz] at v
  simpa only [Int.cast_natCast,root,val] using v

theorem char_nonneg [IsAlgClosed K] [Fintype G] [FiniteDimensional K V] (ρ : Rep K G V)
    (T : Finset G) {r : ℤ} (eq : ∑ g ∈ T, char ρ g * char ρ g⁻¹ = (r:K)) : 0 ≤ r := by
  let n := Fintype.card G
  let _ : NeZero n := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨y,hy⟩ := primitive K n
  have s : ∑ g : ↥T, char ρ g.val * char ρ g.val⁻¹ = (r:K) :=
    (sum_attach T (fun g => char ρ g * char ρ g⁻¹)).trans eq
  exact (RootPos.nonneg (a := fun g : ↥T => char ρ g.val) (b := fun g : ↥T => char ρ g.val⁻¹)
    (NeZero.pos n) (z := y) (by rw [← hy,pow_orderOf_eq_one])
    (fun g => root_pair ρ (show g.val^n=1 from pow_card_eq_one) hy) s).1

end Book.Period

/-! ## PeriodDistance -/

/-!
# Integrality and positivity of the distance between two characters

The average of a tensor product representation is an idempotent.
Consequently each mixed scalar product of characters is a natural
number. Positivity for a difference follows by evaluation against
paired powers of the same root of unity.
-/

noncomputable section
namespace Book.Period
open Finset Module
variable {K G V W : Type} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem average_integer (A : G → End K V) (mul : ∀ g h, A (g*h) = A g * A h) :
    ∃ m : ℕ, (∑ g, LinearMap.trace K V (A g)) = (Fintype.card G:K) * (m:K) := by
  have nz : (Fintype.card G:K) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  let B : End K V := ((Fintype.card G:K)⁻¹) • ∑ g, A g
  have fix (g : G) : A g * B = B := by
    unfold B
    rw [mul_smul_comm,mul_sum]
    apply congrArg ((Fintype.card G:K)⁻¹ • ·)
    simp only [← mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) A
  have idem : IsIdempotentElem B := by
    change ((Fintype.card G:K)⁻¹ • ∑ g, A g) * B = B
    rw [smul_mul_assoc,sum_mul]
    simp only [fix,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ nz]
  refine ⟨finrank K (LinearMap.range B),?_⟩
  rw [← ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idem).trace]
  unfold B
  rw [map_smul,map_sum,smul_eq_mul,mul_inv_cancel_left₀ nz]

theorem mixed (ρ : Rep K G V) (σ : Rep K G W) :
    ∃ m : ℕ, (∑ g, char ρ g * char σ g⁻¹) = (Fintype.card G:K) * (m:K) := by
  let T (g : G) := TensorProduct.map (ρ g) (Module.Dual.transpose (σ g⁻¹))
  have mul (g h : G) : T (g*h)= T g*T h := by
    unfold T
    rw [map_mul,mul_inv_rev,map_mul,← TensorProduct.map_mul]
    rfl
  obtain ⟨m,w⟩ := average_integer T mul
  refine ⟨m,?_⟩
  simpa only [T,LinearMap.trace_tensorProduct',LinearMap.trace_transpose',char] using w

variable [IsAlgClosed K]

theorem difference (ρ : Rep K G V) (σ : Rep K G W) :
    ∃ d : ℕ, (∑ g, (char ρ g - char σ g)*(char ρ g⁻¹-char σ g⁻¹)) =
      (Fintype.card G:K) * (d:K) ∧
      (d=0 → ∀ g, char ρ g = char σ g) := by
  obtain ⟨m,e⟩ := mixed ρ ρ
  obtain ⟨a,r⟩ := mixed ρ σ
  obtain ⟨b,s⟩ := mixed σ ρ
  obtain ⟨l,t⟩ := mixed σ σ
  let u : ℤ := m-a-(b:ℤ)+l
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  let _ : NeZero n := ⟨hn.ne'⟩
  have eq : (∑ g, (char ρ g - char σ g)*(char ρ g⁻¹-char σ g⁻¹)) = ((n*u:ℤ):K) := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,e,r,s,t]
    unfold n u
    push_cast
    ring
  obtain ⟨z,hz⟩ := primitive K n
  have expr (g : G) : ∃ w : Fin n → ℤ,
      char ρ g - char σ g = ∑ i, (w i:K)*z^i.val ∧
      char ρ g⁻¹ - char σ g⁻¹ = ∑ i, (w i:K)*(z^i.val)⁻¹ := by
    obtain ⟨x,p,q⟩ := root_pair ρ (show g^n=1 from pow_card_eq_one) hz
    obtain ⟨y,w,k⟩ := root_pair σ (show g^n=1 from pow_card_eq_one) hz
    exact ⟨x-y,by simp [p,w,sub_mul,sum_sub_distrib],by simp [q,k,sub_mul,sum_sub_distrib]⟩
  obtain ⟨non,zero⟩ := RootPos.nonneg (a := fun g => char ρ g - char σ g)
    (b := fun g => char ρ g⁻¹-char σ g⁻¹) hn (z:=z)
    (by rw [← hz,pow_orderOf_eq_one]) expr eq
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right non (by exact_mod_cast hn)
  refine ⟨u.toNat,?_,?_⟩
  · rw [eq,Int.cast_mul,Int.cast_natCast,← Int.cast_natCast (R := K) u.toNat,
      Int.toNat_of_nonneg hu]
  intro w g
  apply sub_eq_zero.mp
  exact zero (by rw [show u=0 by omega,mul_zero]) g

theorem outside_nonneg (ρ : Rep K G V) (T : Finset G) (m : ℕ) {r : ℤ}
    (eq : (m:K) * (∑ g ∈ T, char ρ g * char ρ g⁻¹) = (r:K)) : 0 ≤ r := by
  let n := Fintype.card G
  let _ : NeZero n := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨y,hy⟩ := primitive K n
  let f (v : Fin m × ↥T) := v.2.val
  have s : (∑ v : Fin m × ↥T, char ρ (f v) * char ρ (f v)⁻¹) = (r:K) := by
    rw [Fintype.sum_prod_type]
    simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (congrArg ((m:K)*·) (sum_attach T (fun g => char ρ g * char ρ g⁻¹))).trans eq
  exact (RootPos.nonneg (a := fun v => char ρ (f v)) (b := fun v => char ρ (f v)⁻¹)
    (NeZero.pos n) (z := y) (by rw [← hy,pow_orderOf_eq_one])
    (fun v => root_pair ρ (show (f v)^n=1 from pow_card_eq_one) hy) s).1

end Book.Period

/-! ## PeriodSchur -/

/-!
# The norm of an irreducible character

The only representation theory needed here is proved directly. An
endomorphism commuting with an irreducible action is scalar. Averaging
a rank-one map over the group and reading its matrix entries gives the
sum of the products of a character and its value at the inverse.
-/

noncomputable section
namespace Book.Period
open Finset Module
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

def Stable (ρ : Rep K G V) (P : Submodule K V) : Prop :=
  ∀ g x, x ∈ P → ρ g x ∈ P

def Simple (ρ : Rep K G V) : Prop :=
  ∀ P : Submodule K V, Stable ρ P → P = ⊥ ∨ P = ⊤

variable [FiniteDimensional K V] [Nontrivial V] [IsAlgClosed K]

private theorem vector (A : End K V) : ∃ (a : K) (x : V), x ≠ 0 ∧ A x = a • x := by
  let b := finBasis K V
  let M := LinearMap.toMatrix b b A
  have deg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim,Fintype.card_fin]
    exact_mod_cast (finrank_pos (R := K) (M := V)).ne'
  obtain ⟨a,h⟩ := IsAlgClosed.exists_root M.charpoly deg
  rw [Polynomial.IsRoot,Matrix.eval_charpoly] at h
  obtain ⟨v,ne,m⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  have nx : x ≠ 0 := fun e => ne (by rw [e,map_zero])
  refine ⟨a,x,nx,?_⟩
  let T := algebraMap K (End K V) a - A
  have equation : LinearMap.toMatrix b b T = Matrix.scalar _ a - M := by
    rw [show T=algebraMap K (End K V) a - A from rfl,map_sub,LinearMap.toMatrix_algebraMap]
  rw [← equation] at m
  have eq : b.equivFun (T x)=0 := (LinearMap.toMatrix_mulVec_repr b b T x).symm.trans m
  have sub : T x=0 := b.equivFun.injective (eq.trans (map_zero _).symm)
  change a • x - A x = 0 at sub
  exact (sub_eq_zero.mp sub).symm

theorem Simple.scalar {ρ : Rep K G V} (irr : Simple ρ) {A : End K V}
    (comm : ∀ g, A * ρ g = ρ g * A) : ∃ a : K, A = a • (1 : End K V) := by
  obtain ⟨a,x,nx,hx⟩ := vector A
  let P := LinearMap.ker (A-a • (1:End K V))
  have mem (y : V) : y ∈ P ↔ A y = a • y := by
    simp [P,LinearMap.mem_ker,sub_eq_zero]
  have closed : Stable ρ P := by
    intro g y hy
    rw [mem] at hy ⊢
    change (A * ρ g) y = _
    rw [comm,mul_apply_eq_comp,hy,map_smul]
  have ne : P ≠ ⊥ := by
    intro h
    have t := (mem x).mpr hx
    rw [h,Submodule.mem_bot] at t
    exact nx t
  have full := (irr P closed).resolve_left ne
  refine ⟨a,LinearMap.ext fun y => ?_⟩
  exact (mem y).mp (by rw [full]; exact Submodule.mem_top)

variable [Fintype G] {ρ : Rep K G V}

private theorem total (irr : Simple ρ) (A : End K V) :
    (finrank K V : K) • (∑ g, ρ g * A * ρ g⁻¹) =
      ((Fintype.card G:K) * LinearMap.trace K V A) • (1:End K V) := by
  have commute (g : G) :
      (∑ t, ρ t * A * ρ t⁻¹) * ρ g = ρ g * (∑ t, ρ t * A * ρ t⁻¹) := by
    rw [sum_mul,mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro t
    change _ = ρ (g*t)*A*ρ (g*t)⁻¹*ρ g
    rw [mul_inv_rev,map_mul,map_mul]
    simp only [mul_assoc,← map_mul,inv_mul_cancel,mul_one]
    rw [map_mul,mul_assoc]
  obtain ⟨a,e⟩ := irr.scalar commute
  have ct (g : G) : LinearMap.trace K V (ρ g * A * ρ g⁻¹) = LinearMap.trace K V A := by
    rw [LinearMap.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have q := congrArg (LinearMap.trace K V) e
  rw [map_sum,map_smul,LinearMap.trace_one,smul_eq_mul] at q
  simp only [ct,sum_const,card_univ,nsmul_eq_mul] at q
  rw [e,q,smul_smul,mul_comm]

theorem Simple.norm [CharZero K] (irr : Simple ρ) :
    (∑ g, char ρ g * char ρ g⁻¹) = (Fintype.card G:K) := by
  classical
  let b := finBasis K V
  let d := finrank K V
  let e (g : G) (i : Fin d) := b.coord i (ρ g (b i))
  have tr (g : G) : char ρ g = ∑ i, e g i := by
    rw [char,LinearMap.trace_eq_matrix_trace K b]
    simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,e,Basis.coord_apply]
    rfl
  have basic (i j : Fin d) :
      (d:K) * ∑ g, e g i * e g⁻¹ j = if i=j then (Fintype.card G:K) else 0 := by
    have h := congrArg (fun T : End K V => b.coord i (T (b j)))
      (total irr ((b.coord j).smulRight (b i)))
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp,
      LinearMap.smulRight_apply,map_smul,map_sum,LinearMap.trace_smulRight,
      one_apply_eq_self,smul_eq_mul] at h
    simp only [e,d,mul_comm (b.coord i _ : K)]
    rw [h]
    by_cases k : i=j
    · subst j
      simp [Basis.coord_apply]
    simp [Basis.coord_apply,k,Ne.symm k]
  apply mul_left_cancel₀ (show (d:K) ≠ 0 by
    exact_mod_cast (finrank_pos (R := K) (M := V)).ne')
  calc
    _ = ∑ i, ∑ j, (d:K) * ∑ g, e g i * e g⁻¹ j := by
      simp only [tr,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [basic]

end Book.Period

/-! ## PeriodSlice -/

/-!
# Restricting a character to an invariant summand
-/

noncomputable section
namespace Book.Period
open Module Finset
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {ρ : Rep K G V} {A : End K V}

/-- An invariant projection. -/
structure Slice (ρ : Rep K G V) (A : End K V) : Prop where
  idem : IsIdempotentElem A
  comm : ∀ g, A * ρ g = ρ g * A

theorem Slice.image (u : Slice ρ A) (g : G) (x : V) (hx : x ∈ LinearMap.range A) :
    ρ g x ∈ LinearMap.range A := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨ρ g y,DFunLike.congr_fun (u.comm g) y⟩

def Slice.rep (u : Slice ρ A) : Rep K G (LinearMap.range A) where
  toFun g := (ρ g).restrict (u.image g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one,one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul,mul_apply_eq_comp]

theorem Slice.complement (u : Slice ρ A) : Slice ρ (1-A) := by
  constructor
  · change (1-A)*(1-A) = _
    rw [sub_mul,one_mul,mul_sub,mul_one,u.idem.eq,sub_self,sub_zero]
  intro g
  rw [sub_mul,mul_sub,one_mul,mul_one,u.comm]

variable [FiniteDimensional K V]

theorem Slice.trace (u : Slice ρ A) (g : G) :
    char u.rep g = LinearMap.trace K V (A * ρ g) := by
  let f := A.rangeRestrict ∘ₗ ρ g
  have r : f ∘ₗ (LinearMap.range A).subtype = u.rep g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A (ρ g x.val) = ρ g x.val
    exact ((LinearMap.isProj_range_iff_isIdempotentElem A).mpr u.idem).map_id _
      (u.image g _ x.property)
  rw [char,← r,LinearMap.trace_comp_comm']
  rfl

theorem Slice.char_add (u : Slice ρ A) (g : G) :
    char ρ g = char u.rep g + char u.complement.rep g := by
  rw [u.trace,u.complement.trace,sub_mul,one_mul,map_sub,add_sub_cancel,char]

theorem Slice.size [CharZero K] (u : Slice ρ A) :
    finrank K V = finrank K (LinearMap.range A) + finrank K (LinearMap.range (1-A)) := by
  have h := u.char_add 1
  simp only [char,map_one,LinearMap.trace_one] at h
  exact_mod_cast h

theorem Slice.mult_add [CharZero K] (u : Slice ρ A) {n : ℕ} [NeZero n] {h : G} {z : K}
    (o : h^n=1) (hz : orderOf z=n) :
    (mult ρ h z : ZMod n → ℕ) = mult u.rep h z + mult u.complement.rep h z := by
  funext i
  apply Nat.cast_injective (R := K)
  rw [Pi.add_apply,Nat.cast_add,cast_mult ρ o hz,cast_mult u.rep o hz,
    cast_mult u.complement.rep o hz]
  simp only [u.char_add,mul_add,sum_add_distrib]

end Book.Period

/-! ## PeriodParseval -/

/-!
# The sum of pairwise differences of Fourier coefficients

This identity is pointwise and uses no ordering on the field.
-/

noncomputable section
namespace Book.Period
open Finset
variable {K : Type} [Field K] {n : ℕ} [NeZero n] {z : K}

def wave (z : K) (x : ZMod n → K) (t : ZMod n) :=
  ∑ i, root z (t*i) * x i

theorem parseval (hz : orderOf z = n) (x y : ZMod n → K) :
    (∑ t, wave z x t * wave z y (-t)) = (n:K) * ∑ i, x i * y i := by
  have pair (i j : ZMod n) : (∑ t, root z (t*i) * x i * (root z (-t*j) * y j)) =
      if i=j then (n:K)*(x i * y j) else 0 := by
    calc
      _ = (∑ t, root z (t*(i-j))) * (x i * y j) := by
        rw [sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [show t*(i-j) = t*i + -t*j by ring,root_add hz]
        ring
      _ = _ := by simp only [cycle_sum hz,sub_eq_zero,ite_mul,zero_mul]
  calc
    _ = ∑ i, ∑ j, ∑ t, root z (t*i) * x i * (root z (-t*j) * y j) := by
      simp only [wave,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [pair]
      simp [mul_sum]

theorem wave_distance (hz : orderOf z = n) (x y : ZMod n → K) :
    (∑ ij : ZMod n × ZMod n, (x ij.1 - x ij.2) * (y ij.1-y ij.2)) =
      2 * ∑ t : ZMod n, if t=0 then 0 else wave z x t * wave z y (-t) := by
  have all : (∑ ij : ZMod n × ZMod n, (x ij.1 - x ij.2)*(y ij.1-y ij.2)) =
      2*((n:K) * (∑ i, x i * y i) - (∑ i, x i)*(∑ i, y i)) := by
    rw [Fintype.sum_prod_type]
    simp only [sub_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
      ← mul_sum,← sum_mul]
    ring
  have rest (t : ZMod n) :
      (if t=0 then 0 else wave z x t * wave z y (-t)) =
      wave z x t * wave z y (-t) - (if t=0 then wave z x 0 * wave z y 0 else 0) := by
    by_cases h : t=0 <;> simp [h]
  rw [all]
  simp only [rest,sum_sub_distrib,parseval hz]
  simp [wave]

end Book.Period
