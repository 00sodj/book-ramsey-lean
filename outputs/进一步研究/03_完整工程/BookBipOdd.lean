import BookRamsey
import BookFactorFive
import BookHigher

/-! ## BipCoupled -/

/-!
# Two signed rows per Hadamard index

Let D be a conference graph or a skew conference core. In each case
a Hadamard matrix of order 4u can be used twice to attain the bipartite
Ramsey bound for n = 2uq+1. The two choices of signed permutation
matrices turn the mixed product into a symmetric or skew matrix.
-/

namespace Book.BipCoupled
open Finset Amicable BipMultiplier

section Generic

variable {I V : Type} [Fintype I] [Fintype V]
    {D : V → V → ℤ} {H C : I → I → ℤ}

variable {t : ℤ}

structure Kernel (t : ℤ) (D : V → V → ℤ) : Prop where
  diag : ∀ i, D i i = 0
  sign : ∀ i j, i ≠ j → Sign (D i j)
  swap : ∀ i j, D j i = -(t * D i j)
  rows : ∀ i, row D i = 0
  corr : ∀ i j, i ≠ j → dot D i j = -1

theorem of_skew (d : BipSkew.Core D) : Kernel 1 D :=
  ⟨d.diag,d.sign,fun i j => by rw [one_mul];exact d.skew j i,d.rows,d.corr⟩

theorem of_symmetric (d : Conference D) : Kernel (-1) D :=
  ⟨d.diag,d.valid.2,fun i j => by rw [neg_one_mul,neg_neg];exact d.valid.1 j i,d.balanced,d.corr⟩

structure Side (t : ℤ) (H C : I → I → ℤ) : Prop where
  had : Design.Hadamard H
  full : Bip.Full C
  good : Bip.Good C
  commute : ∀ i j, cross H C i j = t * cross C H i j

section Array
variable [DecidableEq V]

theorem full (h : Kernel t D) (a : Side t H C) : Bip.Full (array D H C) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y
  · subst y
    simpa [array,h.diag] using a.full i j
  · simpa [array,e] using prod_sign (h.sign x y e) (a.had.sign i j)

private theorem array_rows (h : Kernel t D) (a : Side t H C) (x : V) (i : I) : row (array D H C) (x,i) = 0 := by
  have e : ∑ z, D x z = 0 := h.rows x
  have c : ∑ k, C i k = 0 := a.good.rows i
  unfold row
  rw [Fintype.sum_prod_type,sum_comm]
  simp [array,sum_add_distrib,← sum_mul,e,c]

private theorem products (h : Kernel t D) (a : Side t H C) (x y : V) (i j : I) :
    dot (array D H C) (x,i) (y,j) = dot D x y * dot H i j + if x=y then dot C i j else 0 := by
  have each (k : I) :
      (∑ z, array D H C (x,i) (z,k) * array D H C (y,j) (z,k)) =
        dot D x y * (H i k * H j k) +
        D x y * (H i k * C j k) + D y x * (C i k * H j k) +
        (if x=y then C i k * C j k else 0) := by
    have e : (∑ z, (D x z * H i k) * (D y z * H j k)) =
        dot D x y * (H i k * H j k) := by
      unfold dot
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    simp only [array, add_mul, mul_add, sum_add_distrib, e]
    by_cases n : x=y
    · subst y
      simp [mul_ite,ite_mul]
      ring
    · simp [mul_ite,ite_mul,n]
      ring
  have c : D x y * cross H C i j + D y x * cross C H i j = 0 := by
    rw [a.commute, h.swap x y]
    ring
  unfold dot
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [each, sum_add_distrib, ← mul_sum]
  unfold cross at c
  rw [add_assoc _ (D x y * _),c,add_zero]
  by_cases e : x=y <;> simp [e,dot]

theorem good (h : Kernel t D) (a : Side t H C) : Bip.Good (array D H C) := by
  refine ⟨fun ⟨x,i⟩ => array_rows h a x i, ?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ ne
  rw [products h a]
  by_cases e : x=y
  · subst y
    have n : i ≠ j := fun a => ne (by rw [a])
    simpa [a.had.ortho i j n] using a.good.off i j n
  · rw [h.corr _ _ e, ite_eq_right e]
    by_cases e' : i = j
    · subst j
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by decide)
        (sum_nonneg (fun _ _ => mul_self_nonneg _))) le_rfl
    · simp [a.had.ortho _ _ e']

end Array

theorem lift (d : Kernel t D) (e : Kernel t (Bip.tr D)) (a : Side t H C) (b : Side t (Bip.tr H) (Bip.tr C))
    {u q : ℕ} (ci : Fintype.card I = 4*u) (cv : Fintype.card V = q)
    (hu : 0 < u) (hq : 0 < q) : Bip.IsRamsey (u*q+1) (4*(u*q)+1) := by
  classical
  have hpos : 0 < u*q := Nat.mul_pos hu hq
  rw [show 4*(u*q)+1 = 4*(u*q+1)-3 by omega]
  refine Bip.exact_of_good (full d a) (good d a) ?_ (by omega) ?_
  · rw [transpose]
    exact good e b
  · rw [Fintype.card_prod,ci,cv]
    ring

end Generic

open Matrix in
/-- Move the mixed-product relation to the column side by multiplying
on both sides by the transpose of the Hadamard matrix. -/
theorem exchange {X : Type} [Fintype X] {P Q : X → X → ℤ} {t : ℤ}
    (p : Design.Hadamard P) (h : ∀ i j, cross P Q i j = t * cross Q P i j) (i j : X) :
    cross (Bip.tr P) (Bip.tr Q) i j = t * cross (Bip.tr Q) (Bip.tr P) i j := by
  classical
  let A : Matrix X X ℤ := Matrix.of P
  let B : Matrix X X ℤ := Matrix.of Q
  let n : ℤ := Fintype.card X
  have nz : n ≠ 0 := by
    unfold n
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty X from ⟨i⟩)).ne'
  have gram : Aᵀ * A = n • 1 := by
    ext x y
    by_cases e : x=y
    · subst y
      simp [Matrix.mul_apply,A,n,square_sign (p.sign _ _)]
    · simpa [Matrix.mul_apply,A,e] using Design.columns p x y e
  have m : A * Bᵀ = t • (B * Aᵀ) := by
    ext x y
    simpa [Matrix.mul_apply,A,B,cross] using h x y
  have relation : n • (Bᵀ * A) = n • (t • (Aᵀ * B)) := by
    calc
      _ = Aᵀ * (A * Bᵀ) * A := by rw [← Matrix.mul_assoc Aᵀ,gram,Matrix.smul_mul,
        Matrix.one_mul,Matrix.smul_mul]
      _ = Aᵀ * (t • (B * Aᵀ)) * A := by rw [m]
      _ = _ := by
        rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc Aᵀ,Matrix.mul_assoc B,
          gram,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,smul_comm]
  have a := congrArg (fun Z : Matrix X X ℤ => Z j i) relation
  simp only [Matrix.smul_apply,smul_eq_mul] at a
  have b := mul_left_cancel₀ nz a
  simpa only [cross,Bip.tr,Matrix.mul_apply,Matrix.transpose_apply,A,B,Matrix.of_apply,
    mul_comm (Q _ j),mul_comm (P _ j)] using b

end Book.BipCoupled

/-! ## BipSignedPair -/

/-!
# Explicit signed permutations for the doubled Hadamard construction

Index each row of P by a pair (i,x) with i ∈ Fin 4. The two components
of the doubled block are permuted and signed in the i-coordinate.
The check of the two signed permutations has just eight row labels.
-/

namespace Book.BipCoupled
open Finset BipMultiplier Amicable

abbrev Label := Bool × Fin 4

structure Rule where
  index : Label → Bool → Fin 4
  coeff : Label → Bool → ℤ

def phase (mode : Bool) : ℤ := if mode then -1 else 1

def base : Rule where
  index i _ := i.2
  coeff i b := if i.1 = b then 1 else -1

def pair (mode : Bool) : Rule where
  index i b :=
    if i.1 = b then
      if mode then ![1,0,3,2] i.2 else i.2
    else
      if mode then ![2,3,0,1] i.2 else ![1,0,3,2] i.2
  coeff i b :=
    if i.1 = b then ![1,-1,1,-1] i.2
    else if mode then ![1,-1,-1,1] i.2 else 1

def mixed (u v : Rule) (i j : Label) : ℤ :=
  ∑ b, if u.index i b = v.index j b then u.coeff i b * v.coeff j b else 0

private theorem sign_pair : ∀ m i b, Sign ((pair m).coeff i b) := by
  unfold Sign
  decide +kernel

private theorem sign_base : ∀ i b, Sign (base.coeff i b) := by
  unfold Sign
  decide +kernel

private theorem ortho_pair : ∀ m i j, i ≠ j → mixed (pair m) (pair m) i j = 0 := by
  decide +kernel

private theorem dot_base : ∀ i j, i ≠ j → mixed base base i j ≤ 0 := by
  decide +kernel

private theorem commute : ∀ m i j, mixed (pair m) base i j =
    phase m * mixed base (pair m) i j := by decide +kernel

section Lifts
variable {Y : Type} [Fintype Y] {P : Fin 4 × Y → Fin 4 × Y → ℤ}

def mat (u : Rule) (P : Fin 4 × Y → Fin 4 × Y → ℤ)
    (i j : Bool × Fin 4 × Y) : ℤ :=
  u.coeff (i.1,i.2.1) j.1 * P (u.index (i.1,i.2.1) j.1,i.2.2) j.2

private theorem signed (p : Design.Hadamard P) {u : Rule}
    (s : ∀ i b, Sign (u.coeff i b)) : Bip.Full (mat u P) :=
  fun _ _ => prod_sign (s _ _) (p.sign _ _)

private theorem inner [DecidableEq Y] (p : Design.Hadamard P)
    (u v : Rule) (i j : Label) (x y : Y) :
    cross (mat u P) (mat v P) (i.1,i.2,x) (j.1,j.2,y) =
      if x = y then (Fintype.card (Fin 4 × Y) : ℤ) * mixed u v i j else 0 := by
  have gram (r s : Fin 4) :
      dot P (r,x) (s,y) =
        if (r,x) = (s,y) then (Fintype.card (Fin 4 × Y) : ℤ) else 0 := by
    by_cases e : (r,x) = (s,y)
    · rw [ite_eq_left e,e]
      simp [dot,square_sign (p.sign _ _)]
    rw [ite_eq_right e,p.ortho _ _ e]
  have each (b : Bool) : (∑ k, mat u P (i.1,i.2,x) (b,k) * mat v P (j.1,j.2,y) (b,k)) =
      u.coeff i b * v.coeff j b * dot P (u.index i b,x) (v.index j b,y) := by
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun k _ => mul_mul_mul_comm _ _ _ _
  rw [cross,Fintype.sum_prod_type]
  simp only [each,gram,Prod.mk.injEq]
  by_cases e : x = y
  · rw [ite_eq_left e,mixed,mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [e,and_true]
    split <;> ring
  simp [e]

theorem hadamard (p : Design.Hadamard P) (m : Bool) : Design.Hadamard (mat (pair m) P) := by
  classical
  refine ⟨signed p (sign_pair m),?_⟩
  rintro ⟨a,i,x⟩ ⟨b,j,y⟩ ne
  have e := inner p (pair m) (pair m) (a,i) (b,j) x y
  change cross (mat (pair m) P) (mat (pair m) P) (a,i,x) (b,j,y) = 0
  rw [e]
  split
  · rename_i h
    have n : (a,i) ≠ (b,j) := fun k => ne (by simp_all)
    rw [ortho_pair m _ _ n,mul_zero]
  rfl

theorem good_base (p : Design.Hadamard P) : Bip.Good (mat base P) := by
  classical
  constructor
  · rintro ⟨a,i,x⟩
    cases a <;> simp [row,Fintype.sum_prod_type,mat,base]
  rintro ⟨a,i,x⟩ ⟨b,j,y⟩ ne
  have e := inner p base base (a,i) (b,j) x y
  change cross (mat base P) (mat base P) (a,i,x) (b,j,y) ≤ 0
  rw [e]
  split
  · rename_i h
    have n : (a,i) ≠ (b,j) := fun k => ne (by simp_all)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (dot_base _ _ n)
  exact le_rfl

theorem left (p : Design.Hadamard P) (m : Bool) :
    Side (phase m) (mat (pair m) P) (mat base P) := by
  classical
  refine ⟨hadamard p m,signed p sign_base,good_base p,?_⟩
  rintro ⟨a,i,x⟩ ⟨b,j,y⟩
  rw [inner p (pair m) base (a,i) (b,j) x y,inner p base (pair m) (a,i) (b,j) x y,
    commute]
  split <;> ring

theorem right (p : Design.Hadamard P) (m : Bool) :
    Side (phase m) (Bip.tr (mat (pair m) P)) (Bip.tr (mat base P)) := by
  have a := left p m
  refine ⟨⟨fun i j => a.had.sign j i,Design.columns a.had⟩,
    a.full.transpose,?_,exchange a.had a.commute⟩
  have e : Bip.tr (mat base P) = mat base (Bip.tr P) := by
    funext i j
    simp only [Bip.tr,mat,base,eq_comm (a := j.1)]
  rw [e]
  exact good_base (P := Bip.tr P) ⟨fun i j => p.sign j i,Design.columns p⟩

end Lifts
end Book.BipCoupled

/-! ## BipDoubledHadamard -/

/-!
# A doubled Hadamard construction for odd parameters

A Hadamard matrix of order 4u and a conference graph or a skew core
of order q suffice for n = 2uq+1. In particular u = 3 and q = 79
supply the missing case in the odd interval up to 593.
-/

namespace Book
namespace BipCoupled

variable {V X : Type} [Fintype V] [Fintype X] {D : V → V → ℤ} {P : X → X → ℤ}
    {q u : ℕ}

/-- The row construction is invariant under arbitrary relabelling of P. -/
theorem doubled (p : Design.Hadamard P) (size : Fintype.card X = 4*u)
    (hu : 0 < u) (m : Bool) (d : Kernel (phase m) D) (e : Kernel (phase m) (Bip.tr D))
    (cv : Fintype.card V = q) (hq : 0 < q) :
    Bip.IsRamsey (2*u*q+1) (4*(2*u*q)+1) := by
  classical
  let f : Fin 4 × Fin u ≃ X := Fintype.equivOfCardEq
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,size])
  let A (i j : Fin 4 × Fin u) := P (f i) (f j)
  have a : Design.Hadamard A := by
    refine ⟨fun i j => p.sign _ _,?_⟩
    intro i j ne
    exact (f.sum_comp (fun k => P (f i) k * P (f j) k)).trans
      (p.ortho _ _ (f.injective.ne ne))
  exact lift d e (left a m) (right a m) (by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega) cv (by omega) hq

theorem skew (p : Design.Hadamard P) (size : Fintype.card X = 4*u)
    (hu : 0 < u) (d : BipSkew.Core D) (cv : Fintype.card V = q) (hq : 0 < q) :
    Bip.IsRamsey (2*u*q+1) (4*(2*u*q)+1) :=
  doubled p size hu false (of_skew d) (of_skew d.transpose) cv hq

theorem symm (p : Design.Hadamard P) (size : Fintype.card X = 4*u)
    (hu : 0 < u) (d : Conference D) (cv : Fintype.card V = q) (hq : 0 < q) :
    Bip.IsRamsey (2*u*q+1) (4*(2*u*q)+1) := by
  have eq : Bip.tr D = D := funext fun i => funext fun j => d.valid.1 j i
  exact doubled p size hu true (of_symmetric d) (by rw [eq]; exact of_symmetric d) cv hq

theorem skew_conference (p : Design.Hadamard P) (size : Fintype.card X = 4*u)
    (hu : 0 < u) (d : BipSkew.Conference D) (cv : Fintype.card V = q+1) (hq : 0 < q) :
    Bip.IsRamsey (2*u*q+1) (4*(2*u*q)+1) := by
  classical
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact skew p size hu (BipSkew.core b d)
    (by rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ,cv,Nat.add_sub_cancel]) hq

end BipCoupled

namespace Bip

theorem doubled_hadamard {X : Type} [Fintype X] {P : X → X → ℤ} {u : ℕ}
    (a : Design.Hadamard P) (size : Fintype.card X = 4*u) (hu : 0 < u)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (odd : Odd (p^e)) :
    IsRamsey (2*u*p^e+1) (4*(2*u*p^e)+1) := by
  have hq : 0 < p^e := pow_pos hp.pos _
  by_cases r : p^e%4 = 1
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨F,iF,D,card,d⟩ := has_conference_of_prime_power p e he r
    exact BipCoupled.symm a size hu d card hq
  obtain ⟨k,hk⟩ := odd
  obtain ⟨V,iV,H,S,c,h⟩ := Amicable.available_paley p e hp he (by omega)
  exact BipCoupled.skew_conference a size hu (D := S) ⟨h.diag,h.sign,h.skew,h.orth⟩ c hq

theorem doubled_paley (r f u p e : ℕ) (hr : r.Prime) (hf : f ≠ 0)
    (size : r^f+1 = 4*u) (hp : p.Prime) (he : e ≠ 0) (odd : Odd (p^e)) :
    IsRamsey (2*u*p^e+1) (4*(2*u*p^e)+1) := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let _ := Fintype.ofFinite (GaloisField r f)
  have card : Fintype.card (GaloisField r f) = r^f := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card r f hf]
  have a := Design.paley_hadamard (F := GaloisField r f) (by omega)
  exact doubled_hadamard a (by rw [Fintype.card_option,card]; exact size) (by omega)
    p e hp he odd

theorem six_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (odd : Odd (p^e)) :
    IsRamsey (6*p^e+1) (4*(6*p^e)+1) :=
  doubled_paley 11 1 3 p e (by decide) (by decide) (by decide) hp he odd

theorem value_475 : IsRamsey 475 1897 :=
  six_prime_power 79 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)

theorem odd_through_593 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 593)
    (odd : n % 2 = 1) : IsRamsey n (4*n-3) := by
  by_cases e : n = 475
  · subst n
    exact value_475
  exact odd_through_593_except_475 n lo hi odd e

end Bip
end Book
