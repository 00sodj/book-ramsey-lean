import BookRamsey
import BookFactorFive

/-! ## LatinNine -/

/-!
# A factor of nine for ordinary and bipartite Ramsey numbers

On the 36 points of (ℤ/6)², the difference matrix comes from the three
directions of the cyclic Latin square. The sum matrix comes from an
18-element set with nonpositive periodic autocorrelations away from zero.
The difference and sum matrices commute. Reflecting the columns of the
skew-core construction produces a symmetric balanced matrix on 36q points.
-/

namespace Book
namespace LatinNine
open Finset

section Group
variable {G : Type} [AddCommGroup G] [Fintype G] {h c : G → ℤ}

def diff (h : G → ℤ) (i j : G) := h (i-j)
def plus (c : G → ℤ) (i j : G) := c (i+j)

structure Data (h c : G → ℤ) : Prop where
  signH : ∀ x, Sign (h x)
  signC : ∀ x, Sign (c x)
  evenH : ∀ x, h (-x) = h x
  rows : ∑ x, c x = 0
  zero : ∀ d, d ≠ 0 → ∑ x, h x * h (x+d) = 0
  nonpos : ∀ d, d ≠ 0 → ∑ x, c x * c (x+d) ≤ 0

theorem Data.symm (a : Data h c) (i j : G) : diff h i j = diff h j i := by
  unfold diff
  rw [← a.evenH (i-j),neg_sub]

omit [Fintype G] in
theorem plus_symm (c : G → ℤ) (i j : G) : plus c i j = plus c j i := by
  rw [plus,plus,add_comm i j]

theorem Data.side (a : Data h c) : BipMultiplier.Side (diff h) (plus c) := by
  refine ⟨⟨fun i j => a.signH _,?_⟩,fun i j => a.signC _,⟨?_,?_⟩,?_⟩
  · intro i j ij
    have e := a.zero (j-i) (sub_ne_zero.mpr ij.symm)
    rw [← (Equiv.subLeft i).sum_comp (fun x => h x * h (x+(j-i)))] at e
    change ∑ k, h (i-k) * h (i-k+(j-i)) = 0 at e
    simpa only [dot,diff,show ∀ k : G, i-k+(j-i) = j-k from fun k => by abel] using e
  · intro i
    exact (Equiv.sum_comp (Equiv.addLeft i) c).trans a.rows
  · intro i j ij
    have e := a.nonpos (j-i) (sub_ne_zero.mpr ij.symm)
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun x => c x * c (x+(j-i)))] at e
    change ∑ k, c (i+k) * c (i+k+(j-i)) ≤ 0 at e
    simpa only [dot,plus,show ∀ k : G, i+k+(j-i) = j+k from fun k => by abel] using e
  · intro i j
    unfold BipMultiplier.cross diff plus
    rw [← Equiv.sum_comp (Equiv.addLeft (i-j)) (fun k => h (i-k) * c (j+k))]
    apply sum_congr rfl
    intro k _
    change h (i-(i-j+k)) * c (j+(i-j+k)) = _
    rw [show i-(i-j+k) = j-k by abel,show j+(i-j+k) = i+k by abel,mul_comm]

end Group

section Reflected
variable {F I : Type} [Zero F] [Fintype F] [Fintype I] {e : ℤ}
    (p : Reflected.Kernel F e) {H C : I → I → ℤ}

private def rev : F ≃ F := ⟨p.rev,p.rev,p.inv,p.inv⟩

private def core (x y : F) := p.D x (p.rev y)

private theorem core_ok : BipSkew.Core (core p) where
  diag := p.zero
  sign x y ne := p.full x (p.rev y) (p.inv.injective.ne ne)
  skew x y := eq_neg_of_add_eq_zero_left (p.cross x y)
  rows x := ((rev p).sum_comp (p.D x)).trans (p.rows x)
  corr x y ne := ((rev p).sum_comp (fun z => p.D x z * p.D y z)).trans (p.orth x y ne)

variable [DecidableEq F]

private def refl : F × I ≃ F × I := Equiv.prodCongr (rev p) (Equiv.refl I)

/-- Reflect only the first coordinate on the column side. -/
def block (H C : I → I → ℤ) (u v : F × I) :=
  BipMultiplier.array (core p) H C u (refl p v)

omit [Fintype I] in
private theorem entry (x y : F) (i j : I) :
    block p H C (x,i) (y,j) =
      p.D x y * H i j + if x = p.rev y then C i j else 0 := by
  change p.D x (p.rev (p.rev y)) * H i j + (if x = p.rev y then C i j else 0) = _
  rw [p.inv]

theorem balanced (a : BipMultiplier.Side H C)
    (s : ∀ i j, H i j = H j i) (t : ∀ i j, C i j = C j i) :
    KFour.Balanced (block p H C) := by
  let A := BipMultiplier.array (core p) H C
  have g : Bip.Good A := BipMultiplier.good (core_ok p) a
  refine ⟨⟨?_,fun i j => BipMultiplier.full (core_ok p) a i (refl p j)⟩,?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    have eq : x = p.rev y ↔ y = p.rev x := by
      constructor <;> intro r <;> subst_vars <;> exact (p.inv _).symm
    simp only [entry,p.symm x y,s i j,t i j,eq]
  · intro i
    exact ((refl p).sum_comp (A i)).trans (g.rows i)
  · intro i j ne
    exact ((refl p).sum_comp (fun z => A i z * A j z)).trans_le (g.off i j ne)

end Reflected

/-- Any such group data of order 4u give a symmetric witness at uq+1. -/
theorem Data.lift {G : Type} [AddCommGroup G] [Fintype G] {h c : G → ℤ}
    (a : Data h c) {u : ℕ} (size : Fintype.card G = 4*u)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3) :
    KLift.Witness (u*p^e) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  let d := Reflected.paleyKernel (F := GaloisField p e) (by rw [card]; exact hq)
  exact ⟨GaloisField p e × G,inferInstance,block d (diff h) (plus c),
    by rw [Fintype.card_prod,card,size]; ring,balanced d a.side a.symm (plus_symm c)⟩

abbrev Grid := Fin 6 × Fin 6

def latin (z : Grid) : ℤ :=
  if z ≠ 0 ∧ (z.1 = 0 ∨ z.2 = 0 ∨ z.1 = z.2) then -1 else 1

def word (z : Grid) : ℤ :=
  if (0xb8b3c8173 : ℕ).testBit (z.1.val + 6*z.2.val) then -1 else 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem checked : Data latin word := by
  constructor
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  all_goals decide +kernel

theorem skew {X : Type} [Fintype X] {D : X → X → ℤ} (d : BipSkew.Core D)
    {q : ℕ} (size : Fintype.card X = q) (hq : 0 < q) :
    Bip.IsRamsey (9*q+1) (36*q+1) := by
  have a := checked.side
  have e : Bip.tr (diff latin) = diff latin := funext fun i => funext fun j => checked.symm j i
  have f : Bip.tr (plus word) = plus word := funext fun i => funext fun j => plus_symm word j i
  rw [show 36*q+1 = 4*(9*q)+1 by omega]
  exact BipMultiplier.lift d a (by rw [e,f];exact a) (by decide) size (by decide) hq

end LatinNine

theorem KLift.nine (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3) :
    KLift.Witness (9*p^e) :=
  LatinNine.checked.lift (by decide) p e hp he hq

theorem Bip.nine_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3) :
    Bip.IsRamsey (9*p^e+1) (36*p^e+1) := by
  rw [show 36*p^e+1 = 4*(9*p^e)+1 by omega]
  exact (KLift.nine p e hp he hq).bip (Nat.mul_pos (by decide) (pow_pos hp.pos _))

theorem KTwo.nine_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3)
    (bad : ¬∃ a b : ℕ, 36*p^e+1 = a^2+b^2) :
    KTwo.IsRamsey (9*p^e+1) (36*p^e+1) := by
  have gt : 0 < p^e := pow_pos hp.pos _
  rw [show 36*p^e+1 = 4*(9*p^e)+1 by omega] at bad ⊢
  exact (KLift.nine p e hp he hq).nonsquare (by omega) bad

end Book
