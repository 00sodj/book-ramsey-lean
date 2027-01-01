import BookRamsey
import BookSymmetry

/-! ## OffsetDouble -/

/-!
# Two opposite layers with an arbitrary difference of the degrees

The diagonal coefficient need not be zero. For nonzero lag the same
two autocorrelations give a certificate, while the lag zero and the
total sum give a necessary bound on the difference of the degrees.
-/

namespace Book.Double
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G] {A B : G → ℤ} {n : ℕ}

structure Offset (A B : G → ℤ) : Prop where
  symm : ∀ x, A (-x) = A x
  off : ∀ x, x ≠ 0 → Sign (A x)
  sign : ∀ x, Sign (B x)
  sumA : ∑ x, A x = 2*A 0
  sumB : ∑ x, B x = 1
  bound : ∀ d, d ≠ 0 → corr A B d ≤ 0

private theorem sums (A B : G → ℤ) (u : Bool × G) :
    row (K A B) u - 2*K A B u u =
      (∑ x, B x) + (if u.1 then -(∑ x, A x) + 2*A 0 else (∑ x, A x) - 2*A 0) := by
  rcases u with ⟨i,x⟩
  have f (C : G → ℤ) : (∑ z, C (z-x)) = ∑ z, C z := (Equiv.subRight x).sum_comp C
  have g (C : G → ℤ) : (∑ z, C (x-z)) = ∑ z, C z := (Equiv.subLeft x).sum_comp C
  unfold row
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases i <;> simp only [K, sub_self, sum_neg_distrib, f, g, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem Offset.realize (h : Offset A B) (sz : Fintype.card G + 1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  classical
  have size : Fintype.card (Bool × G) + 2 = 4*n := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have valid := valid_of h.symm h.off h.sign
  have row1 (u : Bool × G) : row (K A B) u - 2*K A B u u = 1 := by
    rw [sums,h.sumA,h.sumB]
    split <;> ring
  refine ⟨consecutive_upper n (by omega), fun m hm => ?_⟩
  apply witness valid _ _ (by omega)
  all_goals
    intro i j ne eq
    have z := four_pages valid ne eq
    have v := dot_le_of h.bound i j ne
    have a := row1 i
    have b := row1 j
    omega

theorem total_corr (A B : G → ℤ) :
    (∑ d, corr A B d) = (∑ x, A x)^2 + (∑ x, B x)^2 := by
  unfold corr
  rw [sum_comm]
  have f (C : G → ℤ) (x : G) : (∑ d, C (x+d)) = ∑ d, C d := Equiv.sum_comp (Equiv.addLeft x) C
  simp_rw [sum_add_distrib,← mul_sum,f,← sum_mul,pow_two]

theorem Offset.excess [DecidableEq G] (h : Offset A B) :
    (∑ d ∈ univ.erase 0, -corr A B d) = 2*(Fintype.card G:ℤ) - 2 - 3*(A 0)^2 := by
  have diag : corr A B 0 = 2*(Fintype.card G:ℤ) - 1 + (A 0)^2 := by
    have a (z : G) : A z * A (z+0) + B z * B (z+0) =
        2 + (if z=0 then (A 0)^2-1 else 0) := by
      rw [add_zero]
      by_cases e : z=0
      · subst z
        rcases h.sign 0 with s|s <;> rw [s] <;> simp <;> ring
      rw [ite_eq_right e]
      rcases h.off z e with a|a <;> rcases h.sign z with b|b <;> rw [a,b] <;> decide
    unfold corr
    simp_rw [a]
    simp [sum_add_distrib]
    ring
  rw [sum_neg_distrib,sum_erase_eq_sub (mem_univ 0),diag,total_corr,h.sumA,h.sumB]
  ring

theorem Offset.necessary (h : Offset A B) (sz : Fintype.card G + 1 = 2*n) :
    3*(A 0)^2 ≤ 4*(n:ℤ)-4 := by
  classical
  have e := h.excess
  have s : 0 ≤ 2*(Fintype.card G:ℤ) - 2 - 3*(A 0)^2 :=
    e ▸ sum_nonneg fun i hi => neg_nonneg.mpr (h.bound i (mem_erase.mp hi).1)
  omega

/-- Even without the sum conditions on the two layers, avoidance
forces the cross word to have sum one. -/
theorem cross_one [DecidableEq G] (sym : ∀ z, A (-z) = A z)
    (off : ∀ z, z ≠ 0 → Sign (A z)) (sgn : ∀ z, Sign (B z))
    (sz : Fintype.card G + 1 = 2*n) (free : Bifold.Avoid (K A B) n) :
    ∑ x, B x = 1 := by
  have size : Fintype.card (Bool × G) + 2 = 4*n := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have h (y : G) : (∑ x, B x) * B y ≤ B y := by
    have ne : (false,(0:G)) ≠ (true,y) := by simp
    have e := four_pages (valid_of sym off sgn) ne (rfl : K A B (false,0) (true,y) = _)
    have a := free _ _ ne
    have m : dot (K A B) (false,0) (true,y) = 0 := by
      unfold dot
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      change (∑ z, B (z-0) * -A (y-z)) + (∑ z, A (z-0) * B (y-z)) = 0
      rw [← (Equiv.subLeft y).sum_comp (fun z => B (z-0) * -A (y-z)), ← sum_add_distrib]
      exact sum_eq_zero fun i _ => by
        change B (y-i-0) * -A (y-(y-i)) + A (i-0) * B (y-i) = 0
        rw [sub_zero,sub_sub_cancel,sub_zero]
        ring
    have r := sums A B (false,0)
    have s := sums A B (true,y)
    simp only [Bool.false_eq_true,↓reduceIte] at r s
    rw [m,show K A B (false,0) (true,y) = B y by simp [K]] at e
    rw [show K A B (false,0) (true,y) = B y by simp [K]] at a
    rcases sgn y with v|v <;> rw [v] at e a ⊢ <;> norm_num at e a ⊢ <;> omega
  have u := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← mul_sum] at u
  have t : (∑ x, B x) ≠ 0 := by
    have r (x : G) : B x % 2 = 1 := by rcases sgn x with z|z <;> rw [z] <;> decide
    let k (x : G) := B x / 2
    have p (x : G) : B x = 2*k x+1 := by unfold k; have := r x; omega
    have f : (∑ x, B x) = 2*(∑ x,k x)+Fintype.card G := by
      rw [sum_congr rfl (fun x _ => p x),sum_add_distrib,← mul_sum]
      simp
    omega
  have z := mul_self_nonneg (∑ x, B x)
  have w : (∑ x, B x) ≤ 1 := by nlinarith
  omega

end Book.Double

/-! ## Shift60 -/

/-!
# Adjacent book numbers at n = 60

The signed words are derived from Wesley's public NearlyDiagonalBooks data
(wjwesley/Ramsey-constructions on GitHub).
Bit i is set for a negative entry. At zero the first word takes value 2.
-/
namespace Book.Shift60

open Fin.CommRing
abbrev G := Fin 119

def A (x : G) : ℤ :=
  if x.val = 0 then 2 else if Nat.testBit
    0x208ac7e92d4cfcc33f32b497e35104 x.val then -1 else 1

def B (x : G) : ℤ :=
  if Nat.testBit
    0x3e4e1c8648f75e0ae4d4d520d7a83e x.val then -1 else 1

def keep (x : G) : Bool := Nat.testBit 0x10204081020468d1a346af5ebfffe x.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 36000000 in
theorem checked : Double.Offset A B where
  symm := by decide +kernel
  off := by
    intro x hx
    have hv : x.val ≠ 0 := fun k => hx (Fin.ext k)
    simp only [A, ite_eq_right hv, Sign]
    split <;> simp
  sign := by
    intro x
    unfold B Sign
    split <;> simp
  sumA := by decide +kernel
  sumB := by decide +kernel
  bound := Double.by_orbits (A := A) (B := B) 18 86 (by decide +kernel) keep 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Book.Shift60

theorem Book.value_59_60 : Book.IsBookRamsey 59 60 239 := by
  apply Book.Double.Offset.realize (n := 60) Book.Shift60.checked
  simp [Book.Shift60.G]

/-! ## Shift72 -/

/-!
# Adjacent book numbers at n = 72

The signed words are derived from Wesley's public NearlyDiagonalBooks data
(wjwesley/Ramsey-constructions on GitHub).
Bit i is set for a negative entry. At zero the first word takes value 2.
-/
namespace Book.Shift72

open Fin.CommRing
abbrev G := Fin 143

def A (x : G) : ℤ :=
  if x.val = 0 then 2 else if Nat.testBit
    0xd8d05e51b8668a5dffba51661d8a7a0b1b0 x.val then -1 else 1

def B (x : G) : ℤ :=
  if Nat.testBit
    0x1379f262a6b3814ab087ded5afc45317360c x.val then -1 else 1

def keep (x : G) : Bool := Nat.testBit 0x1002004008010020040088312e25d6bffe x.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 36000000 in
theorem checked : Double.Offset A B where
  symm := by decide +kernel
  off := by
    intro x hx
    have hv : x.val ≠ 0 := fun k => hx (Fin.ext k)
    simp only [A, ite_eq_right hv, Sign]
    split <;> simp
  sign := by
    intro x
    unfold B Sign
    split <;> simp
  sumA := by decide +kernel
  sumB := by decide +kernel
  bound := Double.by_orbits (A := A) (B := B) 14 92 (by decide +kernel) keep 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Book.Shift72

theorem Book.value_71_72 : Book.IsBookRamsey 71 72 287 := by
  apply Book.Double.Offset.realize (n := 72) Book.Shift72.checked
  simp [Book.Shift72.G]

/-! ## Shift86 -/

/-!
# Adjacent book numbers at n = 86

An independent cyclic search recovered this previously known value.
Bit i is set for a negative entry. At zero the first word takes value 2.
-/
namespace Book.Shift86

open Fin.CommRing
abbrev G := Fin 171

def A (x : G) : ℤ :=
  if x.val = 0 then 2 else if Nat.testBit
    0x774356807678d90d38ea36c571cb09b1e6e016ac2ee x.val then -1 else 1

def B (x : G) : ℤ :=
  if Nat.testBit
    0x18a47cdde247a49e334aa41d40011bcfd4ba9fde16d x.val then -1 else 1

def keep (x : G) : Bool := Nat.testBit 0x40000000002300e011054a1cf3b5e x.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 36000000 in
theorem checked : Double.Offset A B where
  symm := by decide +kernel
  off := by
    intro x hx
    have hv : x.val ≠ 0 := fun k => hx (Fin.ext k)
    simp only [A, ite_eq_right hv, Sign]
    split <;> simp
  sign := by
    intro x
    unfold B Sign
    split <;> simp
  sumA := by decide +kernel
  sumB := by decide +kernel
  bound := Double.by_orbits (A := A) (B := B) 103 88 (by decide +kernel) keep 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Book.Shift86

theorem Book.value_85_86 : Book.IsBookRamsey 85 86 343 := by
  apply Book.Double.Offset.realize (n := 86) Book.Shift86.checked
  simp [Book.Shift86.G]
