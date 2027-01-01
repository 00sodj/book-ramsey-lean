import BookRamsey

/-! ## BipBorder -/

/-!
# Two bordered blocks from a Legendre pair

A symmetric first sequence and a skew second sequence allow two additional
border indices. Diagonal blocks carry the second sequence with a negative
border, and the other blocks carry the first sequence with a positive border.
The resulting symmetric matrix gives both a complete-host lower bound and
a bipartite exact value. In particular a field of order 947 supplies n = 238.
-/

namespace Book.BipBorder
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {X Y : G → ℤ}

/-- The inequality is enough in the skew condition. -/
structure Seed (X Y : G → ℤ) : Prop where
  signX : ∀ x, Sign (X x)
  signY : ∀ x, Sign (Y x)
  sumX : ∑ x, X x = -1
  sumY : ∑ x, Y x = 1
  evenX : ∀ x, X (-x) = X x
  skewY : ∀ x, 0 ≤ Y x + Y (-x)
  legendre : ∀ t, t ≠ 0 → Double.corr X Y t = -2

def block (a : ℤ) (f : G → ℤ) : Option G → Option G → ℤ
  | some x, some y => f (x+y)
  | _, _ => a

abbrev C (Y : G → ℤ) := block (-1) Y
abbrev D (X : G → ℤ) := block 1 X

def matrix (X Y : G → ℤ) (u v : Bool × Option G) : ℤ :=
  if u.1 = v.1 then C Y u.2 v.2 else D X u.2 v.2

namespace Seed
variable (h : Seed X Y)

omit [Fintype G] in
private theorem symm (X Y : G → ℤ) (u v : Bool × Option G) :
    matrix X Y u v = matrix X Y v u := by
  rcases u with ⟨i,_|x⟩ <;> rcases v with ⟨j,_|y⟩ <;>
    simp [matrix,C,D,block,eq_comm (a := i),add_comm]

include h

private theorem signs (u v : Bool × Option G) : Sign (matrix X Y u v) := by
  rcases u with ⟨i,_|x⟩ <;> rcases v with ⟨j,_|y⟩ <;>
    unfold matrix <;> split <;> first
    | exact h.signY _
    | exact h.signX _
    | exact Or.inl rfl
    | exact Or.inr rfl

private theorem sumX' (x : G) : ∑ z, X (x+z) = -1 :=
  (Equiv.sum_comp (Equiv.addLeft x) X).trans h.sumX

private theorem sumY' (x : G) : ∑ z, Y (x+z) = 1 :=
  (Equiv.sum_comp (Equiv.addLeft x) Y).trans h.sumY

private theorem rows (u : Bool × Option G) : row (matrix X Y) u = 0 := by
  rcases u with ⟨i,_|x⟩ <;> cases i <;>
    simp [row,matrix,Fintype.sum_prod_type,Fintype.sum_option,
      C,D,block,h.sumX',h.sumY'] <;> ring

private theorem aligned (x y : G) (e : x ≠ y) :
    (∑ z, (X (x+z)*X (y+z) + Y (x+z)*Y (y+z))) = -2 := by
  have a := h.legendre (y-x) (sub_ne_zero.mpr e.symm)
  unfold Double.corr at a
  rw [← Equiv.sum_comp (Equiv.addLeft x)
    (fun z => X z * X (z+(y-x)) + Y z * Y (z+(y-x)))] at a
  simpa only [show ∀ z, Equiv.addLeft x z = x+z by intro; rfl,show ∀ z, x+z+(y-x) = y+z by intro; abel] using a

private theorem mixed (x y : G) :
    (∑ z, (X (x+z)*Y (y+z) + Y (x+z)*X (y+z))) ≤ 2 := by
  rw [sum_add_distrib,← Equiv.sum_comp (Equiv.subLeft (-x-y))
    (fun z => Y (x+z) * X (y+z)),← sum_add_distrib]
  calc
    _ ≤ ∑ z, (Y (y+z) + Y (-(y+z))) := by
      apply sum_le_sum
      intro z _
      change X (x+z)*Y (y+z) + Y (x+(-x-y-z))*X (y+(-x-y-z)) ≤ _
      rw [show x+(-x-y-z) = -(y+z) by abel,show y+(-x-y-z) = -(x+z) by abel,h.evenX]
      have t := h.skewY (y+z)
      rcases h.signX (x+z) with r|r <;> rw [r] <;> omega
    _ = 2 := by
      have e : (∑ z, Y (-(y+z))) = 1 :=
        (Equiv.sum_comp ((Equiv.addLeft y).trans (Equiv.neg G)) Y).trans h.sumY
      rw [sum_add_distrib,h.sumY',e]
      decide

private theorem same (x y : Option G) (e : x ≠ y) :
    (∑ z, D X x z * D X y z) + (∑ z, C Y x z * C Y y z) ≤ 0 := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (e rfl)
    | some y => simp [Fintype.sum_option,C,D,block,h.sumX',h.sumY',sum_neg_distrib]
  | some x =>
    cases y with
    | none => simp [Fintype.sum_option,C,D,block,h.sumX',h.sumY',sum_neg_distrib]
    | some y =>
      have a := h.aligned x y (fun t => e (by rw [t]))
      rw [sum_add_distrib] at a
      simp only [Fintype.sum_option,C,D,block]
      omega

private theorem diff (x y : Option G) :
    (∑ z, D X x z * C Y y z) + (∑ z, C Y x z * D X y z) ≤ 0 := by
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [C,D,block,sum_const,card_univ,nsmul_eq_mul]
      omega
    | some y => simp [Fintype.sum_option,C,D,block,h.sumX',h.sumY',sum_neg_distrib]
  | some x =>
    cases y with
    | none => simp [Fintype.sum_option,C,D,block,h.sumX',h.sumY',sum_neg_distrib]
    | some y =>
      have a := h.mixed x y
      rw [sum_add_distrib] at a
      simp only [Fintype.sum_option,C,D,block]
      omega

private theorem nonpos (u v : Bool × Option G) (e : u ≠ v) :
    dot (matrix X Y) u v ≤ 0 := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  rw [dot,Fintype.sum_prod_type,Fintype.sum_bool]
  cases i <;> cases j
  · exact h.same x y (fun t => e (by rw [t]))
  · exact h.diff x y
  · rw [add_comm]
    exact h.diff x y
  · rw [add_comm]
    exact h.same x y (fun t => e (by rw [t]))

theorem balanced : KFour.Balanced (matrix X Y) :=
  ⟨⟨symm X Y,h.signs⟩,h.rows,h.nonpos⟩

theorem witness {m : ℕ} (size : Fintype.card G + 1 = 2*m) : KLift.Witness m :=
  ⟨_,_,_,by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_option,size]; omega,h.balanced⟩

end Seed

section Field
open Szekeres

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem symmetric_char (x : Szekeres.G F) : Szekeres.X (-x) = Szekeres.X x := by
  let v : F := x.toMul.val
  let w : F := (-x).toMul.val
  have inv : w * v = 1 := by
    change (((x.toMul.val)⁻¹ : Fˣ) : F) * (x.toMul.val : F) = 1
    simp
  have e : (1+w)*v = 1+v := by rw [add_mul,one_mul,inv,add_comm]
  have t := congrArg (quadraticChar F) e
  have a : quadraticChar F v = 1 := x.toMul.property
  rw [map_mul,a,mul_one] at t
  exact t

theorem field (F : Type) [Field F] [Fintype F] (m : ℕ)
    (size : Fintype.card F + 1 = 4*m) : KLift.Witness m := by
  classical
  let _ : Fintype (Szekeres.G F) := Fintype.ofFinite _
  obtain ⟨sz,a,b,x,y,t,c⟩ := Szekeres.skew_data F (by omega)
  have h : Seed (Szekeres.X (F := F)) Szekeres.Y := ⟨a,b,x,y,symmetric_char,t,c⟩
  exact h.witness (by omega)

end Field

theorem prime_power (p e m : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (size : p^e + 1 = 4*m) : KLift.Witness m := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  exact field (GaloisField p e) m (by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he,size])

theorem witness_238 : KLift.Witness 237 :=
  prime_power 947 1 237 (by decide +kernel) (by decide) (by decide)

end Book.BipBorder

namespace Book.Bip

theorem border_prime_power (p e n : ℕ) (hp : p.Prime) (he : e ≠ 0) (hn : 2 ≤ n)
    (size : p^e+5=4*n) : IsRamsey n (4*n-3) := by
  have a := (BipBorder.prime_power p e (n-1) hp he (by omega)).bip (by omega)
  rwa [show 4*(n-1)+1 = 4*n-3 by omega,show n-1+1=n by omega] at a

theorem value_238 : IsRamsey 238 949 := BipBorder.witness_238.bip (by decide)

end Book.Bip

theorem Book.KTwo.lower_238 : ∀ j, j < 949 → ¬ Book.KTwo.Forces j 238 :=
  Book.BipBorder.witness_238.lower
