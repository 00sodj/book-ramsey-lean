import BookRamsey
import BookGraph405

/-! ## QuartetFrame -/

/-!
A four-circulant construction of symmetric weighing matrices.
A is skew with its origin removed. C and D are symmetric.
B is unrestricted, so this also allows data outside the good matrices.
The array uses a column permutation and sign changes of a Goethals–Seidel array.
The sum of the four autocorrelations determines its entire Gram matrix.
-/

namespace Book.Quartet
open Finset Propus

variable {G : Type} [AddCommGroup G] [Fintype G]

/- The correlation conventions and shift identities follow Book.PropusFrame. -/
private theorem shift (f g : G → ℤ) (x y : G) :
    (∑ z, f (z+x) * g (z+y)) = corr f g (y-x) := by
  rw [corr, ← Equiv.sum_comp (Equiv.addRight x) (fun z => f z * g (z+(y-x)))]
  apply sum_congr rfl
  intro z _
  change f (z+x) * g (z+y) = f (z+x) * g (z+x+(y-x))
  rw [show z+x+(y-x) = z+y by abel]

private theorem swap (f g : G → ℤ) (x y : G) :
    corr f g (x-y) = corr g f (y-x) := by
  rw [← shift,← shift]
  apply sum_congr rfl
  intro z _
  rw [mul_comm]

private theorem revcorr (f g : G → ℤ) (t : G) :
    corr (back f) (back g) t = corr g f t := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.neg G) (fun z => back f z * back g (z+t))]
  rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun z => g z * f (z+t))]
  apply sum_congr rfl
  intro z _
  change f (- -z) * g (-(-z+t)) = g (z + -t) * f (z + -t + t)
  rw [neg_neg,show -(-z+t) = z + -t by abel,show z + -t + t = z by abel,mul_comm]

private theorem halfrev (f g : G → ℤ) (t : G) :
    corr f (back g) t = corr g (back f) t := by
  have h : back (back f) = f := by funext z; simp [back]
  simpa only [h] using revcorr (back f) g t

private theorem np (f g : G → ℤ) (x y : G) :
    corr f g (-y - x) = corr g f (y - -x) := by
  rw [swap,show x - -y = y - -x by abel]

variable [DecidableEq G]

structure Data (a b c d : G → ℤ) : Prop where
  zero : a 0 = 0
  aSign : ∀ t, t ≠ 0 → Sign (a t)
  bSign : ∀ t, Sign (b t)
  cSign : ∀ t, Sign (c t)
  dSign : ∀ t, Sign (d t)
  skew : ∀ t, a (-t) = -a t
  evenC : ∀ t, c (-t) = c t
  evenD : ∀ t, d (-t) = d t
  energy : ∀ t, corr a a t + corr b b t + corr c c t + corr d d t =
    if t = 0 then 4*(Fintype.card G : ℤ)-1 else 0

abbrev Pos (G : Type) := (Bool × Bool) × G

def weigh (a b c d : G → ℤ) : Pos G → Pos G → ℤ
  | ((false,false),x), ((false,false),z) => b (z + x)
  | ((false,false),x), ((false,true),z) => -a (z + -x)
  | ((false,false),x), ((true,false),z) => d (z + x)
  | ((false,false),x), ((true,true),z) => -c (z + x)
  | ((false,true),x), ((false,false),z) => a (z + -x)
  | ((false,true),x), ((false,true),z) => b (z + x)
  | ((false,true),x), ((true,false),z) => c (z + x)
  | ((false,true),x), ((true,true),z) => d (z + x)
  | ((true,false),x), ((false,false),z) => d (z + x)
  | ((true,false),x), ((false,true),z) => c (z + x)
  | ((true,false),x), ((true,false),z) => -back b (z + x)
  | ((true,false),x), ((true,true),z) => -a (z + -x)
  | ((true,true),x), ((false,false),z) => -c (z + x)
  | ((true,true),x), ((false,true),z) => d (z + x)
  | ((true,true),x), ((true,false),z) => a (z + -x)
  | ((true,true),x), ((true,true),z) => -back b (z + x)

namespace Data
variable {a b c d : G → ℤ}

set_option maxHeartbeats 1400000 in
theorem orth (h : Data a b c d) (u v : Pos G) :
    dot (weigh a b c d) u v =
      if u = v then 4*(Fintype.card G : ℤ)-1 else 0 := by
  rcases u with ⟨⟨p,i⟩,x⟩
  rcases v with ⟨⟨q,j⟩,y⟩
  have E := h.energy (y-x)
  simp only [sub_eq_zero,eq_comm (a := y) (b := x)] at E
  have bc : back c = c := funext h.evenC
  have bd : back d = d := funext h.evenD
  have cd (t : G) : corr d c t = corr c d t := by simpa only [bc,bd] using revcorr d c t
  have cb (t : G) : corr c (back b) t = corr b c t := by simpa only [bc] using halfrev c b t
  have db (t : G) : corr d (back b) t = corr b d t := by simpa only [bd] using halfrev d b t
  have rb (t : G) : corr (back b) c t = corr c b t := by simpa only [bc] using revcorr b c t
  have rd (t : G) : corr (back b) d t = corr d b t := by simpa only [bd] using revcorr b d t
  cases p <;> cases i <;> cases q <;> cases j <;>
    simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,weigh,mul_neg,neg_mul,neg_neg,
      sum_add_distrib,sum_neg_distrib,shift,np,revcorr,cd,cb,db,rb,rd,
      Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,and_true,
      false_and,and_false,↓reduceIte] <;> linarith

def frame (h : Data a b c d) : Compact.Frame (Pos G) where
  D := weigh a b c d
  rev u := ((u.1.1,!u.1.2),u.2)
  inv := by rintro ⟨⟨p,i⟩,x⟩; simp
  symm := by
    rintro ⟨⟨p,i⟩,x⟩ ⟨⟨q,j⟩,y⟩
    have ha : a (y + -x) = -a (x + -y) := by
      rw [← h.skew,show -(x + -y) = y + -x by abel]
    cases p <;> cases i <;> cases q <;> cases j <;>
      simp only [weigh,ha,add_comm y x,neg_neg]
  zero := by
    rintro ⟨⟨p,i⟩,x⟩
    cases p <;> cases i <;> simp [weigh,h.zero]
  full := by
    rintro ⟨⟨p,i⟩,x⟩ ⟨⟨q,j⟩,y⟩ ne
    have k (u : (p,!i) = (q,j)) : y + -x ≠ 0 := by
      intro eq
      rw [← sub_eq_add_neg] at eq
      exact ne (Prod.ext u (sub_eq_zero.mp eq).symm)
    cases p <;> cases i <;> cases q <;> cases j <;>
      simp only [weigh,back] <;>
      first
      | exact h.bSign _
      | exact Amicable.neg_sign (h.bSign _)
      | exact h.cSign _
      | exact Amicable.neg_sign (h.cSign _)
      | exact h.dSign _
      | exact h.aSign _ (k rfl)
      | exact Amicable.neg_sign (h.aSign _ (k rfl))
  orth u v ne := by rw [h.orth,ite_eq_right ne]

theorem exact_value (h : Data a b c d) :
    IsBookRamsey (4*Fintype.card G-1) (4*Fintype.card G+1)
      (16*Fintype.card G+1) := by
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have e := h.frame.exact_value (n := 4*Fintype.card G+1)
    (by simp [Pos,Fintype.card_prod]) (by omega) (by omega)
  rwa [show 4*Fintype.card G+1-2 = 4*Fintype.card G-1 by omega,
    show 4*(4*Fintype.card G+1)-3 = 16*Fintype.card G+1 by omega] at e

end Data

end Book.Quartet

/-! ## Quartet413 -/

/-!
Four length-103 words discovered by the order-three multiplier search
in work/v7_reflect/gs413.c. Bit i at index i is one for a positive sign.
For the skew word we discard index zero and use the integer zero.
The kernel checks all 103 correlation equalities independently of the search.
-/

namespace Book.Quartet.Case413

private def word (w : ℕ) (i : Fin 103) : ℤ :=
  if w.testBit i.val then 1 else -1

def a (i : Fin 103) : ℤ :=
  if i = 0 then 0 else word 1154531379024787829700822152846 i

def b : Fin 103 → ℤ := word 6786332755438685830098697082129

def c : Fin 103 → ℤ := word 7260575264940003624135846798811

def d : Fin 103 → ℤ := word 6034464367250506473803755181107

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem checked : Data a b c d := by
  constructor
  · rfl
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Book.Quartet.Case413

namespace Book

theorem value_411_413 : IsBookRamsey 411 413 1649 := by
  simpa only [Fintype.card_fin] using Quartet.Case413.checked.exact_value

end Book

/-! ## Odd425 -/

/-!
The new entry at 413 joins the previous interval to the marked,
amicable and finite field constructions through 425.
-/

namespace Book

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 24000 in
theorem gap_two_odd_through_425 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 425) (ho : Odd n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  by_cases h : n ≤ 411
  · exact gap_two_odd_through_411 n lo h ho
  obtain ⟨k,hk⟩ := ho
  have a : 206 ≤ k := by omega
  have b : k ≤ 212 := by omega
  subst n
  interval_cases k
  · exact value_411_413
  · exact value_413_415
  · exact amicable_skew 103 1 1 (by decide) (by decide) (by decide)
  · exact szekeres 419 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 419 1 (by decide +kernel) (by decide) ⟨209,rfl⟩
  · exact odd_prime_power 421 1 (by decide +kernel) (by decide) ⟨210,rfl⟩
  · exact amicable_skew 211 1 0 (by decide) (by decide) (by decide)

end Book
