import BookRamsey
import BookQuartet
import BookHigher
import BookDoubling
import BookFactorFive
import BookEightResults
import BookMarked
import BookKiyasu

/-! ## QuartetSkew -/

/-!
The same four words used at 413 also supply a skew conference matrix.
Use the Goethals–Seidel construction of Book.BipGS and the deletion
and squaring constructions of Book.BipSkew and Book.SquareGraph.
-/

namespace Book.Quartet
open Finset

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c d : G → ℤ}

def quad (a b c d : G → ℤ) : BipGS.Quad G := ⟨a,b,c,d⟩

theorem Data.goethals (h : Data a b c d) :
    BipSkew.Conference (quad a b c d).array := by
  apply BipGS.Quad.conference
  refine ⟨h.zero,h.aSign,h.bSign,h.cSign,h.dSign,h.skew,?_⟩
  intro t ht
  change (∑ z, (a z * a (z+t) + (b z * b (z+t) + c z * c (z+t) + d z * d (z+t)))) = 0
  have E := h.energy t
  rw [ite_eq_right ht] at E
  simp only [sum_add_distrib]
  simpa only [Propus.corr,add_assoc] using E

end

namespace Case413

theorem skew : BipSkew.Conference (quad a b c d).array := checked.goethals

theorem order : Fintype.card (Fin 4 × Fin 103) = 412 := by simp

theorem square (k : ℕ) :
    MarkedHadamard.ConferenceOrder ((2^k*412-1)^2) := by
  classical
  obtain ⟨Y,iY,T,g,s⟩ := skew.powers k
  rw [order] at s
  have hk : 1 ≤ 2^k := pow_pos (by decide : 0 < (2:ℕ)) k
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  refine ⟨_,_,_,?_,SquareGraph.checked (BipSkew.core y g)⟩
  rw [Fintype.card_prod,Fintype.card_coe,card_erase_of_mem (mem_univ y),
    card_univ,s,pow_two]

theorem square_values (k : ℕ) : ConferenceValues ((2^k*412-1)^2) := by
  have hk : 1 ≤ 2^k := pow_pos (by decide : 0 < (2:ℕ)) k
  apply (square k).all_eight
  · exact le_trans (show 5 ≤ 411^2 by decide) (Nat.pow_le_pow_left (by omega) _)
  · rw [Nat.pow_mod,show (2^k*412-1)%4=3 by omega]

end Case413
end Book.Quartet

namespace Book.Bip
open Quartet.Case413

theorem value_412 : IsRamsey 412 1645 := of_skew skew (by decide) order

theorem powers_412 (k : ℕ) : IsRamsey (2^k*412) (4*(2^k*412)-3) :=
  skew_powers skew order (by decide) k

theorem five_412 (k : ℕ) :
    IsRamsey (5*(2^k*412-1)+1) (20*(2^k*412-1)+1) := by
  obtain ⟨Y,iY,T,g,s⟩ := skew.powers k
  rw [order] at s
  have hk : 1 ≤ 2^k := pow_pos (by decide : 0 < (2:ℕ)) k
  exact five_skew g (by omega) (by omega)

end Book.Bip

/-! ## PlainPropus -/

/-!
Ordinary propus Hadamard matrices, without the marked-column requirements.
This is the orthogonality argument from Book.MarkedPropus with only the
hypotheses actually used to prove the Hadamard identity.
-/

namespace Book.Propus
open Finset Barrier

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

structure Unmarked (a c d : G → ℤ) : Prop where
  aSign : ∀ t, Sign (a t)
  cSign : ∀ t, Sign (c t)
  dSign : ∀ t, Sign (d t)
  even : ∀ t, d (-t) = d t
  energy : ∀ t, 2*corr a a t + corr c c t + corr d d t =
    if t = 0 then 4*(Fintype.card G : ℤ) else 0

namespace Unmarked
section Shift
omit [DecidableEq G]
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

private theorem halfleft (f g : G → ℤ) (t : G) :
    corr (back f) g t = corr (back g) f t := by
  have h : back (back g) = g := by funext z; simp [back]
  simpa only [h] using revcorr f (back g) t

private theorem np (f g : G → ℤ) (x y : G) :
    corr f g (-y - x) = corr g f (y - -x) := by
  rw [swap,show x - -y = y - -x by abel]

end Shift

variable {a c d : G → ℤ} (h : Unmarked a c d)
include h

theorem orth (u v : (Bool × G) × Bool) :
    dot (weigh a c d) u v =
      if u = v then 4*(Fintype.card G : ℤ) else 0 := by
  rcases u with ⟨⟨b,x⟩,i⟩
  rcases v with ⟨⟨e,y⟩,j⟩
  have E := h.energy (y-x)
  simp only [sub_eq_zero,eq_comm (a := y) (b := x)] at E
  cases b <;> cases i <;> cases e <;> cases j <;>
    simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,weigh,mul_neg,neg_mul,neg_neg,
      sum_add_distrib,sum_neg_distrib,shift,np,revcorr,halfrev c a,halfleft c a,
      Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,and_true,
      false_and,and_false,↓reduceIte] <;> linarith

theorem hadamard : Hadamard (weigh a c d) := by
  refine ⟨⟨?_,?_⟩,fun u v ne => (h.orth u v).trans (ite_eq_right ne)⟩
  · rintro ⟨⟨b,x⟩,i⟩ ⟨⟨e,y⟩,j⟩
    have hd : d (y + -x) = d (x + -y) := by
      rw [← h.even (y + -x),show -(y + -x) = x + -y by abel]
    cases b <;> cases i <;> cases e <;> cases j <;>
      simp only [weigh,hd,add_comm y x]
  · rintro ⟨⟨b,x⟩,i⟩ ⟨⟨e,y⟩,j⟩
    have neg {z : ℤ} (hz : Sign z) : Sign (-z) := by
      rcases hz with rfl | rfl <;> unfold Sign <;> decide
    cases b <;> cases i <;> cases e <;> cases j <;>
      simp only [weigh,back] <;>
      first | exact h.aSign _ | exact h.cSign _ | exact h.dSign _
            | exact neg (h.aSign _) | exact neg (h.cSign _) | exact neg (h.dSign _)

end Unmarked
end Book.Propus

/-! ## PlainPropus412 -/

/-!
The three sign words are obtained from N. A. Balonin and D. Ž. Đoković,
"Symmetric Hadamard matrices of orders 268, 412, 436 and 604",
https://arxiv.org/pdf/1803.08787, Table 1, first family at v = 103.
The orbit multiplier group is {1,46,56}. The ordering a,c,d is X₂,X₁,X₄.
The words have positive sign at a set bit, negative sign on the named sets.
The conversion from the published representatives is in propus412.py.
-/

namespace Book.Propus.Case412

private def word (w : ℕ) (i : Fin 103) : ℤ :=
  if w.testBit i.val then 1 else -1

def a : Fin 103 → ℤ := word 2804578830398439289243920112931
def c : Fin 103 → ℤ := word 8384718120663685891853275742183
def d : Fin 103 → ℤ := word 8665033456332497455934481398455

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem checked : Unmarked a c d := by
  constructor
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem symmetric : Barrier.Hadamard (weigh a c d) := checked.hadamard

theorem order : Fintype.card ((Bool × Fin 103) × Bool) = 412 := by simp

end Book.Propus.Case412

/-! ## Quartet412Values -/

/-!
Two different constructions of order 412 feed the mixed-core argument.
The skew one is from Quartet413, the symmetric one from PlainPropus412.
-/

namespace Book

theorem KLift.from_order_412 : KLift.Witness 411 :=
  KLift.of_skew_symmetric Quartet.Case413.skew Propus.Case412.symmetric
    Quartet.Case413.order Propus.Case412.order

theorem KTwo.value_412 : KTwo.IsRamsey 412 1645 :=
  KLift.from_order_412.nonsquare (by decide)
    (KTwo.not_two_squares (p:=7) (by decide) (by decide) (by decide) (by decide))

theorem KLift.at_413 : KLift.Witness 412 := by
  simpa using KLift.one.multiply Propus.Case412.symmetric Propus.Case412.order

theorem KTwo.lower_413 : ∀ m, m < 1649 → ¬KTwo.Forces m 413 := KLift.at_413.lower

theorem Bip.value_413 : Bip.IsRamsey 413 1649 := KLift.at_413.bip (by decide)

theorem quartet_values :
    IsBookRamsey 411 413 1649 ∧ Bip.IsRamsey 413 1649 ∧
    KTwo.IsRamsey 412 1645 ∧ Bip.IsRamsey 412 1645 :=
  ⟨value_411_413,Bip.value_413,KTwo.value_412,Bip.value_412⟩

end Book

/-! ## QuartetKiyasu -/

/-!
Doubled skew conferences from Quartet413 feed the marked Yamada–Kiyasu
construction whenever the larger prime power has the required size.
K. Kumar's list of symmetric constructions also includes order 3292
via a skew conference of order 412. Here the input is Quartet413.
https://github.com/vatskishan03/Hadamard/blob/main/symmetric/README.md
-/

namespace Book

theorem Quartet.Case413.kiyasu (k p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (size : 2*(2^k*412) = p^e + 3) :
    IsBookRamsey (p^e+1) (p^e+2) (4*p^e+7) ∧
    IsBookRamsey (4*p^e+5) (4*p^e+7) (16*p^e+25) := by
  obtain ⟨Y,iY,T,g,s⟩ := skew.powers k
  rw [order] at s
  exact Kiyasu.prime_power g p e hp he (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem simultaneous_823_3291 :
    IsBookRamsey 822 823 3291 ∧ IsBookRamsey 3289 3291 13161 :=
  Quartet.Case413.kiyasu 0 821 1 (by decide +kernel) (by decide) (by decide)

end Book

/-! ## ReflectedBound -/

/-!
# A bound on the order of the reflected blocks

The two column-sum identities and the Gram identities alone imply a
sum of squares equal to h(16-h). This restricts the reflected construction
with one special block, independently of the field size.
-/

namespace Book.Reflected

open Finset
variable {I : Type} [Fintype I]

private def col (M : I → I → ℤ) (i : I) := ∑ j, M j i

private theorem col_sq (M : I → I → ℤ) :
    (∑ i, col M i ^ 2) = ∑ j, ∑ k, dot M j k := by
  unfold col dot
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem full_norm (M : I → I → ℤ) (x : I) (h : ∀ i, Sign (M x i)) :
    dot M x x = (Fintype.card I : ℤ) := by
  have e (i : I) : M x i * M x i = 1 := by rcases h i with s|s <;> rw [s] <;> decide
  simp [dot,e]

private theorem full_grid (M : I → I → ℤ) (hs : ∀ i j, M i j = M j i)
    (hv : ∀ i j, Sign (M i j)) (ho : ∀ i j, i ≠ j → dot M i j = 0) :
    (∑ i, row M i ^ 2) = (Fintype.card I : ℤ)^2 := by
  classical
  have eq (i : I) : row M i = col M i := sum_congr rfl fun _ _ => hs i _
  have h (i : I) : ∑ j, dot M i j = (Fintype.card I : ℤ) := by
    rw [sum_eq_single i]
    · exact full_norm M i (hv i)
    · exact fun j _ ne => ho _ _ ne.symm
    · simp
  simp_rw [eq]
  rw [col_sq]
  simp [h,sq]

private theorem two_grid (U V : I → I → ℤ)
    (u : ∀ i j, Sign (U i j)) (v : ∀ i j, Sign (V i j))
    (o : ∀ i j, i ≠ j → dot U i j + dot V i j = 0) :
    (∑ i, col U i ^ 2) + (∑ i, col V i ^ 2) = 2 * (Fintype.card I : ℤ)^2 := by
  classical
  have h (i : I) : ∑ j, (dot U i j + dot V i j) = 2*(Fintype.card I : ℤ) := by
    rw [sum_eq_single i]
    · rw [full_norm U i (u i),full_norm V i (v i),two_mul]
    · exact fun j _ ne => o _ _ ne.symm
    · simp
  rw [col_sq,col_sq,← sum_add_distrib]
  simp_rw [← sum_add_distrib,h]
  rw [sum_const, card_univ,nsmul_eq_mul]
  ring

private theorem total_col (U : I → I → ℤ) : (∑ i, col U i) = ∑ i, row U i := sum_comm

namespace Kit
variable {e : ℤ} (b : Kit I e)

theorem total_C : (∑ i, row b.C i) = 2 * (Fintype.card I : ℤ) := by
  have a (i : I) : col (b.Q 1) i + col (b.Q (-1)) i = 4 - 2 * row b.C i := by
    unfold col
    linarith [b.rowHC 1 (by unfold Sign; decide) i,b.rowHC (-1) (by unfold Sign; decide) i]
  have s := sum_congr (s₁:=univ) rfl (fun i _ => a i)
  rw [sum_add_distrib,total_col,total_col,← sum_add_distrib] at s
  simp only [b.rowQ,sum_const_zero,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum] at s
  linarith

/-- Exact deficit formula, valid for either sign of the reflected kernel. -/
theorem deficit (he : Sign e) :
    (∑ i, (row b.H i + 4*e*b.H i i)^2) =
      (Fintype.card I : ℤ) * (16 - Fintype.card I) := by
  have h := full_grid b.H (fun i j => (b.symm i j).2.1)
    (fun i j => (b.signs i j).2.1) b.orth
  have c := full_grid b.C (fun i j => (b.symm i j).2.2)
    (fun i j => (b.signs i j).2.2)
    (fun i j ne => (b.norm i j).symm.trans (b.orth i j ne))
  have q := two_grid (b.Q 1) (b.Q (-1)) (b.signQ 1 (by unfold Sign; decide))
    (b.signQ (-1) (by unfold Sign; decide)) b.dotQ
  have eq (i : I) : (row b.H i + 4*e*b.H i i)^2 =
      col (b.Q 1) i ^ 2 + col (b.Q (-1)) i ^ 2 - 2*(row b.C i)^2 -
        (row b.H i)^2 + 8*row b.C i := by
    have p : col (b.Q 1) i = 2 + 2*e*b.H i i + row b.H i - row b.C i := by
      unfold col
      linarith [b.rowHC 1 (by unfold Sign; decide) i]
    have n : col (b.Q (-1)) i = 2 - 2*e*b.H i i - row b.H i - row b.C i := by
      unfold col
      linarith [b.rowHC (-1) (by unfold Sign; decide) i]
    rw [p,n]
    rcases he with rfl|rfl <;> rcases (b.signs i i).2.1 with t|t <;> rw [t] <;> ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,q,h,c,b.total_C]
  ring

include b in
theorem card_le (he : Sign e) : Fintype.card I ≤ 16 := by
  have n := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (row b.H i + 4*e*b.H i i))
  rw [b.deficit he] at n
  by_contra! h
  exact (not_lt_of_ge n) (mul_neg_of_pos_of_neg (by omega) (by omega))

theorem rigid (he : Sign e) (hs : Fintype.card I = 16) (i : I) :
    row b.H i = -(4*e*b.H i i) := by
  have z := b.deficit he
  rw [hs] at z
  norm_num at z
  have w := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (row b.H j + 4*e*b.H j j))).mp
    z i (mem_univ i)
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp w)

end Kit
end Book.Reflected
