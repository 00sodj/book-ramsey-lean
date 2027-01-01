import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# A symmetric Hadamard matrix of order 652

The entries below are constructed from six explicitly given ternary
functions on (ℤ/3ℤ)^4. The final statement uses Mathlib's predicates
on an ordinary integer matrix, indexed by Fin 652 on both axes.
-/

namespace Book
open Finset
variable {V : Type} [Fintype V]
def Sign (x : ℤ) : Prop := x = -1 ∨ x = 1
def dot (K : V → V → ℤ) (x y : V) : ℤ := ∑ z, K x z * K y z
end Book

namespace Book.Barrier
variable {I : Type} [Fintype I]

structure Signed (H : I → I → ℤ) : Prop where
  symm : ∀ i j, H i j = H j i
  sign : ∀ i j, Sign (H i j)

structure Hadamard (H : I → I → ℤ) : Prop extends Signed H where
  orth : ∀ i j, i ≠ j → dot H i j = 0

end Book.Barrier

namespace Book.Propus
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G]
/-- Periodic cross correlation, with additive notation for the index group. -/
def corr (f g : G → ℤ) (t : G) : ℤ := ∑ z, f z * g (z + t)

def back (f : G → ℤ) (t : G) : ℤ := f (-t)

end Book.Propus

namespace Book.Amicable
open Finset Barrier

variable {T : Type} [Fintype T]

/-- Inner product of a row from each of two matrices. -/
def gram (A B : T → T → ℤ) (i j : T) : ℤ := ∑ k, A i k * B j k

theorem prod_sign {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

theorem neg_sign {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> unfold Sign <;> decide

theorem square_sign {a : ℤ} (ha : Sign a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

/-- Exactly one of the entries is nonzero, and that entry is a sign. -/
def Separate (x y : ℤ) : Prop := (Sign x ∧ y = 0) ∨ (x = 0 ∧ Sign y)

/-- L(A,B) has diagonal blocks A+B and off-diagonal blocks A-B. -/
def combine (A B : T → T → ℤ) (u v : T × Bool) : ℤ :=
  A u.1 v.1 + if u.2 = v.2 then B u.1 v.1 else -B u.1 v.1

theorem combine_gram (A B C D : T → T → ℤ) (u v : T × Bool) :
    gram (combine A B) (combine C D) u v =
      2 * gram A C u.1 v.1 + (if u.2 = v.2 then 2 else -2) * gram B D u.1 v.1 := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  have sum_bit (z : T) :
      (∑ c, combine A B (x,a) (z,c) * combine C D (y,b) (z,c)) =
        2 * (A x z * C y z) + (if a = b then 2 else -2) * (B x z * D y z) := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, combine, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte] <;> ring
  unfold gram
  rw [Fintype.sum_prod_type]
  simp_rw [sum_bit]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

end Book.Amicable

namespace Book.Kiyasu
open Finset Amicable

abbrev L := Fin 4
abbrev Block := L → L → ℤ
def unit {T : Type} [DecidableEq T] (x y : T) : ℤ := if x = y then 1 else 0

private def four {α : Type} (a b c d : α) (i : L) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def B : Block := four
  (four (-1) (-1) (-1) (-1)) (four (-1) 1 (-1) 1)
  (four (-1) (-1) 1 1) (four (-1) 1 1 (-1))
def C : Block := four
  (four (-1) 1 (-1) (-1)) (four (-1) 1 1 1)
  (four (-1) (-1) 1 (-1)) (four 1 1 1 (-1))
def P : Block := four
  (four 1 0 0 0) (four 0 0 0 (-1))
  (four 0 0 (-1) 0) (four 0 (-1) 0 0)
def Q : Block := four
  (four 0 (-1) 0 (-1)) (four 1 0 1 0)
  (four 0 (-1) 0 1) (four 1 0 (-1) 0)
def R : Block := four
  (four 0 (-1) 0 1) (four (-1) 0 1 0)
  (four 0 1 0 1) (four 1 0 1 0)
def D : Block := four
  (four 1 0 0 0) (four 0 0 0 1)
  (four 0 0 (-1) 0) (four 0 1 0 0)
def E : Block := four
  (four 0 0 1 0) (four 0 1 0 0)
  (four 1 0 0 0) (four 0 0 0 (-1))

theorem Bsym : ∀ i j, B i j = B j i := by decide +kernel
theorem Bsign : ∀ i j, Sign (B i j) := by unfold Sign; decide +kernel
theorem Csign : ∀ i j, Sign (C i j) := by unfold Sign; decide +kernel
theorem Bprod : ∀ i j, dot B i j = 4 * unit i j := by decide +kernel
theorem Cprod : ∀ i j, dot C i j = 4 * unit i j := by decide +kernel
theorem Ctprod : ∀ i j, (∑ k, C k i * C k j) = 4 * unit i j := by decide +kernel
theorem border : ∀ i j, (∑ k, B i k * C k j) + 2 * gram C P i j = 0 := by decide +kernel
theorem corner : ∀ i : L, i ≠ 0 → i ≠ 2 → B i i = B i 0 * B i 2 := by decide +kernel
theorem marks : ∀ i, P i i + (R i i - E i i) = C 0 i * C 2 i := by decide +kernel

abbrev Index (T : Type) := L ⊕ ((T × L) × Bool)

end Book.Kiyasu

/-!
# Two ternary arrays in the four-coordinate marked frame

For each of the two arrays the three input words have coefficients
in {0,1,-1}. Two words are even. The third occurs twice in each
row, with the argument reversed on odd coordinates. Its autocorrelation
therefore has coefficient two, without an evenness requirement.
-/

namespace Book.Kiyasu.Ternary
open Finset Amicable Propus

/-- The second and fourth coordinates use the reversed third word. -/
def left (i : L) : Bool := i == 0 || i == 2

def X (v : Bool) : Block := if v then D else P
def Y (v : Bool) : Block := if v then E else fun i j => if left i then E i j else -E i j
def Z (v : Bool) : Block := if v then R else fun i j => if left i then Q i j else -Q i j

private theorem symmetric : ∀ v i j,
    X v i j = X v j i ∧ Y v i j = Y v j i ∧ Z v i j = Z v j i ∧
      (left i = left j → Z v i j = 0) := by decide +kernel

private theorem products : ∀ v i j,
    gram (X v) (X v) i j = unit i j ∧
    gram (Y v) (Y v) i j = unit i j ∧
    gram (Z v) (Z v) i j = 2 * unit i j ∧
    gram (Y v) (X v) i j = -gram (X v) (Y v) i j ∧
    gram (Z v) (X v) i j = -gram (X v) (Z v) i j ∧
    gram (Z v) (Y v) i j = -gram (Y v) (Z v) i j ∧
    (left i = left j → gram (X v) (Z v) i j = 0 ∧ gram (Y v) (Z v) i j = 0) := by
  decide +kernel

private theorem disjoint : ∀ i j,
    (Sign (P i j) ∧ Sign (D i j) ∧ Y false i j = 0 ∧ E i j = 0 ∧
      Z false i j = 0 ∧ R i j = 0) ∨
    (P i j = 0 ∧ D i j = 0 ∧ Sign (Y false i j) ∧ Sign (E i j) ∧
      Z false i j = 0 ∧ R i j = 0) ∨
    (P i j = 0 ∧ D i j = 0 ∧ Y false i j = 0 ∧ E i j = 0 ∧
      Sign (Z false i j) ∧ Sign (R i j)) := by
  unfold Sign
  decide +kernel

private theorem diag : ∀ i, D i i = P i i ∧ Y false i i = -E i i ∧
    Z false i i = 0 ∧ R i i = 0 := by decide +kernel

variable {G : Type} [AddCommGroup G]

def turn (i : L) (f : G → ℤ) : G → ℤ := if left i then f else back f

def layer (v : Bool) (a b c : G → ℤ) (x y : G × L) : ℤ :=
  a (y.1-x.1) * X v x.2 y.2 + b (y.1-x.1) * Y v x.2 y.2 +
    turn x.2 c (y.1-x.1) * Z v x.2 y.2

private theorem reverse (i j : L) (c : G → ℤ) (h : left i ≠ left j) :
    turn i c = back (turn j c) := by
  funext t
  cases hi : left i <;> cases hj : left j <;> simp [turn,back,hi,hj] at h ⊢

variable {a b c d e f : G → ℤ}

theorem layer_symm (v : Bool) (ha : back a = a) (hb : back b = b)
    (x y : G × L) : layer v a b c x y = layer v a b c y x := by
  have eq (g : G → ℤ) (h : back g = g) : g (y.1-x.1) = g (x.1-y.1) := by
    have r := congrFun h (x.1-y.1)
    simpa [back] using r
  obtain ⟨hx,hy,hz,w⟩ := symmetric v x.2 y.2
  rw [layer,layer,eq a ha,eq b hb,hx,hy,← hz]
  by_cases t : left x.2 = left y.2
  · rw [w t]
    simp
  simp [reverse x.2 y.2 c t,back]

private theorem sign_times {x y : ℤ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> unfold Sign <;> decide

private theorem mul_sep {x y r s : ℤ} (h : Separate x y) (u : Sign r) (v : Sign s) :
    Separate (x*r) (y*s) := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨sign_times a u,by rw [b,zero_mul]⟩
  · exact Or.inr ⟨by rw [a,zero_mul],sign_times b v⟩

theorem layer_sep (ha : ∀ z, Separate (a z) (d z))
    (hb : ∀ z, Separate (b z) (e z)) (hc : ∀ z, Separate (c z) (f z))
    (x y : G × L) :
    Separate (layer false a b c x y) (layer true d e f x y) := by
  let t := y.1 - x.1
  have h : Separate (turn x.2 c t) (turn x.2 f t) := by
    unfold turn
    split
    · exact hc t
    · exact hc (-t)
  have simplify : ∀ i j, X false i j = P i j ∧ X true i j = D i j ∧
      Y true i j = E i j ∧ Z true i j = R i j := fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨p,q,r,s⟩ := simplify x.2 y.2
  simp only [layer,p,q,r,s]
  rcases disjoint x.2 y.2 with ⟨u,v,w,g,k,l⟩ | ⟨u,v,w,g,k,l⟩ | ⟨u,v,w,g,k,l⟩
  · simpa only [w,g,k,l,mul_zero,add_zero] using mul_sep (ha t) u v
  · simpa only [u,v,k,l,mul_zero,add_zero,zero_add] using mul_sep (hb t) w g
  · simpa only [u,v,w,g,mul_zero,zero_add] using mul_sep h k l

theorem layer_diag (ha : a 0 + d 0 = 1) (hb : b 0 - e 0 = 1) (x : G) (i : L) :
    layer false a b c (x,i) (x,i) + layer true d e f (x,i) (x,i) =
      C 0 i * C 2 i := by
  obtain ⟨g,h,r,s⟩ := diag i
  simp only [layer,sub_self]
  change a 0 * P i i + b 0 * Y false i i + turn i c 0 * Z false i i +
    (d 0 * D i i + e 0 * E i i + turn i f 0 * R i i) = _
  rw [← marks i,g,h,r,s]
  linear_combination P i i * ha - E i i * hb

variable [Fintype G]

theorem layer_rows (ha : ∑ z, a z = 1) (hb : ∑ z, b z = 0)
    (hc : ∑ z, c z = 0) (x : G) (i j : L) :
    (∑ y, layer false a b c (x,i) (y,j)) = P i j := by
  have ht : ∑ z, turn i c z = 0 := by
    unfold turn
    split
    · exact hc
    · exact (Equiv.sum_comp (Equiv.neg G) c).trans hc
  have r (g : G → ℤ) : (∑ z, g (z-x)) = ∑ z, g z := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-x)) g
  simp only [layer,sum_add_distrib,← sum_mul,r,ha,hb,ht,one_mul,zero_mul,add_zero]
  rfl

private theorem revcorr (g h : G → ℤ) (t : G) :
    corr (back g) (back h) t = corr h g t := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.neg G) (fun z => back g z * back h (z+t))]
  rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun z => h z * g (z+t))]
  apply sum_congr rfl
  intro z _
  change g (- -z) * h (-(-z+t)) = h (z + -t) * g (z + -t + t)
  rw [neg_neg,show -(-z+t) = z + -t by abel,show z + -t + t = z by abel,mul_comm]

private theorem shift (g h : G → ℤ) (x y : G) :
    (∑ z, g (z-x) * h (z-y)) = corr g h (x-y) := by
  rw [corr,← Equiv.sum_comp (Equiv.addRight (-x)) (fun z => g z * h (z+(x-y)))]
  apply sum_congr rfl
  intro z _
  change g (z-x) * h (z-y) = g (z + -x) * h (z + -x + (x-y))
  rw [show z + -x + (x-y) = z-y by abel,sub_eq_add_neg z x]

set_option maxHeartbeats 900000 in
private theorem expand (v : Bool) (x y : G) (i j : L) :
    gram (layer v a b c) (layer v a b c) (x,i) (y,j) =
      corr a a (x-y) * gram (X v) (X v) i j +
      corr b b (x-y) * gram (Y v) (Y v) i j +
      corr (turn i c) (turn j c) (x-y) * gram (Z v) (Z v) i j +
      corr a b (x-y) * gram (X v) (Y v) i j +
      corr b a (x-y) * gram (Y v) (X v) i j +
      corr a (turn j c) (x-y) * gram (X v) (Z v) i j +
      corr (turn i c) a (x-y) * gram (Z v) (X v) i j +
      corr b (turn j c) (x-y) * gram (Y v) (Z v) i j +
      corr (turn i c) b (x-y) * gram (Z v) (Y v) i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [← shift, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp only [gram,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [layer]
  ring

theorem layer_gram (v : Bool) (ha : back a = a) (hb : back b = b)
    (x y : G) (i j : L) :
    gram (layer v a b c) (layer v a b c) (x,i) (y,j) =
      (corr a a (x-y) + corr b b (x-y) + 2 * corr c c (x-y)) * unit i j := by
  obtain ⟨hx,hy,hz,hyx,hzx,hzy,s⟩ := products v i j
  have ab : corr b a (x-y) = corr a b (x-y) := by
    simpa only [ha,hb] using (revcorr a b (x-y)).symm
  have same : corr (turn i c) (turn j c) (x-y) * (2 * unit i j) =
      corr c c (x-y) * (2 * unit i j) := by
    by_cases h : i = j
    · subst j
      unfold turn
      split
      · rfl
      · rw [revcorr]
    simp [unit,h]
  rw [expand,hx,hy,hz,hyx,hzx,hzy,ab,same]
  by_cases h : left i = left j
  · rw [(s h).1,(s h).2]
    ring
  have eq (g : G → ℤ) (hg : back g = g) :
      corr (turn i c) g (x-y) = corr g (turn j c) (x-y) := by
    rw [reverse i j c h]
    simpa only [hg] using revcorr (turn j c) g (x-y)
  rw [eq a ha,eq b hb]
  ring

end Book.Kiyasu.Ternary

namespace Book.Kiyasu.Ternary
open Finset Amicable Barrier Propus

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

structure Input (a b c d e f : G → ℤ) : Prop where
  ad : ∀ z, Separate (a z) (d z)
  be : ∀ z, Separate (b z) (e z)
  cf : ∀ z, Separate (c z) (f z)
  aeven : back a = a
  beven : back b = b
  deven : back d = d
  eeven : back e = e
  az : a 0 + d 0 = 1
  bz : b 0 - e 0 = 1
  ar : ∑ z, a z = 1
  br : ∑ z, b z = 0
  cr : ∑ z, c z = 0
  weightU : ∀ t, corr a a t + corr b b t + 2*corr c c t =
    (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2
  weightV : ∀ t, corr d d t + corr e e t + 2*corr f f t =
    (2*(Fintype.card G : ℤ)+1)*unit t 0

variable {a b c d e f : G → ℤ}

def matrix (a b c d e f : G → ℤ) : Index G → Index G → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine (layer false a b c) (layer true d e f) x y

private theorem signed (h : Input a b c d e f) :
    Signed (matrix a b c d e f) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,layer_symm (c := c) false h.aeven h.beven x.1 y.1,
        layer_symm (c := f) true h.deven h.eeven x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases layer_sep h.ad h.be h.cf x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

omit [DecidableEq G] in
private theorem top (a b c d e f : G → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix a b c d e f) (.inl i) (.inl j) = 0 := by
  have rb : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have rc : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,rb,Fintype.sum_bool,sum_add_distrib,rc,sum_const_zero,zero_add]

private theorem mixed (h : Input a b c d e f)
    (i j : L) (x : G) (r : Bool) :
    dot (matrix a b c d e f) (.inl i) (.inr ((x,j),r)) = 0 := by
  have pair (z : G) (k : L) :
      (∑ s, C i k * combine (layer false a b c) (layer true d e f) ((x,j),r) ((z,k),s)) =
        2 * (C i k * layer false a b c (x,j) (z,k)) := by
    cases r <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, layer false a b c (x,j) (z,k)) = P j k :=
    layer_rows h.ar h.br h.cr x j k
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset G))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : Input a b c d e f)
    (x y : G) (i j : L) (r s : Bool)
    (ne : ((x,i),r) ≠ ((y,j),s)) :
    dot (matrix a b c d e f) (.inr ((x,i),r)) (.inr ((y,j),s)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine (layer false a b c) (layer true d e f))
    (combine (layer false a b c) (layer true d e f)) ((x,i),r) ((y,j),s) = 0
  rw [Ctprod,combine_gram,layer_gram false h.aeven h.beven,
    layer_gram true h.deven h.eeven,h.weightU,h.weightV]
  rw [show unit (x-y) 0 = unit x y by simp [unit,sub_eq_zero]]
  by_cases e : x = y
  · subst y
    by_cases f : i = j
    · subst j
      have g : r ≠ s := fun t => ne (by rw [t])
      simp only [unit, ↓reduceIte,ite_eq_right g]
      ring
    simp [unit,f]
  simp only [unit,ite_eq_right e]
  ring

theorem hadamard (h : Input a b c d e f) :
    Hadamard (matrix a b c d e f) := by
  refine ⟨signed h,?_⟩
  rintro (i | ⟨⟨x,i⟩,r⟩) (j | ⟨⟨y,j⟩,s⟩) ne
  · exact top a b c d e f i j (fun e => ne (by rw [e]))
  · exact mixed h i j y s
  · refine Eq.trans ?_ (mixed h j i x r)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h x y i j r s (fun e => ne (by rw [e]))

theorem marked (h : Input a b c d e f) (x : Index G)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix a b c d e f x x = matrix a b c d e f x (.inl 0) * matrix a b c d e f x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,r⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa only [matrix,combine,↓reduceIte] using
      layer_diag (c := c) (f := f) h.az h.bz x i

end Book.Kiyasu.Ternary

/-!
# Consecutive books at 163 pages

Coordinates are ordered by 27i + 9j + 3k + l on C₃⁴.
The search kept each word constant on the orbits of
(i,j,k,l) ↦ (-l,i-l,j-l,k-l), a map of order five.
Each ternary word is given by its positive and negative supports.
The two autocorrelation equations are checked at every lag.
-/

namespace Book.Kiyasu.Ternary.Case163
open Amicable Propus

abbrev G := Fin 3 × Fin 3 × Fin 3 × Fin 3

private def word (p n : ℕ) (t : G) : ℤ :=
  let k := 27*t.1.val+9*t.2.1.val+3*t.2.2.1.val+t.2.2.2.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

def a := word 0x980c802836000262c0a1 0x4500510000b0d5103510
def b := word 0x59040008149007427110 0x8408d1202220d03084a0
def c := word 0x1c008804001100c2412de 0x58040a02a825100ad20
def d := word 0x100432844c1050804024e 0x22b00693084a20890800
def e := word 0x20c32a86c80720080800 0x10230045101480885024f
def f := word 0x201d14c06180900001 0x3a57220b140c224b4000

private def energy (t : G) : Prop :=
  corr a a t + corr b b t + 2*corr c c t = (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2 ∧
  corr d d t + corr e e t + 2*corr f f t = (2*(Fintype.card G : ℤ)+1)*unit t 0

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem row00 : ∀ z, energy (0,0,z) := by unfold energy; decide +kernel
private theorem row01 : ∀ z, energy (0,1,z) := by unfold energy; decide +kernel
private theorem row02 : ∀ z, energy (0,2,z) := by unfold energy; decide +kernel
private theorem row10 : ∀ z, energy (1,0,z) := by unfold energy; decide +kernel
private theorem row11 : ∀ z, energy (1,1,z) := by unfold energy; decide +kernel
private theorem row12 : ∀ z, energy (1,2,z) := by unfold energy; decide +kernel
private theorem row20 : ∀ z, energy (2,0,z) := by unfold energy; decide +kernel
private theorem row21 : ∀ z, energy (2,1,z) := by unfold energy; decide +kernel
private theorem row22 : ∀ z, energy (2,2,z) := by unfold energy; decide +kernel

private theorem energies (t : G) : energy t := by
  rcases t with ⟨x,y,z⟩
  fin_cases x <;> fin_cases y
  · exact row00 z
  · exact row01 z
  · exact row02 z
  · exact row10 z
  · exact row11 z
  · exact row12 z
  · exact row20 z
  · exact row21 z
  · exact row22 z

theorem checked : Input a b c d e f := by
  constructor
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun t => (energies t).1
  · exact fun t => (energies t).2

end Book.Kiyasu.Ternary.Case163

namespace Book.Symmetric
open Matrix Finset

variable {V : Type} [Fintype V] {H : V → V → ℤ}

theorem change_index {n : ℕ} (h : Barrier.Hadamard H) (e : Fin n ≃ V) :
    Barrier.Hadamard (fun i j => H (e i) (e j)) := by
  refine ⟨⟨fun i j => h.symm _ _,fun i j => h.sign _ _⟩,fun i j ne => ?_⟩
  exact (e.sum_comp (fun k => H (e i) k * H (e j) k)).trans
    (h.orth _ _ (e.injective.ne ne))

theorem to_matrix [DecidableEq V] (h : Barrier.Hadamard H) :
    (Matrix.of H).IsSymm ∧ (Matrix.of H).IsHadamard := by
  let A := Matrix.of H
  have s : A.IsSymm := Matrix.IsSymm.ext fun i j => h.symm j i
  have c : Aᴴ = A := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,s.apply i j]
  have prod : A * Aᴴ = (Fintype.card V : ℤ) • (1 : Matrix V V ℤ) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
    simp only [conjTranspose_apply,star_trivial,smul_eq_mul]
    by_cases e : i = j
    · subst j
      have z (k) : A i k * A i k = 1 := by
        change H i k * H i k = 1
        rcases h.sign i k with u|u <;> rw [u] <;> decide
      simp [z]
    · rw [ite_eq_right e,mul_zero]
      exact h.orth i j e
  refine ⟨s,⟨?_,prod,?_⟩⟩
  · intro i j
    rw [Unitary.mem_iff]
    rcases h.sign i j with u|u <;> norm_num [u]
  · rw [c] at prod
    change Aᴴ * A = _
    rw [c]
    exact prod

open Kiyasu.Ternary.Case163 in
def array652 := Kiyasu.Ternary.matrix a b c d e f

theorem construction652 : Barrier.Hadamard array652 :=
  Kiyasu.Ternary.hadamard Kiyasu.Ternary.Case163.checked

theorem size652 : Fintype.card (Kiyasu.Index Kiyasu.Ternary.Case163.G) = 652 := by
  simp [Kiyasu.Index,Kiyasu.L,Kiyasu.Ternary.Case163.G]

/-- A symmetric real-sign Hadamard matrix at order 4 · 163. -/
theorem order_652 :
    ∃ A : Matrix (Fin 652) (Fin 652) ℤ, A.IsSymm ∧ A.IsHadamard := by
  let e := (Fintype.equivFinOfCardEq size652).symm
  exact ⟨_,to_matrix (change_index construction652 e)⟩

end Book.Symmetric

#check Book.Symmetric.order_652
#print axioms Book.Symmetric.order_652
