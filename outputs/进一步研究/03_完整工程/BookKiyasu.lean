import BookRamsey
import BookSaturation
import BookAdjacent

/-! ## KiyasuFrame -/

/-!
# A four-coordinate frame for the Yamada–Kiyasu construction

The frame below writes the real form of Kumar's construction in two
orthogonal components on each pair of coordinates. The first component
uses a skew core. The second uses two symmetric blocks of a conference
matrix. Only the diagonal of the second block needs a normalisation.

Reference: K. Kumar, theorem B,
https://github.com/vatskishan03/Hadamard/blob/main/symmetric/YAMADA_KIYASU.md
-/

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

private theorem Psym : ∀ i j, P i j = P j i := by decide +kernel
private theorem Qskew : ∀ i j, Q i j = -Q j i := by decide +kernel
private theorem Rsym : ∀ i j, R i j = R j i := by decide +kernel
private theorem Dsym : ∀ i j, D i j = D j i := by decide +kernel
private theorem Esym : ∀ i j, E i j = E j i := by decide +kernel
private theorem Pprod : ∀ i j, gram P P i j = unit i j := by decide +kernel
private theorem Qprod : ∀ i j, gram Q Q i j = 2 * unit i j := by decide +kernel
private theorem Rprod : ∀ i j, gram R R i j = 2 * unit i j := by decide +kernel
private theorem Dprod : ∀ i j, gram D D i j = unit i j := by decide +kernel
private theorem Eprod : ∀ i j, gram E E i j = unit i j := by decide +kernel
private theorem PQ : ∀ i j, gram P Q i j = gram Q P i j := by decide +kernel
private theorem RD : ∀ i j, gram R D i j = -gram D R i j := by decide +kernel
private theorem RE : ∀ i j, gram R E i j = -gram E R i j := by decide +kernel
private theorem DE : ∀ i j, gram D E i j = -gram E D i j := by decide +kernel

/-- A symmetric conference matrix with blocks (M,N) and (N,−M),
where the off-diagonal block has been oriented to have diagonal −1. -/
structure Split {T : Type} [Fintype T] [DecidableEq T] (M N : T → T → ℤ) : Prop where
  ms : ∀ x y, M x y = M y x
  ns : ∀ x y, N x y = N y x
  md : ∀ x, M x x = 0
  nd : ∀ x, N x x = -1
  mo : ∀ x y, x ≠ y → Sign (M x y)
  no : ∀ x y, Sign (N x y)
  energy : ∀ x y, dot M x y + dot N x y = (2*(Fintype.card T : ℤ)-1) * unit x y
  commute : ∀ x y, gram M N x y = gram N M x y

variable {T : Type} [Fintype T] [DecidableEq T]
    {S M N : T → T → ℤ}

def partU (S : T → T → ℤ) (x y : T × L) : ℤ :=
  unit x.1 y.1 * P x.2 y.2 + S x.1 y.1 * Q x.2 y.2

def partV (M N : T → T → ℤ) (x y : T × L) : ℤ :=
  unit x.1 y.1 * R x.2 y.2 + M x.1 y.1 * D x.2 y.2 + N x.1 y.1 * E x.2 y.2

theorem Usym (h : BipSkew.Core S) (x y : T × L) :
    partU S x y = partU S y x := by
  unfold partU
  rw [h.skew x.1 y.1,Qskew x.2 y.2,Psym x.2 y.2,neg_mul_neg]
  simp [unit,eq_comm]

theorem Vsym (a : Split M N) (x y : T × L) :
    partV M N x y = partV M N y x := by
  unfold partV
  rw [a.ms x.1 y.1,a.ns x.1 y.1,Rsym x.2 y.2,Dsym x.2 y.2,Esym x.2 y.2]
  simp [unit,eq_comm]

theorem separate (h : BipSkew.Core S) (a : Split M N) (x y : T × L) :
    Separate (partU S x y) (partV M N x y) := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  by_cases e : x = y
  · subst y
    simp only [partU, partV, unit, ↓reduceIte, h.diag, a.md, a.nd]
    revert i j
    unfold Separate Sign
    decide +kernel
  rcases h.sign x y e with hs | hs <;>
    rcases a.mo x y e with hm | hm <;> rcases a.no x y with hn | hn <;>
    simp only [partU,partV,unit,ite_eq_right e,hs,hm,hn] <;>
    revert i j <;> unfold Separate Sign <;> decide +kernel

private theorem gram2 (u v w z : ℤ) (i j : L) :
    (∑ k, (u * P i k + v * Q i k) * (w * P j k + z * Q j k)) =
      (u*w + 2*(v*z)) * unit i j + (u*z+v*w) * gram Q P i j := by
  have basic :
      (∑ k, (u * P i k + v * Q i k) * (w * P j k + z * Q j k)) =
        u*w * gram P P i j + v*z * gram Q Q i j +
          u*z * gram P Q i j + v*w * gram Q P i j := by
    simp only [gram,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [basic,Pprod,Qprod,PQ]
  ring

private theorem gram3 (a b c u v w : ℤ) (i j : L) :
    (∑ k, (a * R i k + b * D i k + c * E i k) * (u * R j k + v * D j k + w * E j k)) =
      (2*(a*u)+b*v+c*w) * unit i j + (b*u-a*v) * gram D R i j +
        (c*u-a*w) * gram E R i j + (c*v-b*w) * gram E D i j := by
  have basic :
      (∑ k, (a * R i k + b * D i k + c * E i k) * (u * R j k + v * D j k + w * E j k)) =
        a*u * gram R R i j + b*v * gram D D i j + c*w * gram E E i j +
        b*u * gram D R i j + a*v * gram R D i j +
        c*u * gram E R i j + a*w * gram R E i j +
        c*v * gram E D i j + b*w * gram D E i j := by
    simp only [gram,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [basic,Rprod,Dprod,Eprod,RD,RE,DE]
  ring

private theorem skew_dot (h : BipSkew.Core S) (x y : T) :
    dot S x y = (Fintype.card T : ℤ)*unit x y - 1 := by
  by_cases e : x = y
  · subst y
    have sq (z : T) : S x z * S x z = 1 - unit x z := by
      by_cases ex : x = z
      · subst z; simp [h.diag,unit]
      simpa [unit,ex] using square_sign (h.sign x z ex)
    simp [dot,sq,unit,sum_sub_distrib]
  simp [h.corr x y e,unit,e]

private theorem left (f : T → T → ℤ) (x y : T) :
    (∑ z, unit x z * f y z) = f y x := by simp [unit,ite_mul]

private theorem right (f : T → T → ℤ) (x y : T) :
    (∑ z, f x z * unit y z) = f x y := by simp [unit,mul_ite]

theorem Uprod (h : BipSkew.Core S) (x y : T) (i j : L) :
    gram (partU S) (partU S) (x,i) (y,j) =
      ((2*(Fintype.card T : ℤ)+1)*unit x y - 2) * unit i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [partU,gram2,sum_add_distrib,← sum_mul,← mul_sum,left,right]
  have e := skew_dot h x y
  unfold dot at e
  rw [e,h.skew y x,neg_add_cancel,zero_mul,add_zero]
  simp only [unit, eq_comm (a := y) (b := x)]
  ring

theorem Vprod (a : Split M N) (x y : T) (i j : L) :
    gram (partV M N) (partV M N) (x,i) (y,j) =
      (2*(Fintype.card T : ℤ)+1) * unit x y * unit i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [partV,gram3,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,left,right]
  have c := a.commute x y
  have e := a.energy x y
  unfold gram at c
  unfold dot at e
  rw [c,sub_self,a.ms y x,a.ns y x,sub_self,sub_self]
  rw [add_assoc (2 * _),e]
  simp only [unit,eq_comm (a := y) (b := x)]
  ring

end Book.Kiyasu

/-! ## KiyasuSplit -/

/-!
# Orienting the pairs of a symmetric conference matrix

Given a signed colour-reversing involution, each two-cycle has exactly
one orientation making the off-diagonal block have diagonal −1. Cutting
the matrix in these coordinates supplies the input for the marked frame.
-/

namespace Book.Kiyasu
open Finset Amicable

structure Swap {X : Type} [Fintype X] (W : X → X → ℤ) (t : X → X) (s : X → ℤ) : Prop where
  symm : ∀ x y, W x y = W y x
  diag : ∀ x, W x x = 0
  full : ∀ x y, x ≠ y → Sign (W x y)
  orth : ∀ x y, x ≠ y → dot W x y = 0
  inv : Function.Involutive t
  sign : ∀ x, Sign (s x)
  neg : ∀ x, s (t x) = -s x
  flip : ∀ x y, W (t x) (t y) = -(s x * s y * W x y)

namespace Swap
variable {X : Type} [Fintype X] {W : X → X → ℤ} {t : X → X} {s : X → ℤ}
    (h : Swap W t s)

def Orient (W : X → X → ℤ) (t : X → X) (s : X → ℤ) := { x : X // s x * W x (t x) = -1 }

def entry (b : Orient W t s × Bool) : X := if b.2 then t b.1.val else b.1.val

def left (x y : Orient W t s) : ℤ := W x.val y.val
def right (x y : Orient W t s) : ℤ := s y.val * W x.val (t y.val)

include h

private theorem ne (x : X) : x ≠ t x := by
  intro e
  have a := h.neg x
  rw [← e] at a
  rcases h.sign x with c|c <;> omega

private theorem rev (x : X) : s (t x) * W (t x) (t (t x)) = -(s x * W x (t x)) := by
  rw [h.inv,h.neg,h.symm (t x) x,neg_mul]

theorem distinct (x y : Orient W t s) : x.val ≠ t y.val := by
  intro e
  have a := x.property
  rw [e,h.rev,y.property] at a
  contradiction

theorem bijective : Function.Bijective (entry (W := W) (t := t) (s := s)) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ e
    cases b <;> cases c <;> simp only [entry, Bool.false_eq_true,↓reduceIte] at e
    · rw [Subtype.ext e]
    · exact (h.distinct x y e).elim
    · exact (h.distinct y x e.symm).elim
    · rw [Subtype.ext (h.inv.injective e)]
  · intro x
    rcases prod_sign (h.sign x) (h.full x _ (h.ne x)) with e | e
    · exact ⟨(⟨x,e⟩,false),rfl⟩
    · exact ⟨(⟨t x, by rw [h.rev,e]⟩,true),h.inv x⟩

variable [Fintype (Orient W t s)]

theorem card : 2 * Fintype.card (Orient W t s) = Fintype.card X := by
  have a := Fintype.card_congr (Equiv.ofBijective _ h.bijective)
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm] at a
  exact a

private theorem total (f : X → ℤ) :
    (∑ z, f z) = ∑ z : Orient W t s, (f z.val + f (t z.val)) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h.bijective) f,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_bool,add_comm]
  rfl

omit [Fintype (Orient W t s)] in
private theorem reflected (x y : X) : s x * W (t x) y = s y * W x (t y) := by
  have a := h.flip x (t y)
  rw [h.inv,h.neg] at a
  rw [a]
  rcases h.sign x with c|c <;> rw [c] <;> ring

omit [Fintype (Orient W t s)] in
private theorem right_symm (x y : Orient W t s) : right x y = right y x := by
  rw [right,right,h.symm x.val (t y.val)]
  exact h.reflected _ _

private theorem mixed (x y : Orient W t s) :
    gram left right x y = gram right left x y := by
  have a := h.orth x.val (t y.val) (h.distinct x y)
  rw [dot,h.total] at a
  have e (z : Orient W t s) :
      left x z * right y z - right x z * left y z =
        s y.val * (W x.val z.val * W (t y.val) z.val +
          W x.val (t z.val) * W (t y.val) (t z.val)) := by
    unfold left right
    rw [← h.reflected y.val z.val,h.flip y.val z.val]
    rcases h.sign y.val with c|c <;> rw [c] <;> ring
  rw [gram,gram,← sub_eq_zero,← sum_sub_distrib]
  simp only [e,← mul_sum,a,mul_zero]

variable [DecidableEq (Orient W t s)]

private theorem energy (x y : Orient W t s) :
    dot left x y + dot right x y = (2*(Fintype.card (Orient W t s) : ℤ)-1) * unit x y := by
  have e (z : Orient W t s) :
      left x z * left y z + right x z * right y z =
        W x.val z.val * W y.val z.val + W x.val (t z.val) * W y.val (t z.val) := by
    unfold left right
    rcases h.sign z.val with c|c <;> rw [c] <;> ring
  have both : dot left x y + dot right x y = dot W x.val y.val := by
    rw [dot,dot,dot,h.total,← sum_add_distrib]
    exact sum_congr rfl fun z _ => e z
  rw [both]
  by_cases b : x = y
  · subst y
    classical
    have sq (z : X) : W x.val z * W x.val z = 1 - if x.val = z then 1 else 0 := by
      by_cases c : x.val = z
      · subst z; simp [h.diag]
      simpa [c] using square_sign (h.full _ _ c)
    simp [dot,sq,sum_sub_distrib,unit,← h.card]
  rw [h.orth _ _ (fun c => b (Subtype.ext c))]
  simp [unit,b]

theorem split : Split (left (W := W) (t := t) (s := s)) right := by
  refine ⟨fun _ _ => h.symm _ _, h.right_symm, fun _ => h.diag _, fun x => x.property,
    fun x y ne => h.full _ _ (fun c => ne (Subtype.ext c)), ?_, h.energy, h.mixed⟩
  exact fun x y => prod_sign (h.sign y.val) (h.full _ _ (h.distinct x y))

end Swap
end Book.Kiyasu

/-! ## KiyasuMarked -/

/-!
# Two distinguished positions in the Yamada–Kiyasu frame

The two columns indexed by 0 and 2 multiply pointwise to the diagonal
away from those positions. The resulting tile gives both a consecutive
and a two-page-gap Ramsey number.
-/

namespace Book.Kiyasu
open Finset Amicable Barrier MarkedHadamard

abbrev Index (T : Type) := L ⊕ ((T × L) × Bool)

variable {T : Type} [Fintype T] [DecidableEq T]
    {S M N : T → T → ℤ}

def matrix (S M N : T → T → ℤ) : Index T → Index T → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine (partU S) (partV M N) x y

private theorem signed (h : BipSkew.Core S) (a : Split M N) :
    Signed (matrix S M N) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,Usym h x.1 y.1,Vsym a x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases separate h a x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

private theorem top (S M N : T → T → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix S M N) (.inl i) (.inl j) = 0 := by
  have b : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have c : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,b,Fintype.sum_bool,sum_add_distrib,c,sum_const_zero,zero_add]

private theorem mixed (h : BipSkew.Core S) (M N : T → T → ℤ)
    (i j : L) (x : T) (b : Bool) :
    dot (matrix S M N) (.inl i) (.inr ((x,j),b)) = 0 := by
  have pair (z : T) (k : L) :
      (∑ c, C i k * combine (partU S) (partV M N) ((x,j),b) ((z,k),c)) =
        2 * (C i k * partU S (x,j) (z,k)) := by
    cases b <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, partU S (x,j) (z,k)) = P j k := by
    have r : ∑ z, S x z = 0 := h.rows x
    simp [partU,unit,sum_add_distrib,← sum_mul,r]
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset T))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : BipSkew.Core S) (a : Split M N)
    (x y : T) (i j : L) (b c : Bool)
    (ne : ((x,i),b) ≠ ((y,j),c)) :
    dot (matrix S M N) (.inr ((x,i),b)) (.inr ((y,j),c)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine (partU S) (partV M N))
    (combine (partU S) (partV M N)) ((x,i),b) ((y,j),c) = 0
  rw [Ctprod,combine_gram,Uprod h,Vprod a]
  by_cases e : x = y
  · subst y
    by_cases f : i = j
    · subst j
      have g : b ≠ c := fun t => ne (by rw [t])
      simp only [unit, ↓reduceIte,ite_eq_right g]
      ring
    simp [unit,f]
  simp only [unit,ite_eq_right e]
  ring

theorem hadamard (h : BipSkew.Core S) (a : Split M N) :
    Hadamard (matrix S M N) := by
  refine ⟨signed h a,?_⟩
  rintro (i | ⟨⟨x,i⟩,b⟩) (j | ⟨⟨y,j⟩,c⟩) ne
  · exact top S M N i j (fun e => ne (by rw [e]))
  · exact mixed h M N i j y c
  · refine Eq.trans ?_ (mixed h M N j i x b)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h a x y i j b c (fun e => ne (by rw [e]))

theorem marked (h : BipSkew.Core S) (a : Split M N) (x : Index T)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix S M N x x = matrix S M N x (.inl 0) * matrix S M N x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,b⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa [matrix,combine,partU,partV,unit,h.diag,a.md,a.nd,sub_eq_add_neg] using marks i

theorem tiles (h : BipSkew.Core S) (a : Split M N) :
    ∃ (V : Type) (_ : Fintype V) (K : V → V → ℤ),
      Board.Tile K ∧ Fintype.card V + 2 = 4*(2*Fintype.card T+1) := by
  obtain ⟨V,fV,K,hK,hc⟩ := FullPropus.tile_from_positions (hadamard h a)
    (a := .inl 0) (b := .inl 2) (by simp) rfl rfl (marked h a)
  refine ⟨V,fV,K,hK,?_⟩
  simp only [hc,Index,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem simultaneous (h : BipSkew.Core S) (a : Split M N)
    {n : ℕ} (size : 2*Fintype.card T+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) ∧ IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  obtain ⟨V,fV,K,hK,hc⟩ := tiles h a
  refine ⟨Saturation.of_tile hK (by omega),?_⟩
  have e := exact_tile hK (n := 4*n-1) (by omega) (by omega) (by omega)
  rw [show 4*n-1-2 = 4*n-3 by omega,show 4*(4*n-1)-3 = 16*n-7 by omega] at e
  exact e

end Book.Kiyasu

/-! ## KiyasuField -/

/-!
# Constructing both symmetric blocks over the base field

On the projective line the map x ↦ ν/x, with ν a nonsquare, reverses
Paley signs up to switching. It exchanges zero and infinity. Orienting
the two-cycles by their signs gives a pair of symmetric matrices which
can be combined with *any* skew conference matrix of order (q+3)/2.
-/

namespace Book.Kiyasu
open Finset Amicable

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def projective : Option F → Option F → ℤ
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some x, some y => paley x y

def reverse (c : F) : Option F → Option F
  | none => some 0
  | some x => if x = 0 then none else some (c / x)

noncomputable def scale : Option F → ℤ
  | none => 1
  | some x => if x = 0 then -1 else quadraticChar F x

private theorem symm (hq : Fintype.card F % 4 = 1) (x y : Option F) :
    projective x y = projective y x := by
  cases x <;> cases y <;> try rfl
  exact (paley_conference hq).valid.1 _ _

private theorem orth (hq : Fintype.card F % 4 = 1) (x y : Option F) (ne : x ≠ y) :
    dot projective x y = 0 := by
  have h := paley_conference hq
  have r (z : F) : ∑ t, paley z t = 0 := h.balanced z
  rw [dot,Fintype.sum_option]
  rcases x with _ | x <;> rcases y with _ | y
  · exact (ne rfl).elim
  · simp [projective,r]
  · simp [projective,r]
  · have e : ∑ t, paley x t * paley y t = -1 := h.corr x y (fun t => ne (by rw [t]))
    simp [projective,e]

private theorem mult {a b c : ℤ} (s : Sign a) (e : a*b = c) : b = a*c := by
  rw [← e,← mul_assoc,square_sign s,one_mul]

private theorem flip_nonzero {c x y : F} (hq : Fintype.card F % 4 = 1)
    (hc : quadraticChar F c = -1) (hx : x ≠ 0) (hy : y ≠ 0) :
    paley (c/x) (c/y) = -(quadraticChar F x * quadraticChar F y * paley x y) := by
  have a : Sign (quadraticChar F x * quadraticChar F y) :=
    prod_sign (quadraticChar_dichotomy hx).symm (quadraticChar_dichotomy hy).symm
  have e : quadraticChar F x * quadraticChar F y * paley (c/x) (c/y) = -paley x y := by
    rw [(paley_conference hq).valid.1 x y]
    unfold paley
    rw [← map_mul,← map_mul,show x*y*(c/x-c/y) = c*(y-x) by field_simp,map_mul,hc]
    ring
  simpa only [mul_neg] using mult a e

private theorem nonzero {c x : F} (hc : quadraticChar F c = -1) (hx : x ≠ 0) :
    quadraticChar F (c/x) = -quadraticChar F x := by
  have a : Sign (quadraticChar F x) := (quadraticChar_dichotomy hx).symm
  have b : quadraticChar F x * quadraticChar F (c/x) = -1 := by
    rw [← map_mul,mul_div_cancel₀ _ hx,hc]
  simpa using mult a b

theorem projective_swap {c : F} (hq : Fintype.card F % 4 = 1)
    (hc : quadraticChar F c = -1) : Swap projective (reverse c) scale := by
  have hn : c ≠ 0 := by
    intro e
    simp [e] at hc
  have r (x : F) : paley 0 x = quadraticChar F x := by
    rw [(paley_conference hq).valid.1]
    simp [paley]
  refine ⟨symm hq,?_,?_,orth hq,?_,?_,?_,?_⟩
  · rintro (_ | x)
    · rfl
    · exact (paley_conference hq).diag _
  · rintro (_ | x) (_ | y) ne
    · exact (ne rfl).elim
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact (paley_conference hq).valid.2 x y (fun e => ne (by rw [e]))
  · rintro (_ | x)
    · simp [reverse]
    by_cases hx : x = 0
    · simp [hx,reverse]
    simp only [reverse,hx,div_ne_zero hn hx,↓reduceIte,Option.some.injEq]
    field_simp
  · rintro (_ | x)
    · exact Or.inr rfl
    by_cases hx : x = 0
    · simp [hx,scale,Sign]
    simpa [scale,hx,Sign] using (quadraticChar_dichotomy hx).symm
  · rintro (_ | x)
    · simp [reverse,scale]
    by_cases hx : x = 0
    · simp [hx,reverse,scale]
    simp [reverse,scale,hx,div_ne_zero hn hx,nonzero hc hx]
  · rintro (_ | x) (_ | y)
    · simp [reverse,projective,scale,paley]
    · by_cases hy : y = 0
      · simp [hy,reverse,projective,scale]
      simp [reverse,projective,scale,hy,r,nonzero hc hy]
    · by_cases hx : x = 0
      · simp [hx,reverse,projective,scale]
      simp [reverse,projective,scale,hx,paley,nonzero hc hx]
    · by_cases hx : x = 0
      · subst x
        by_cases hy : y = 0
        · simp [hy,reverse,projective,scale,paley]
        simp [reverse,projective,scale,hy,r]
        exact (square_sign (show Sign (quadraticChar F y) from (quadraticChar_dichotomy hy).symm)).symm
      by_cases hy : y = 0
      · subst y
        simp [reverse,projective,scale,hx,paley]
        exact (square_sign (show Sign (quadraticChar F x) from (quadraticChar_dichotomy hx).symm)).symm
      simp only [reverse,projective,scale,hx,hy,↓reduceIte]
      exact flip_nonzero hq hc hx hy

theorem field_split (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (M N : T → T → ℤ),
      Split M N ∧ 2 * Fintype.card T = Fintype.card F + 1 := by
  classical
  have hF : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  obtain ⟨c,hc⟩ := quadraticChar_exists_neg_one hF
  have a := projective_swap hq hc
  let T := Swap.Orient projective (reverse c) scale
  let _ : Fintype T := by unfold T Swap.Orient; infer_instance
  refine ⟨T,inferInstance,inferInstance,Swap.left,Swap.right,a.split,?_⟩
  exact a.card.trans Fintype.card_option
end Field

private theorem reindex {X T : Type} [Fintype X] [Fintype T]
    {S : X → X → ℤ} (h : BipSkew.Core S) (e : T ≃ X) :
    BipSkew.Core (fun i j => S (e i) (e j)) := by
  refine ⟨fun _ => h.diag _,fun _ _ ne => h.sign _ _ (e.injective.ne ne),
    fun _ _ => h.skew _ _,?_,?_⟩
  · intro i
    exact (e.sum_comp (S (e i))).trans (h.rows _)
  · intro i j ne
    exact (e.sum_comp (fun k => S (e i) k * S (e j) k)).trans (h.corr _ _ (e.injective.ne ne))

/-- Field order q and a skew conference matrix of order (q+3)/2
give the consecutive page number q+2 and the gap-two number 4q+7. -/
theorem prime_power {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : BipSkew.Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*Fintype.card X = p^e + 3) :
    IsBookRamsey (p^e + 1) (p^e + 2) (4*p^e + 7) ∧
    IsBookRamsey (4*p^e + 5) (4*p^e + 7) (16*p^e + 25) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨T,iT,dT,M,N,a,r⟩ := field_split (GaloisField p e) (by rw [card]; exact hq)
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have u : Fintype.card (BipSkew.Rest z) = Fintype.card X - 1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ z),card_univ]
  let i : T ≃ BipSkew.Rest z := Fintype.equivOfCardEq (by omega)
  have result := simultaneous (n := p^e+2) (reindex (BipSkew.core z h) i) a (by omega)
  rw [show p^e+2-1 = p^e+1 by omega,show 4*(p^e+2)-1 = 4*p^e+7 by omega,
    show 4*(p^e+2)-3 = 4*p^e+5 by omega,show 16*(p^e+2)-7 = 16*p^e+25 by omega] at result
  exact result

end Book.Kiyasu

/-! ## Kiyasu151 -/

/-!
# Consecutive books at 151 pages

The field has 149 elements. The skew conference matrix of order 76 is
the checked good-matrix certificate from Book.GoodBlocks. The marked
array has order 604, giving a tile on 602 points.
-/

namespace Book

theorem simultaneous_151_603 :
    IsBookRamsey 150 151 603 ∧ IsBookRamsey 601 603 2409 :=
  Kiyasu.prime_power GoodBlocks.checked76 149 1 (by decide) (by decide)
    (by decide) (by decide)

theorem value_150_151 : IsBookRamsey 150 151 603 := simultaneous_151_603.1

theorem value_601_603 : IsBookRamsey 601 603 2409 := simultaneous_151_603.2

end Book
