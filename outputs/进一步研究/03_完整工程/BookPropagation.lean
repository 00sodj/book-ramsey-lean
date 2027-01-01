import BookRamsey
import BookAdjacent
import BookSaturation
import BookMarked
import BookOrdinary

/-! ## Marked483 -/

/-!
# A marked symmetric Hadamard matrix of order 484

The sequence group is Z/11 × Z/11. Bits are indexed by 11 x + y and
a set bit is a negative entry. The words are invariant under multiplication
by three. The proof checks all 121 lags directly.
-/

namespace Book.MarkedHadamard
namespace Case483
open Propus

abbrev G := Fin 11 × Fin 11

private def word (w : ℕ) (t : G) : ℤ :=
  if w.testBit (11*t.1.val+t.2.val) then -1 else 1

def a := word 0x17111ddc4b897111da3b4777111ddc4
def c := word 0x1407f2905902306fadd7f9a116e7800
def d := word 0x8eae223a4748eae25c4b888eae2001

private def energy (x y : Fin 11) : Prop :=
  2*corr a a (x,y) + corr c c (x,y) + corr d d (x,y) =
    if (x,y) = (0 : G) then 4*(Fintype.card G : ℤ) else 0

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem row0 : ∀ y, energy 0 y := by unfold energy; decide +kernel
private theorem row1 : ∀ y, energy 1 y := by unfold energy; decide +kernel
private theorem row2 : ∀ y, energy 2 y := by unfold energy; decide +kernel
private theorem row3 : ∀ y, energy 3 y := by unfold energy; decide +kernel
private theorem row4 : ∀ y, energy 4 y := by unfold energy; decide +kernel
private theorem row5 : ∀ y, energy 5 y := by unfold energy; decide +kernel
private theorem row6 : ∀ y, energy 6 y := by unfold energy; decide +kernel
private theorem row7 : ∀ y, energy 7 y := by unfold energy; decide +kernel
private theorem row8 : ∀ y, energy 8 y := by unfold energy; decide +kernel

private theorem row9 : ∀ y, energy 9 y := by unfold energy; decide +kernel
private theorem row10 : ∀ y, energy 10 y := by unfold energy; decide +kernel

theorem checked : FullPropus a c d := by
  constructor
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · rintro ⟨x,y⟩
    change energy x y
    fin_cases x
    · exact row0 y
    · exact row1 y
    · exact row2 y
    · exact row3 y
    · exact row4 y
    · exact row5 y
    · exact row6 y
    · exact row7 y
    · exact row8 y
    · exact row9 y
    · exact row10 y

end Case483

theorem tile_482 :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T = 482 := by
  obtain ⟨T,fT,C,hC,hc⟩ := Case483.checked.tiles
  simp only [Case483.G,Fintype.card_prod,Fintype.card_fin] at hc
  exact ⟨T,fT,C,hC,by omega⟩

end Book.MarkedHadamard

namespace Book
theorem value_481_483 : IsBookRamsey 481 483 1929 :=
  MarkedHadamard.Case483.checked.exact_value (n := 483)
    (by simp [MarkedHadamard.Case483.G]) (by decide) (by decide)
end Book

/-! ## MarkedNegative -/

/-!
# The complementary Paley family

For q congruent to three modulo eight, negating the reflected Paley
matrix gives a marked symmetric Hadamard matrix. The two exceptional
positions are the point at infinity and zero. A tile of order q−1
then follows by deleting those positions.
-/

namespace Book.MarkedHadamard
open Finset Barrier

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem not_two_zero (hq : Fintype.card F % 4 = 3) : (2 : F) ≠ 0 := by
  have hn : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    omega
  intro h
  have ne : (1 : F) = -1 :=
    eq_neg_of_add_eq_zero_left (by rw [← one_add_one_eq_two] at h; exact h)
  rw [← ne, map_one] at hn
  contradiction

private theorem reflected_char (hq : Fintype.card F % 4 = 3) (x : F) (hx : x ≠ 0) :
    reflection (some x) (some x) = quadraticChar F 2 *
      (reflection (some x) none * reflection (some x) (some 0)) := by
  have ne := not_two_zero hq
  have eq : (x = -x) ↔ x = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right ne]
  simp only [reflection, Option.map_some, Option.map_none, Design.paleyH, paley, eq, hx,
    neg_zero,sub_zero,sub_neg_eq_add,← two_mul,map_mul,one_mul,↓reduceIte]

theorem char_two_neg (hq : Fintype.card F % 8 = 3) : quadraticChar F 2 = -1 := by
  have mod4 : Fintype.card F % 4 = 3 := by omega
  rcases (quadraticChar_dichotomy (not_two_zero mod4)).symm with m | m
  · exact m
  have full : FullOrder (Fintype.card F + 1) := by
    refine ⟨Option F,inferInstance,reflection,none,some 0,Fintype.card_option,
      reflected_had mod4,by simp,?_⟩
    rintro (_ | x)
    · rfl
    by_cases hx : x = 0
    · subst x; simp [reflection,Design.paleyH,paley]
    rw [reflected_char mod4 x hx,m,one_mul]
  have small := full.four_only (by omega)
  have card : Fintype.card F = 3 := by omega
  have tri : (3 : F) = 0 := by
    have z : Fintype.card F • (1 : F) = 0 := card_nsmul_eq_zero
    rw [card] at z
    simpa using z
  have eq : (2 : F) = -1 := eq_neg_of_add_eq_zero_left (by convert tri using 1; norm_num)
  rw [eq, quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
  omega

theorem negative_reflection (hq : Fintype.card F % 4 = 3) :
    Hadamard (fun i j : Option F => -reflection i j) := by
  have h := reflected_had hq
  refine ⟨⟨fun i j => congrArg Neg.neg (h.symm i j),?_⟩,?_⟩
  · intro i j
    rcases h.sign i j with e | e <;> rw [e] <;> unfold Sign <;> decide
  · intro i j e
    simpa [dot] using h.orth i j e

theorem reflected_tile (hq : Fintype.card F % 8 = 3) :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T + 1 = Fintype.card F := by
  have mod4 : Fintype.card F % 4 = 3 := by omega
  have mark : ∀ i : Option F, i ≠ none → i ≠ some 0 →
      -reflection i i = (-reflection i none) * (-reflection i (some 0)) := by
    rintro (_ | x) e f
    · contradiction
    have ne : x ≠ 0 := fun t => f (by rw [t])
    rw [reflected_char mod4 x ne, char_two_neg hq]
    ring
  obtain ⟨T,fT,C,hC,hc⟩ := FullPropus.tile_from_positions (negative_reflection mod4)
    (a := none) (b := some 0) (by simp) rfl rfl mark
  rw [Fintype.card_option] at hc
  exact ⟨T,fT,C,hC,by omega⟩
end Field

theorem paley_tile (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 8 = 3) :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T + 1 = p^e := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  rw [← card]
  exact reflected_tile (by rw [card]; exact hq)

set_option maxRecDepth 12000 in
theorem tile_498 :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T = 498 := by
  obtain ⟨T,fT,C,hC,hc⟩ := paley_tile 499 1 (by decide) (by decide) (by decide)
  rw [pow_one] at hc
  exact ⟨T,fT,C,hC,by omega⟩

end Book.MarkedHadamard

/-! ## MarkedConference -/

/-!
# Tiles from conference graphs

An anticommuting symmetric Hadamard matrix transports a tile across
a conference graph. For the two by two input, the output is the
symmetric block matrix with blocks P+I, I−P, I−P and −P−I.
-/

namespace Book.MarkedHadamard
open Finset Barrier

section Tensor
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable {H C : I → I → ℤ} {P : V → V → ℤ}

theorem tensor_tile (h : Hadamard H) (t : Board.Tile C)
    (anti : ∀ i j, cross H C i j = 0) (hp : Conference P) :
    Board.Tile (tensor H C P) := by
  have v := tensor_valid h.toSigned ⟨t.symm,fun i j _ => t.sign i j⟩ hp
  refine ⟨⟨v.1,?_⟩,?_,?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      simpa [tensor,hp.diag] using t.sign i.1 i.1
    exact v.2 _ _ e
  · rintro ⟨i,x⟩
    rw [tensor_row H C hp, t.rows]
    simp [tensor,hp.diag]
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    rw [tensor_dot H C hp, anti,zero_mul,add_zero]
    by_cases e : i = j
    · subst j
      have n : x ≠ y := fun eq => ne (by rw [eq])
      have pos : 0 ≤ dot H i i := sum_nonneg fun _ _ => mul_self_nonneg _
      rw [hp.corr _ _ n,ite_eq_right n]
      omega
    rw [h.orth _ _ e,zero_mul,zero_add]
    split
    · exact t.bound _ _ e
    · exact le_rfl

end Tensor

private def left (i j : Bool) : ℤ := if i || j then -1 else 1
private def right (i j : Bool) : ℤ := if i && j then -1 else 1

private theorem left_hadamard : Hadamard left := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · unfold Sign; decide +kernel
  · decide +kernel

private theorem right_tile : Board.Tile right := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · decide +kernel
  · unfold Sign; decide +kernel
  · decide +kernel
  · decide +kernel

theorem conference_tile {V : Type} [Fintype V] {P : V → V → ℤ} (hp : Conference P) :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T = 2 * Fintype.card V := by
  classical
  have anti : ∀ i j, cross left right i j = 0 := by decide +kernel
  exact ⟨Bool × V,inferInstance,_,tensor_tile left_hadamard right_tile anti hp,
    by rw [Fintype.card_prod,Fintype.card_bool]⟩

theorem conference_power_tile (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T = 2 * p^e := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,fF,P,card,v⟩ := has_conference_of_prime_power p e he hq
  rw [← card]
  exact conference_tile v

theorem conference_gap (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1)
    {n : ℕ} (size : 2 * p^e + 1 = n) (hn : 3 ≤ n) (he' : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  obtain ⟨T,fT,C,hC,hc⟩ := conference_power_tile p e hp he hq
  exact exact_tile hC (by rw [hc,size]) hn he'

end Book.MarkedHadamard

namespace Book
set_option maxRecDepth 12000

theorem value_673_675 : IsBookRamsey 673 675 2697 :=
  MarkedHadamard.conference_gap (n := 675) 337 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_897_899 : IsBookRamsey 897 899 3593 :=
  MarkedHadamard.conference_gap (n := 899) 449 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem value_1153_1155 : IsBookRamsey 1153 1155 4617 :=
  MarkedHadamard.conference_gap (n := 1155) 577 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Book

/-! ## MarkedFreeSquare -/

/-!
# Marking the square of an arbitrary Hadamard order

In the symmetric square H(i,l) H(k,j), multiply the block indexed
by i,k by an arbitrary symmetric sign P(i,k). Summation over l first
still gives orthogonality. The diagonal of P is free and can be the
product of two chosen columns of H.
-/

namespace Book.MarkedHadamard
open Finset Barrier

variable {X : Type} [Fintype X] {H P : X → X → ℤ}

def freeSquare (H P : X → X → ℤ) (u v : X × X) : ℤ :=
  H u.1 v.2 * H v.1 u.2 * P u.1 v.1

private theorem sign_multiply {x y : ℤ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> unfold Sign <;> decide

theorem free_square_had (h : Design.Hadamard H) (p : Signed P) :
    Hadamard (freeSquare H P) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u v
    unfold freeSquare
    rw [p.symm u.1 v.1,mul_comm (H u.1 v.2)]
  · intro u v
    exact sign_multiply (sign_multiply (h.sign _ _) (h.sign _ _)) (p.sign _ _)
  · rintro ⟨i,j⟩ ⟨k,l⟩ ne
    have block (m : X) :
        (∑ t, freeSquare H P (i,j) (m,t) * freeSquare H P (k,l) (m,t)) =
          dot H i k * (P i m * P k m) * (H m j * H m l) := by
      unfold dot
      rw [sum_mul,sum_mul]
      apply sum_congr rfl
      intro t _
      unfold freeSquare
      ring
    unfold dot
    rw [Fintype.sum_prod_type]
    simp_rw [block]
    by_cases e : i = k
    · subst k
      have ij : j ≠ l := fun eq => ne (by rw [eq])
      have sq (m : X) : P i m * P i m = 1 := by
        rcases p.sign i m with z | z <;> rw [z] <;> decide
      simp only [sq,mul_one,← mul_sum,Design.columns h j l ij,mul_zero]
    · simp [h.ortho i k e]

theorem free_square_full (h : Design.Hadamard H) (large : 1 < Fintype.card X) :
    FullOrder (Fintype.card X ^ 2) := by
  classical
  obtain ⟨a,b,ne⟩ := Fintype.one_lt_card_iff.mp large
  let S (i k : X) := if i = k then H i a * H i b else (1 : ℤ)
  have s : Signed S := by
    constructor
    · intro i k
      by_cases e : i = k
      · rw [e]
      simp [S,e,Ne.symm e]
    · intro i k
      unfold S
      split
      · exact sign_multiply (h.sign _ _) (h.sign _ _)
      · exact Or.inr rfl
  refine ⟨X × X,inferInstance,freeSquare H S,(a,a),(a,b),?_,free_square_had h s,
    fun eq => ne (congrArg Prod.snd eq),?_⟩
  · rw [Fintype.card_prod,pow_two]
  · rintro ⟨i,j⟩
    have eq : S i i = H i a * H i b := ite_eq_left rfl
    simp only [freeSquare,eq]
    rcases h.sign i j with u | u <;> rcases h.sign a j with v | v <;>
      rcases s.sign i a with w | w <;> rw [u,v,w] <;> ring

theorem free_square_paley (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 3) : FullOrder ((p^e + 1)^2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  have eq : Fintype.card (Option (GaloisField p e)) = p^e+1 := by
    rw [Fintype.card_option,card]
  rw [← eq]
  exact free_square_full (Design.paley_hadamard (by rw [card]; exact hq)) (by rw [eq]; omega)

end Book.MarkedHadamard

/-! ## MarkedIteration -/

/-!
# Repeating the conference square

Both a skew core and a symmetric conference graph can start this
construction. The output is always symmetric and can be squared again.
Every resulting order v gives two exact book numbers.
-/

namespace Book.MarkedHadamard
open Finset SquareGraph

def ConferenceOrder (v : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (P : V → V → ℤ),
    Fintype.card V = v ∧ Conference P

namespace ConferenceOrder
section Square

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → ℤ}

private theorem product (d : Conference D) (x z : V) :
    dot D x z = (if x=z then (Fintype.card V:ℤ) else 0) - 1 := by
  by_cases e : x=z
  · subst z
    have sq (y : V) : D x y * D x y = 1 - (if x=y then 1 else 0) := by
      by_cases h : x=y
      · simp [h,d.diag]
      simpa only [ite_eq_right h,sub_zero] using Amicable.square_sign (d.valid.2 x y h)
    simp [dot,sq,sum_sub_distrib]
  · simpa [e] using d.corr _ _ e

private theorem rows (d : Conference D) (x : V × V) :
    row (mat D) x = 0 := by
  have a := d.balanced x.2
  unfold row at a
  rw [row,Fintype.sum_prod_type]
  simp only [mat,sum_add_distrib,sum_sub_distrib,← mul_sum,a,mul_zero,
    zero_add,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq,mem_univ,
    ↓reduceIte]
  rw [sum_comm]
  simp

private theorem mixed (d : Conference D) (u v : V × V) :
    (∑ w : V × V, D u.1 w.1 * D u.2 w.2 *
      ((if v.1=w.1 then 1 else 0) - (if v.2=w.2 then 1 else 0))) = 0 := by
  rw [Fintype.sum_prod_type]
  have r := d.balanced
  unfold row at r
  simp [mul_sub,sum_sub_distrib,mul_ite,← mul_sum,← sum_mul,r]

private theorem dots (d : Conference D) (u v : V × V) (h : u ≠ v) :
    dot (mat D) u v = -1 := by
  let p (i j : V × V) := D i.1 j.1 * D i.2 j.2
  let s (i j : V × V) : ℤ := (if i.1=j.1 then 1 else 0) - (if i.2=j.2 then 1 else 0)
  have split (w : V × V) : mat D u w * mat D v w =
      p u w * p v w + p u w * s v w + p v w * s u w + s u w * s v w := by
    unfold p s mat
    ring
  have pp : (∑ w, p u w * p v w) = dot D u.1 v.1 * dot D u.2 v.2 := by
    rw [dot,dot,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  have ss : (∑ w, s u w * s v w) =
      (if u.1=v.1 then (Fintype.card V:ℤ) else 0) +
      (if u.2=v.2 then (Fintype.card V:ℤ) else 0) - 2 := by
    let f (x y : V) : ℤ := if x=y then 1 else 0
    have l (g : V → ℤ) : (∑ w : V × V, g w.1) = (Fintype.card V:ℤ) * ∑ x, g x := by
      rw [Fintype.sum_prod_type,mul_sum]
      simp
    have r (g : V → ℤ) : (∑ w : V × V, g w.2) = (Fintype.card V:ℤ) * ∑ x, g x := by
      rw [Fintype.sum_prod_type]
      simp
    have lr (x y : V) : (∑ w : V × V, f x w.1*f y w.2) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,← sum_mul]
      simp [f]
    have rl (x y : V) : (∑ w : V × V, f x w.2*f y w.1) = 1 := by
      simp_rw [mul_comm (f x _)]
      exact lr y x
    have self (x y : V) : (∑ t, f x t*f y t) = f x y := by simp [f]
    change (∑ w : V × V, (f u.1 w.1-f u.2 w.2)*(f v.1 w.1-f v.2 w.2)) = _
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    rw [l (fun t => f u.1 t*f v.1 t),r (fun t => f u.2 t*f v.2 t),lr,rl,self,self]
    simp [f,mul_ite]
    ring
  have uv : (∑ w, p u w * s v w) = 0 := mixed d u v
  have vu : (∑ w, p v w * s u w) = 0 := mixed d v u
  rw [dot]
  simp only [split,sum_add_distrib,pp,ss,uv,vu,product d]
  by_cases a : u.1=v.1
  · have b : u.2 ≠ v.2 := fun e => h (Prod.ext a e)
    simp [a,b]
  simp [a]

theorem symmetric_square (d : Conference D) : Conference (mat D) := by
  refine ⟨⟨?_,?_⟩,?_,rows d,dots d⟩
  · intro x y
    rw [mat,mat,d.valid.1 x.1 y.1,d.valid.1 x.2 y.2]
    simp only [eq_comm]
  · intro x y h
    by_cases a : x.1=y.1
    · have b : x.2 ≠ y.2 := fun g => h (Prod.ext a g)
      simp [Sign,mat,a,b,d.diag]
    by_cases b : x.2=y.2
    · simp [Sign,mat,a,b,d.diag]
    simpa [mat,a,b] using Amicable.prod_sign (d.valid.2 _ _ a) (d.valid.2 _ _ b)
  · intro x
    simp [mat,d.diag]

end Square

variable {v s : ℕ}

theorem square (h : ConferenceOrder v) : ConferenceOrder (v^2) := by
  classical
  obtain ⟨V,fV,D,card,hD⟩ := h
  exact ⟨V × V,inferInstance,mat D,by rw [Fintype.card_prod,card,pow_two],
    symmetric_square hD⟩

theorem iterate (h : ConferenceOrder v) (k : ℕ) :
    ConferenceOrder (v^(2^k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul]
    exact ih.square

theorem from_skew (a : Amicable.Available (s+1)) : ConferenceOrder (s*s) := by
  classical
  obtain ⟨I,iI,H,S,c,h⟩ := a
  have d : BipSkew.Conference S := ⟨h.diag,h.sign,h.skew,h.orth⟩
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  refine ⟨BipSkew.Rest b × BipSkew.Rest b, inferInstance, _, ?_,
    SquareGraph.checked (BipSkew.core b d)⟩
  rw [Fintype.card_prod,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ,c,Nat.add_sub_cancel]

theorem simultaneous (h : ConferenceOrder v) {n : ℕ} (size : v + 1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) ∧
      IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  obtain ⟨V,fV,D,card,hD⟩ := h
  obtain ⟨T,fT,C,hC,hc⟩ := conference_tile hD
  refine ⟨Saturation.of_tile hC (by omega),?_⟩
  have q := exact_tile hC (n := 4*n-1) (by omega) (by omega) (by omega)
  rw [show 4*n-1-2 = 4*n-3 by omega,show 4*(4*n-1)-3 = 16*n-7 by omega] at q
  exact q

end ConferenceOrder

/-- The odd number 2^m−1 is the order of the skew core. -/
theorem dyadic_odd_square (m : ℕ) {n : ℕ}
    (size : (2^m-1)^2 + 1 = 2*n) :
    IsBookRamsey (n-1) n (4*n-1) ∧
      IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  have pos : 0 < 2^m := by positivity
  have a : Amicable.Available (2^m-1+1) := by
    rw [Nat.sub_add_cancel pos]
    exact Amicable.available_dyadic m
  apply (ConferenceOrder.from_skew a).simultaneous
  rwa [pow_two] at size

end Book.MarkedHadamard

namespace Book

theorem simultaneous_113_451 :
    IsBookRamsey 112 113 451 ∧ IsBookRamsey 449 451 1801 :=
  MarkedHadamard.dyadic_odd_square (n := 113) 4 (by decide)

end Book

/-! ## MarkedNonpower -/

/-!
# Consecutive books with both auxiliary orders outside prime powers

For s = 2^(18k+9)−1 the two auxiliary orders s² and 2s²+1
are never prime powers. A dyadic skew core of order s gives the
exact consecutive value and a simultaneous value at gap two.
-/

namespace Book.MarkedHadamard
set_option maxHeartbeats 1500000

private theorem three_cycle (e : ℕ) : 3^e % 56 = 1 ∨ 3^e % 56 = 3 ∨
    3^e % 56 = 9 ∨ 3^e % 56 = 27 ∨ 3^e % 56 = 25 ∨ 3^e % 56 = 19 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod]
    omega

private theorem odd_square {s : ℕ} (h : s % 2 = 1) : s^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  rcases (show s%4=1 ∨ s%4=3 by omega) with e | e <;> rw [e]

private theorem exclude_three {s e : ℕ} (m : s % 7 = 0) (r : s % 4 = 1) :
    2*s+1 ≠ 3^e := by
  have t := three_cycle e
  omega

private theorem two_exclusions {s : ℕ} (hs : s % 1533 = 511)
    (odd : s % 2 = 1) (p e : ℕ) (hp : p.Prime) :
    s^2 ≠ p^e ∧ 2*s^2+1 ≠ p^e := by
  have sq : s^2 % 1533 = 511 := by rw [Nat.pow_mod,hs]
  have d7 : s^2 % 7 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (show 7 ∣ 1533 by decide),sq]
  constructor
  · intro eq
    have d73 : s^2 % 73 = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (show 73 ∣ 1533 by decide),sq]
    rw [eq] at d7 d73
    have a := (Nat.dvd_prime hp).mp ((show Nat.Prime 7 by decide).dvd_of_dvd_pow
      (Nat.dvd_iff_mod_eq_zero.mpr d7))
    have b := (Nat.dvd_prime hp).mp ((show Nat.Prime 73 by decide).dvd_of_dvd_pow
      (Nat.dvd_iff_mod_eq_zero.mpr d73))
    exact absurd ((a.resolve_left (by decide)).trans (b.resolve_left (by decide)).symm) (by decide)
  · intro eq
    have d3 : (2*s^2+1) % 3 = 0 := by
      rw [Nat.add_mod,Nat.mul_mod,← Nat.mod_mod_of_dvd (s^2) (show 3 ∣ 1533 by decide),sq]
    rw [eq] at d3
    have a := (Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow
      (Nat.dvd_iff_mod_eq_zero.mpr d3))
    have pp : 3 = p := a.resolve_left (by decide)
    rw [← pp] at eq
    exact exclude_three d7 (odd_square odd) eq

private theorem past (s k : ℕ) (large : 18*k+9 < s)
    (even : s % 2 = 0) (m : s % 1533 = 512) :
    k < ((s-1)^2+1)/2 ∧ (s-1)^2+1=2*(((s-1)^2+1)/2) ∧
      (s-1)%2=1 ∧ (s-1)%1533=511 := by
  have b : s-1 ≤ (s-1)^2 := by nlinarith
  have odd : (s-1)%2=1 := by clear m; omega
  have t : (s-1)^2 % 2 = 1 := by rw [Nat.pow_mod,odd]
  refine ⟨?_,?_,odd,?_⟩
  · clear m; omega
  · clear m; omega
  · clear b odd t even
    rw [show s = s-1+1 by omega,Nat.add_mod] at m
    have h := Nat.mod_lt (s-1) (by decide : 0 < 1533)
    omega

theorem nonpower_family (k : ℕ) :
    let s := 2^(18*k+9)-1
    let n := (s^2+1)/2
    k < n ∧
    (∀ p e : ℕ, p.Prime → 2*n-1 ≠ p^e ∧ 4*n-1 ≠ p^e) ∧
    IsBookRamsey (n-1) n (4*n-1) ∧
    IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  let s := 2^(18*k+9)-1
  let n := (s^2+1)/2
  have growth : 18*k+9 < 2^(18*k+9) := Nat.lt_pow_self (by decide : 1 < 2)
  have res : 2^(18*k+9) % 1533 = 512 := by
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^18),
      show (2:ℕ)^18 % 1533 = 1 by decide,one_pow]
    decide
  have even : 2^(18*k+9)%2=0 := by
    rw [pow_succ,Nat.mul_mod]
    simp
  obtain ⟨large,size,odd,hs⟩ := past _ _ growth even res
  refine ⟨large,?_,dyadic_odd_square (18*k+9) size⟩
  intro p e hp
  change 2*n-1 ≠ p^e ∧ 4*n-1 ≠ p^e
  change s^2+1 = 2*n at size
  clear growth even res large
  have desc (x y : ℕ) (h : x+1=2*y) :
      2*y-1 = x ∧ 4*y-1=2*x+1 := by omega
  rw [(desc _ _ size).1,(desc _ _ size).2]
  exact two_exclusions hs odd p e hp

end Book.MarkedHadamard
