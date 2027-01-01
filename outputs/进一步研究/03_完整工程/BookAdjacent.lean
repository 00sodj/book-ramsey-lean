import BookRamsey
import BookMarked
import BookSaturation

/-! ## MarkedPropus -/

/-!
# Marked symmetric Hadamard matrices from three full sequences

For a finite additive abelian group G, use a repeated full sequence
in the propus array of Book.PropusFrame. A relation between the two
other sequences gives a pair of marked columns and hence a tile of
order 4 |G| - 2.
-/

namespace Book.MarkedHadamard
open Finset Barrier Propus

namespace FullPropus

section Positions
variable {X : Type} [Fintype X] {H : X → X → ℤ}

private abbrev Rest (a b : X) := {x : X // x ≠ a ∧ x ≠ b}

private def put (a b : X) : Index (Rest a b) → X
  | none => a
  | some none => b
  | some (some i) => i.val

omit [Fintype X] in
private theorem bijective {a b : X} (h : a ≠ b) : Function.Bijective (put a b) := by
  constructor
  · rintro (_ | (_ | i)) (_ | (_ | j)) eq <;> simp only [put] at eq
    · rfl
    · exact (h eq).elim
    · exact (j.property.1 eq.symm).elim
    · exact (h eq.symm).elim
    · rfl
    · exact (j.property.2 eq.symm).elim
    · exact (i.property.1 eq).elim
    · exact (i.property.2 eq).elim
    · rw [Subtype.ext eq]
  · intro x
    by_cases e : x = a
    · exact ⟨none,e.symm⟩
    by_cases f : x = b
    · exact ⟨some none,f.symm⟩
    exact ⟨some (some ⟨x,e,f⟩),rfl⟩

theorem tile_from_positions (h : Hadamard H) {a b : X} (ne : a ≠ b)
    (aa : H a a = -1) (ab : H a b = -1)
    (mark : ∀ x, x ≠ a → x ≠ b → H x x = H x a * H x b) :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T + 2 = Fintype.card X := by
  classical
  let e := Equiv.ofBijective _ (bijective ne)
  have hh : Marked (fun i j => H (e i) (e j)) := by
    refine ⟨⟨⟨fun _ _ => h.symm _ _,fun _ _ => h.sign _ _⟩,?_⟩,aa,ab,?_⟩
    · intro i j ij
      exact (e.sum_comp (fun k => H (e i) k * H (e j) k)).trans
        (h.orth _ _ (e.injective.ne ij))
    · intro x
      exact mark x.val x.property.1 x.property.2
  have card := Fintype.card_congr e
  change Fintype.card (Option (Option (Rest a b))) = Fintype.card X at card
  rw [Fintype.card_option,Fintype.card_option] at card
  exact ⟨Rest a b,inferInstance,_,tile hh,card⟩

end Positions
end FullPropus

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

structure FullPropus (a c d : G → ℤ) : Prop where
  aSign : ∀ t, Sign (a t)
  cSign : ∀ t, Sign (c t)
  dSign : ∀ t, Sign (d t)
  even : ∀ t, d (-t) = d t
  c0 : c 0 = 1
  d0 : d 0 = -1
  diag : ∀ t, t ≠ 0 → c (-(t+t)) = c (-t) * d t
  energy : ∀ t, 2*corr a a t + corr c c t + corr d d t =
    if t = 0 then 4*(Fintype.card G : ℤ) else 0

namespace FullPropus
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

variable {a c d : G → ℤ} (h : FullPropus a c d)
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

theorem marked_product (x : (Bool × G) × Bool)
    (ne : x ≠ ((true,0),true)) (nf : x ≠ ((true,0),false)) :
    weigh a c d x x = weigh a c d x ((true,0),true) *
      weigh a c d x ((true,0),false) := by
  rcases x with ⟨⟨b,t⟩,i⟩
  cases b <;> cases i
  · simp only [weigh,add_neg_cancel,h.d0,zero_add]
    rcases h.aSign t with e | e <;> rw [e] <;> decide
  · simp only [weigh,add_neg_cancel,h.d0,zero_add,back]
    rcases h.aSign (-t) with e | e <;> rw [e] <;> decide
  · have ht : t ≠ 0 := fun z => nf (by rw [z])
    simp only [weigh,back,zero_add,h.even,h.diag t ht]
    ring
  · have ht : t ≠ 0 := fun z => ne (by rw [z])
    simp only [weigh,back,zero_add,h.even,h.diag t ht]
    ring

theorem tiles :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T + 2 = 4 * Fintype.card G := by
  obtain ⟨T,fT,C,hC,hc⟩ := tile_from_positions h.hadamard
    (a := ((true,0),true)) (b := ((true,0),false)) (by simp)
    (by simp [weigh,back,h.c0]) (by simp [weigh,h.d0]) h.marked_product
  refine ⟨T,fT,C,hC,?_⟩
  rw [hc,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  ring

theorem exact_value {n : ℕ} (size : 4 * Fintype.card G = n + 1)
    (hn : 3 ≤ n) (he : n ≠ 6) : IsBookRamsey (n-2) n (4*n-3) := by
  obtain ⟨T,fT,C,hC,hc⟩ := h.tiles
  exact exact_tile hC (by omega) hn he

end FullPropus
end Book.MarkedHadamard

/-! ## Marked323 -/

/-!
# A marked symmetric Hadamard matrix of order 324

The sequence group is Z/9 × Z/9. Bits are indexed by 9 x + y and
a set bit is a negative entry. The words are invariant under the map
(x,y) ↦ (x+6y,3x+4y). The proof checks all 81 lags directly.
-/

namespace Book.MarkedHadamard
namespace Case323
open Propus

abbrev G := Fin 9 × Fin 9

private def word (w : ℕ) (t : G) : ℤ :=
  if w.testBit (9*t.1.val+t.2.val) then -1 else 1

def a := word 0x1020b018d6cf1c13dbbc8
def c := word 0x16b816a84d80af41ab2b4
def d := word 0x15bd0750f7795705ad733

private def energy (x y : Fin 9) : Prop :=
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

end Case323

theorem tile_322 :
    ∃ (T : Type) (_ : Fintype T) (C : T → T → ℤ),
      Board.Tile C ∧ Fintype.card T = 322 := by
  obtain ⟨T,fT,C,hC,hc⟩ := Case323.checked.tiles
  simp only [Case323.G,Fintype.card_prod,Fintype.card_fin] at hc
  exact ⟨T,fT,C,hC,by omega⟩

end Book.MarkedHadamard

namespace Book
theorem value_321_323 : IsBookRamsey 321 323 1289 :=
  MarkedHadamard.Case323.checked.exact_value (n := 323)
    (by simp [MarkedHadamard.Case323.G]) (by decide) (by decide)
end Book

/-! ## Adjacent81 -/

/-!
# Two book Ramsey numbers from one marked array

The two inputs are a general reduction for a regular colouring and a
three-word certificate on the group (ℤ/9ℤ)². The upper and lower bounds
are both part of IsBookRamsey.
-/

namespace Book

namespace MarkedHadamard.FullPropus
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a c d : G → ℤ}

theorem consecutive (h : FullPropus a c d) {n : ℕ} (size : Fintype.card G = n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  obtain ⟨T,fT,C,hC,hc⟩ := h.tiles
  exact Saturation.of_tile hC (by rw [hc,size])

theorem simultaneous (h : FullPropus a c d) {n : ℕ}
    (size : Fintype.card G = n) (hn : 1 ≤ n) :
    IsBookRamsey (n-1) n (4*n-1) ∧
      IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  refine ⟨h.consecutive size, ?_⟩
  have p := h.exact_value (n := 4*n-1) (by omega) (by omega) (by omega)
  rw [show 4*n-1-2 = 4*n-3 by omega, show 4*(4*n-1)-3 = 16*n-7 by omega] at p
  exact p

end MarkedHadamard.FullPropus

/-- The consecutive case n = 81. -/
theorem value_80_81 : IsBookRamsey 80 81 323 :=
  MarkedHadamard.Case323.checked.consecutive (n := 81)
    (by simp [MarkedHadamard.Case323.G])

theorem both_81_323 :
    IsBookRamsey 80 81 323 ∧ IsBookRamsey 321 323 1289 :=
  ⟨value_80_81,value_321_323⟩

end Book
