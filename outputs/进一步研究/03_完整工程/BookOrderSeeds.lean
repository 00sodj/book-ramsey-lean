import BookRamsey
import BookOrders
import BookQuadruple
import BookTileDouble
import BookCyclicDouble
import BookCyclic134

/-! ## OffsetSeeds -/

/-!
# Additional symmetric Hadamard orders

The two short cyclic certificates at v = 29 and 43 use the difference sets
of Di Matteo, Đoković and Kotsireas (2015), sections 4.2 and 4.3.
https://doi.org/10.1515/spma-2015-0022
The block order here is B (repeated), D, A (symmetric); set bits give
positive signs. At 43 the repeated block uses quadratic residues.
-/

namespace Book.KTwo.Offset.Order
open Finset

private theorem core_by_equiv {X T : Type} [Fintype X] [Fintype T]
    {S : X → X → ℤ} (h : BipSkew.Core S) (i : T ≃ X) :
    BipSkew.Core (fun x y => S (i x) (i y)) := by
  refine ⟨fun _ => h.diag _,fun _ _ ne => h.sign _ _ (i.injective.ne ne),
    fun _ _ => h.skew _ _,?_,?_⟩
  · intro x
    exact (i.sum_comp (S (i x))).trans (h.rows _)
  · intro x y ne
    exact (i.sum_comp (fun k => S (i x) k * S (i y) k)).trans (h.corr _ _ (i.injective.ne ne))

theorem of_skew {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : BipSkew.Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*Fintype.card X = p^e + 3) :
    Order (p^e + 2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨T,iT,dT,M,N,a,r⟩ := Kiyasu.field_split (GaloisField p e) (by rw [card]; exact hq)
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have u : Fintype.card (BipSkew.Rest z) = Fintype.card X - 1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ z),card_univ]
  let i : T ≃ BipSkew.Rest z := Fintype.equivOfCardEq (by omega)
  obtain ⟨V,fV,K,hK,hc⟩ := Kiyasu.tiles (core_by_equiv (BipSkew.core z h) i) a
  exact of_tile hK (by omega)

theorem skew_paley (p e r f : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1)
    (hr : r.Prime) (hf : f ≠ 0) (hs : r^f % 4 = 3) (sz : 2*(r^f+1) = p^e + 3) :
    Order (p^e + 2) := by
  obtain ⟨X,iX,H,S,c,h⟩ := Amicable.available_paley r f hr hf hs
  exact of_skew (S := S) ⟨h.diag,h.sign,h.skew,h.orth⟩ p e hp he hq (by omega)

theorem seed_23 : Order 23 := of_matrix KPropus.checked92 (by simp)

namespace Cyclic29

private def word (w : ℕ) (i : Fin 29) : ℤ := if w.testBit i.val then 1 else -1

def a : Fin 29 → ℤ := word 534211176
def c : Fin 29 → ℤ := word 519353100
def d : Fin 29 → ℤ := word 249302748

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem check : Propus.Unmarked a c d := by
  constructor
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · decide +kernel
  · decide +kernel

end Cyclic29

theorem seed_29 : Order 29 := of_matrix Cyclic29.check.hadamard (by simp)

namespace Cyclic43

private def word (w : ℕ) (i : Fin 43) : ℤ := if w.testBit i.val then 1 else -1

def a : Fin 43 → ℤ := word 5117392458157
def c : Fin 43 → ℤ := word 8704074419908
def d : Fin 43 → ℤ := word 1610472158952

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem check : Propus.Unmarked a c d := by
  constructor
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  · decide +kernel
  · decide +kernel

end Cyclic43

theorem seed_43 : Order 43 := of_matrix Cyclic43.check.hadamard (by simp)

theorem seed_39 : Order 39 :=
  skew_paley 37 1 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seed_59 : Order 59 := of_conference Ridge117.conference (by simp)

theorem seed_93 : Order 93 := of_conference Ridge185.conference (by simp)

theorem seed_103 : Order 103 := of_matrix Propus.Case412.symmetric Propus.Case412.order

theorem seed_47 : Order 47 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Cyc47.checked
  exact of_tile h (by simp [Kiyasu.Ternary.Cyc47.G] at c; omega)

theorem seed_65 : Order 65 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.Case65.checked.pair.tiles
  exact of_tile h (by simp [Kiyasu.Ternary.Case65.G] at c; omega)

theorem seed_67 : Order 67 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Cyc67.checked
  exact of_tile h (by simp [Kiyasu.Ternary.Cyc67.G] at c; omega)

theorem seed_73 : Order 73 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Case73.checked
  exact of_tile h (by simp [Kiyasu.Ternary.Case73.G] at c; omega)

theorem seed_81 : Order 81 := by
  obtain ⟨T,fT,A,h,c⟩ := MarkedHadamard.Case323.checked.tiles
  exact of_tile h (by simp [MarkedHadamard.Case323.G] at c; omega)

theorem seed_89 : Order 89 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.Case89.checked.pair.tiles
  exact of_tile h (by simp [Kiyasu.Ternary.Case89.G] at c; omega)

theorem seed_163 : Order 163 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Case163.checked
  exact of_tile h (by simp [Kiyasu.Ternary.Case163.G] at c; omega)

end Book.KTwo.Offset.Order
