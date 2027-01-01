import BookRamsey
import BookTileDouble
import BookTernary

/-! ## Cyclic134 -/

/-! Cyclic ternary witnesses and their doubles. Bits are read from the low end. -/

namespace Book.Kiyasu.Ternary.Cyc67
open Amicable Propus

abbrev G := Fin 33

private def word (p n : ℕ) (t : G) : ℤ :=
  let k := t.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

def a := word 0x22830511 0x1685a00
def b := word 0x23800710 0x6b5800
def c := word 0x2885089 0x4038126
def d := word 0x104102082 0xd804806c
def e := word 0xc810204c 0x1140480a3
def f := word 0x29442e50 0x1d0300000

private def energy (t : G) : Prop :=
  corr a a t + corr b b t + 2*corr c c t = (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2 ∧
  corr d d t + corr e e t + 2*corr f f t = (2*(Fintype.card G : ℤ)+1)*unit t 0

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem energies : ∀ t, energy t := by unfold energy; decide +kernel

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

end Book.Kiyasu.Ternary.Cyc67

namespace Book

theorem value_133_134 : IsBookRamsey 133 134 535 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Cyc67.checked
  exact adjacent_double_of_tile (n := 134) h (by simp [Kiyasu.Ternary.Cyc67.G] at c; omega)
    (by decide) (by decide)

theorem cyclic_seed_67 :
    IsBookRamsey 66 67 267 ∧ IsBookRamsey 265 267 1065 :=
  Kiyasu.Ternary.simultaneous (n := 67) Kiyasu.Ternary.Cyc67.checked
    (by simp [Kiyasu.Ternary.Cyc67.G])

end Book
