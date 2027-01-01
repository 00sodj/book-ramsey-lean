import BookRamsey
import BookTileDouble
import BookTernary

/-! ## Cyclic94 -/

/-! Cyclic ternary witnesses and their doubles. Bits are read from the low end. -/

namespace Book.Kiyasu.Ternary.Cyc47
open Amicable Propus

abbrev G := Fin 23

private def word (p n : ℕ) (t : G) : ℤ :=
  let k := t.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

def a := word 0x64261 0xbd00
def b := word 0x4c320 0x23c40
def c := word 0xa821 0x64a
def d := word 0x59009a 0x200004
def e := word 0x210084 0x58001b
def f := word 0x430094 0x3c5100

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

end Book.Kiyasu.Ternary.Cyc47

namespace Book

theorem value_93_94 : IsBookRamsey 93 94 375 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Cyc47.checked
  exact adjacent_double_of_tile (n := 94) h (by simp [Kiyasu.Ternary.Cyc47.G] at c; omega)
    (by decide) (by decide)

theorem cyclic_seed_47 :
    IsBookRamsey 46 47 187 ∧ IsBookRamsey 185 187 745 :=
  Kiyasu.Ternary.simultaneous (n := 47) Kiyasu.Ternary.Cyc47.checked
    (by simp [Kiyasu.Ternary.Cyc47.G])

end Book
