import BookRamsey
import BookTernary

/-! ## Kiyasu163 -/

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

namespace Book

theorem simultaneous_163_651 :
    IsBookRamsey 162 163 651 ∧ IsBookRamsey 649 651 2601 :=
  Kiyasu.Ternary.simultaneous (n := 163) Kiyasu.Ternary.Case163.checked
    (by simp [Kiyasu.Ternary.Case163.G])

theorem value_162_163 : IsBookRamsey 162 163 651 := simultaneous_163_651.1

theorem value_649_651 : IsBookRamsey 649 651 2601 := simultaneous_163_651.2

end Book
