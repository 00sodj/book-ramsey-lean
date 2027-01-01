import BookRamsey
import BookBip302Data

/-! ## Bip302Gram -/

/-!
# Certificate for the two Gram matrices of the 448 by 448 core

For rows from the same group, their measured score divided by 32,
then shifted by 14, depends on the XOR of their local coordinates.
For distinct groups the score is zero. The same checks are made for
columns. Only the upper triangle of the fourteen groups is needed.
-/
namespace Book.Bip302
open Finset
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

def target (x y : X) : ℕ :=
  lane 0x2ad70599715acd18463182d715c5915b2318c63c (x.val ^^^ y.val)

def Measured (r : Bool) (i : I) : Prop :=
  ∀ (k : I), i.val ≤ k.val → ∀ (x y : X),
    let w := labels r i x ^^^ labels r k y
    28 + pop (idxBits w) = 2*pop (allBits w) + if i=k then target x y else 14

private theorem falseGram0 : Measured false 0 := by unfold Measured; decide +kernel
private theorem falseGram1 : Measured false 1 := by unfold Measured; decide +kernel
private theorem falseGram2 : Measured false 2 := by unfold Measured; decide +kernel
private theorem falseGram3 : Measured false 3 := by unfold Measured; decide +kernel
private theorem falseGram4 : Measured false 4 := by unfold Measured; decide +kernel
private theorem falseGram5 : Measured false 5 := by unfold Measured; decide +kernel
private theorem falseGram6 : Measured false 6 := by unfold Measured; decide +kernel
private theorem falseGram7 : Measured false 7 := by unfold Measured; decide +kernel
private theorem falseGram8 : Measured false 8 := by unfold Measured; decide +kernel
private theorem falseGram9 : Measured false 9 := by unfold Measured; decide +kernel
private theorem falseGram10 : Measured false 10 := by unfold Measured; decide +kernel
private theorem falseGram11 : Measured false 11 := by unfold Measured; decide +kernel
private theorem falseGram12 : Measured false 12 := by unfold Measured; decide +kernel
private theorem falseGram13 : Measured false 13 := by unfold Measured; decide +kernel

private theorem trueGram0 : Measured true 0 := by unfold Measured; decide +kernel
private theorem trueGram1 : Measured true 1 := by unfold Measured; decide +kernel
private theorem trueGram2 : Measured true 2 := by unfold Measured; decide +kernel
private theorem trueGram3 : Measured true 3 := by unfold Measured; decide +kernel
private theorem trueGram4 : Measured true 4 := by unfold Measured; decide +kernel
private theorem trueGram5 : Measured true 5 := by unfold Measured; decide +kernel
private theorem trueGram6 : Measured true 6 := by unfold Measured; decide +kernel
private theorem trueGram7 : Measured true 7 := by unfold Measured; decide +kernel
private theorem trueGram8 : Measured true 8 := by unfold Measured; decide +kernel
private theorem trueGram9 : Measured true 9 := by unfold Measured; decide +kernel
private theorem trueGram10 : Measured true 10 := by unfold Measured; decide +kernel
private theorem trueGram11 : Measured true 11 := by unfold Measured; decide +kernel
private theorem trueGram12 : Measured true 12 := by unfold Measured; decide +kernel
private theorem trueGram13 : Measured true 13 := by unfold Measured; decide +kernel

theorem measured (r : Bool) : ∀ i, Measured r i := by
  cases r
  · exact cover14 (Measured false) falseGram0 falseGram1 falseGram2 falseGram3 falseGram4 falseGram5 falseGram6 falseGram7 falseGram8 falseGram9 falseGram10 falseGram11 falseGram12 falseGram13
  · exact cover14 (Measured true) trueGram0 trueGram1 trueGram2 trueGram3 trueGram4 trueGram5 trueGram6 trueGram7 trueGram8 trueGram9 trueGram10 trueGram11 trueGram12 trueGram13

theorem small_bound : ∀ x y : X, x ≠ y →
    32*((target x y : ℤ)-14) + 36*(∑ j, D j x * D j y) ≤ 0 := by
  decide +kernel

theorem large_bound : ∀ x y : Y, x ≠ y →
    32*(∑ i, U i x * U i y) + 36*(∑ j, V j x * V j y) ≤ 0 := by
  decide +kernel

end Book.Bip302
