import BookRamsey
import BookMotion

/-! ## Motion284 -/

/-!
# Prime symmetries on 284 vertices

Each row of the list gives a possible prime and fixed-point count
for a nontrivial action. Entries that survive are necessary cases only.
-/

namespace Book.Motion
open Degree PageParity

def list284 : List (ℕ × ℕ) :=
  [(71,0),(47,2),(23,8),(19,18),(17,12),(13,24),(13,11),(11,31),(11,20),(11,9)]

set_option maxRecDepth 19000 in
set_option maxHeartbeats 4000000 in
private theorem check284 : ∀ p : Fin 285, 11 ≤ p.val → p.val.Prime →
    ∀ m : Fin 26, Test 284 2 15 135 150 p.val m.val →
    (p.val, 284-p.val*m.val) ∈ list284 := by
  decide +kernel

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  {c : X → X → Bool} {p : ℕ} [hp : Fact p.Prime]

theorem possibilities_284 (pg : IsPGroup p G) (inv : Preserves G c)
    (act : ∃ x, x ∉ frozen G X) (large : 11 ≤ p)
    (sz : Fintype.card X=284) (sym : ∀ i j, c i j = c j i)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) :
    (p, (frozen G X).card) ∈ list284 := by
  classical
  have w : Window (offset c (2:ℕ)) (2:ℕ) :=
    of_avoid (a:=70) (b:=72) sym (by omega) r b
  obtain ⟨m,u,eq⟩ := constraints pg inv act w sz (d:=15) (l:=135) (u:=150)
    (abs_284 sym sz r b) (bounds_284 sym sz r b)
  have pos := u.1
  have bound := u.2.1
  have pp : p ≤ p*m := Nat.le_mul_of_pos_right p pos
  have mm : 11*m ≤ p*m := Nat.mul_le_mul_right m large
  rw [eq]
  exact check284 ⟨p,by omega⟩ large hp.out ⟨m,by omega⟩ u

end Book.Motion
