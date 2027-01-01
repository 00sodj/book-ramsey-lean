import BookRamsey
import BookMotion

/-! ## Motion254 -/

/-!
# Prime symmetries on 254 vertices

Each row of the list gives a possible prime and fixed-point count
for a nontrivial action. Entries that survive are necessary cases only.
-/

namespace Book.Motion
open Degree PageParity

def list254 : List (ℕ × ℕ) :=
  [(127,0),(31,6),(19,7),(17,16),(13,20),(13,7),(11,23),(11,12),(11,1)]

set_option maxRecDepth 19000 in
set_option maxHeartbeats 4000000 in
private theorem check254 : ∀ p : Fin 255, 11 ≤ p.val → p.val.Prime →
    ∀ m : Fin 24, Test 254 1 14 120 134 p.val m.val →
    (p.val, 254-p.val*m.val) ≠ (41,8) →
    (p.val, 254-p.val*m.val) ∈ list254 := by
  decide +kernel

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  {c : X → X → Bool} {p : ℕ} [hp : Fact p.Prime]

theorem possibilities_254 (pg : IsPGroup p G) (inv : Preserves G c)
    (act : ∃ x, x ∉ frozen G X) (large : 11 ≤ p)
    (sz : Fintype.card X=254) (sym : ∀ i j, c i j = c j i)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) :
    (p, (frozen G X).card) ∈ list254 := by
  classical
  have w : Window (offset c (1:ℕ)) (1:ℕ) :=
    of_avoid (a:=63) (b:=64) sym (by omega) r b
  obtain ⟨m,u,eq⟩ := constraints pg inv act w sz (d:=14) (l:=120) (u:=134)
    (abs_254 sym sz r b) (bounds_254 sym sz r b)
  have pos := u.1
  have bound := u.2.1
  have pp : p ≤ p*m := Nat.le_mul_of_pos_right p pos
  have mm : 11*m ≤ p*m := Nat.mul_le_mul_right m large
  rw [eq]
  refine check254 ⟨p,by omega⟩ large hp.out ⟨m,by omega⟩ u ?_
  intro h
  change (p,254-p*m) = (41,8) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,val⟩ := h
  exact no_eight_41 pg inv sz r b sym (eq.trans val)

end Book.Motion
