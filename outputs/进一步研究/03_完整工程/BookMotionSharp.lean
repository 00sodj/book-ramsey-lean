import BookRamsey
import BookMotion
import BookMotionOrders

/-! ## MotionSharp -/

/-!
# Eliminating prime symmetries at the two remaining endpoints

At N = 254 a 17-group would have 16 fixed points with one half
of the other 238 vertices blue to each of them. Each ordered pair
of those points would require at least 68 moving vertices blue
to the first but red to the second. This exceeds the total budget.
The same count at N = 284 rules out a 19-group with 18 fixed points.
-/

namespace Book.Motion
open Finset Degree PageParity

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  {c : X → X → Bool}

theorem exclude_17_on_254 (pg : IsPGroup 17 G) (inv : Preserves G c)
    (sz : Fintype.card X=254) (sym : ∀ i j, c i j = c j i)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) :
    (frozen G X).card ≠ 16 := by
  classical
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro e
  have n : ((frozen G X)ᶜ).card = 2*119 := by rw [card_compl,e,sz]
  have row (i : X) (hi : i ∈ frozen G X) : (traffic c (frozen G X) i).card = 119 := by
    have t := blue_moves pg inv hi
    have deg := bounds_254 sym sz r b i
    omega
  have h : ∀ i ∈ frozen G X, ∀ j ∈ frozen G X, i ≠ j →
      68 ≤ (code c (frozen G X)ᶜ i j).card := by
    intro i hi j hj ne
    have v := code_dvd pg inv hi hj
    have u := half_lower r b (by decide) ne hi hj n (row i hi) (row j hj)
    omega
  have z := plotkin _ _ h
  rw [n,e] at z
  exact absurd z (by decide)

theorem exclude_19_on_284 (pg : IsPGroup 19 G) (inv : Preserves G c)
    (sz : Fintype.card X=284) (sym : ∀ i j, c i j = c j i)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) :
    (frozen G X).card ≠ 18 := by
  classical
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  intro e
  have n : ((frozen G X)ᶜ).card = 2*133 := by rw [card_compl,e,sz]
  have row (i : X) (hi : i ∈ frozen G X) : (traffic c (frozen G X) i).card = 133 := by
    have t := blue_moves pg inv hi
    have deg := bounds_284 sym sz r b i
    omega
  have h : ∀ i ∈ frozen G X, ∀ j ∈ frozen G X, i ≠ j →
      76 ≤ (code c (frozen G X)ᶜ i j).card := by
    intro i hi j hj ne
    have v := code_dvd pg inv hi hj
    have u := half_lower r b (by decide) ne hi hj n (row i hi) (row j hj)
    omega
  have z := plotkin _ _ h
  rw [n,e] at z
  exact absurd z (by decide)

variable {p : ℕ} [hp : Fact p.Prime]

def allowed254 : List (ℕ × ℕ) := [(127,0),(31,6),(19,7),(13,20),(13,7),(11,23),(11,12),(11,1)]

theorem fixed_254 (pg : IsPGroup p G) (inv : Preserves G c)
    (act : ∃ x, x ∉ frozen G X) (large : 11 ≤ p)
    (sz : Fintype.card X=254) (sym : ∀ i j, c i j = c j i)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) :
    (p,(frozen G X).card) ∈ allowed254 := by
  have e := possibilities_254 pg inv act large sz sym r b
  have no : p=17 → (frozen G X).card ≠ 16 := by
    rintro rfl
    exact exclude_17_on_254 pg inv sz sym r b
  have sub : ∀ z ∈ list254, z ≠ (17,16) → z ∈ allowed254 := by decide +kernel
  exact sub _ e (fun eq => no (Prod.mk.inj eq).1 (Prod.mk.inj eq).2)

def allowed284 : List (ℕ × ℕ) := [(71,0),(47,2),(23,8),(17,12),(13,24),(13,11),(11,31),(11,20),(11,9)]

theorem fixed_284 (pg : IsPGroup p G) (inv : Preserves G c)
    (act : ∃ x, x ∉ frozen G X) (large : 11 ≤ p)
    (sz : Fintype.card X=284) (sym : ∀ i j, c i j = c j i)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) :
    (p,(frozen G X).card) ∈ allowed284 := by
  have e := possibilities_284 pg inv act large sz sym r b
  have no : p=19 → (frozen G X).card ≠ 18 := by
    rintro rfl
    exact exclude_19_on_284 pg inv sz sym r b
  have sub : ∀ z ∈ list284, z ≠ (19,18) → z ∈ allowed284 := by decide +kernel
  exact sub _ e (fun eq => no (Prod.mk.inj eq).1 (Prod.mk.inj eq).2)

end Book.Motion
