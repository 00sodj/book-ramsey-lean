import BookRamsey
import BookTiles

/-! ## TileDecagon -/

/-!
# Five pairs on a cycle

Replace each vertex of a pentagon by a pair. For consecutive pairs, the
2 by 2 block has both rows (1,−1). Its transpose is the reverse block.
With the ten labels below, each undirected edge represents a distinct
difference modulo 41 up to sign. The 41 translates give a decomposition
into signed graphs of weight four.

This supplies the previously missing case u=3 in the weight-four lift.
For a Hadamard matrix of order 4u the number of groups is 16u−7.
-/

namespace Book
namespace Tile

def decagon (i j : Fin 10) : ℤ :=
  if (i.val/2+1)%5 = j.val/2 then
    if j.val%2=0 then 1 else -1
  else if (j.val/2+1)%5 = i.val/2 then
    if i.val%2=0 then 1 else -1
  else 0

theorem decagon_good : Good 4 decagon := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def loc41 (i : Fin 10) : ZMod 41 :=
  ([0,1,2,4,9,23,15,36,24,26] : List (ZMod 41)).getD i.val 0

set_option maxHeartbeats 2000000 in
theorem shape_ten : Shape 10 := by
  let e : Fin 10 ↪ ZMod 41 := ⟨loc41, by unfold Function.Injective; decide +kernel⟩
  have cover : ∀ d : ZMod 41, d ≠ 0 → ∃ i j, decagon i j ≠ 0 ∧ e j - e i = d := by
    unfold e
    decide +kernel
  have unique : ∀ i j a b, decagon i j ≠ 0 → decagon a b ≠ 0 →
      e j - e i = e b - e a → i = a := by
    unfold e
    decide +kernel
  let f : ZMod 41 ≃ Points (Fin 10) := Fintype.equivOfCardEq (by simp [Points])
  exact ⟨Fin 10, ZMod 41, inferInstance, inferInstance, _, Fintype.card_fin _,
    (cyclic decagon_good e cover unique).transport f⟩

theorem shape_all (u : ℕ) (hu : 2 ≤ u) : Shape (4*u-2) := by
  rcases (show u=2 ∨ u=3 ∨ 4 ≤ u by omega) with rfl | rfl | h
  · exact shape_six
  · exact shape_ten
  · exact shape_large u h

/-- The same matrix yields the book value and both complete bipartite lower bounds. -/
theorem four_joint {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 2 ≤ u) (hc : Fintype.card X = 4*u) :
    let n := u*(16*u-7)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
    (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) := by
  obtain ⟨Y,C,_,_,W,hy,g⟩ := shape_all u hu
  have size : Fintype.card (Join.Points (Fin 4) Y) = 16*u-7 := by
    simp only [Join.Points, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hy]
    omega
  have big : 2*25 ≤ u*(16*u-7) := Nat.mul_le_mul hu (by omega)
  have inc : Fintype.card (Join.Points (Fin 4) Y) = (Fintype.card X - 2)*4+1 := by omega
  have count : Fintype.card (Join.Points (Fin 4) Y)*Fintype.card X+4 =
      4*(u*(16*u-7)+1) := by rw [size,hc]; ring
  have both := of_hadamard g h (by omega) inc count
  exact ⟨⟨gap_two_upper _ (by omega) (by omega),both.1⟩,
    bipartite g h (by omega) inc count (by omega), both.2⟩

end Tile

theorem joint124 : IsBookRamsey 122 124 493 ∧ Bip.IsRamsey 124 493 ∧
    (∀ m, m < 493 → ¬ KTwo.Forces m 124) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact Tile.four_joint (u := 3)
    (Design.paley_hadamard (F := ZMod 11) (by simp)) (by decide) (by simp)

theorem value_122_124 : IsBookRamsey 122 124 493 := joint124.1

end Book

/-! ## TileBridgePowers -/

/-!
# Repeated projective planes of weights 17, 25, 29

Two complementary pairs of ternary sequences of length r are used.
The supports of the second pair are the coordinatewise complements of
those of the first one. The two weighing matrices therefore partition
the edges of a complete bipartite graph with 2r vertices on each side.
The repetitions work for all multiples of r+1 in the number of slots.

The common prime 1171 gives nine simultaneous families of even
parameters by combining these cases with the six weights from BipTile.
-/

namespace Book.Tile.Plane

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def x17 (e : Bool) (z : ZMod 17) : ℤ :=
  if e then ([0,0,0,0,0,0,0,0,1,1,-1,1,1,1,-1,-1,-1] : List ℤ).getD z.val 0
  else ([-1,1,1,-1,1,1,1,1,0,0,0,0,0,0,0,0,0] : List ℤ).getD z.val 0

private def y17 (e : Bool) (z : ZMod 17) : ℤ :=
  if e then ([0,1,0,0,0,0,0,1,1,0,0,1,-1,0,1,-1,1] : List ℤ).getD z.val 0
  else ([-1,0,1,1,-1,1,-1,0,0,1,1,0,0,-1,0,0,0] : List ℤ).getD z.val 0

theorem bridge17 : Bridge2 17 := by
  refine Bridge2.of_pairs (A := x17) (B := y17)
    (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem repeat17 : Repeats 17 :=
  bridge17.repeats (seed 17 1 (by decide) (by decide) (by decide)) (by decide)

private def x25 (e : Bool) (z : ZMod 25) : ℤ :=
  if e then ([0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1] : List ℤ).getD z.val 0
  else ([-1,-1,-1,-1,1,1,1,-1,1,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD z.val 0

private def y25 (e : Bool) (z : ZMod 25) : ℤ :=
  if e then ([0,0,0,0,0,1,0,1,-1,0,-1,0,-1,0,0,0,1,0,0,1,1,1,-1,1,1] : List ℤ).getD z.val 0
  else ([1,1,1,-1,1,0,1,0,0,1,0,-1,0,-1,1,1,0,-1,1,0,0,0,0,0,0] : List ℤ).getD z.val 0

theorem bridge25 : Bridge2 25 := by
  refine Bridge2.of_pairs (A := x25) (B := y25)
    (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem repeat25 : Repeats 25 :=
  bridge25.repeats (seed 5 2 (by decide) (by decide) (by decide)) (by decide)

private def x29 (e : Bool) (z : ZMod 29) : ℤ :=
  if e then ([0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,1,1,1,1,1,-1,1,-1,1,1,-1,-1,1] : List ℤ).getD z.val 0
  else ([1,-1,-1,1,-1,-1,-1,1,1,1,-1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD z.val 0

private def y29 (e : Bool) (z : ZMod 29) : ℤ :=
  if e then ([0,0,-1,0,0,-1,1,1,0,0,1,0,0,-1,0,0,1,0,1,0,0,-1,0,1,0,1,-1,-1,1] : List ℤ).getD z.val 0
  else ([1,-1,0,1,-1,0,0,0,-1,1,0,1,1,0,-1,-1,0,1,0,1,1,0,1,0,1,0,0,0,0] : List ℤ).getD z.val 0

theorem bridge29 : Bridge2 29 := by
  refine Bridge2.of_pairs (A := x29) (B := y29)
    (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem repeat29 : Repeats 29 :=
  bridge29.repeats (seed 29 1 (by decide) (by decide) (by decide)) (by decide)

theorem larger {r : ℕ} (hr : r = 17 ∨ r = 25 ∨ r = 29) : Repeats r := by
  rcases hr with rfl | rfl | rfl
  · exact repeat17
  · exact repeat25
  · exact repeat29

theorem Repeats.three {r : ℕ} (h : Repeats r) (hr : 3 ≤ r)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3)
    (ha : p^e%(r+1) = 1) :
    let n := (p^e+1)/4*((p^e-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have div := Nat.mod_add_div (p^e) (r+1)
  rw [ha] at div
  have pos : 0 < p^e/(r+1) := by
    by_contra! eq
    rw [Nat.eq_zero_of_le_zero eq, mul_zero] at div
    omega
  have s := h _ pos
  rw [show (r+1)*(p^e/(r+1)) = p^e-1 by omega] at s
  obtain ⟨b,k⟩ := field_lift p e hp he hq hr s
  exact ⟨b,Possible.bip_field p e hp he hq s,k⟩

end Book.Tile.Plane

namespace Book

theorem larger_plane_prime_power (r p e : ℕ) (hr : r = 17 ∨ r = 25 ∨ r = 29)
    (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3) (ha : p^e%(r+1) = 1) :
    let q := p^e
    let n := (q+1)/4*((q-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) :=
  (Tile.Plane.larger hr).three (by omega) p e hp he hq ha

/-- Simultaneous unbounded sequences of even n for all three hosts. -/
theorem tile_nine_joint_powers (r j : ℕ)
    (hr : r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 8 ∨ r = 9 ∨ r = 13 ∨ r = 17 ∨ r = 25 ∨ r = 29) :
    let q := 1171^(2*j+1)
    let n := (q+1)/4*((q-1)*r+1)+1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
      Bip.IsRamsey n (4*n-3) := by
  let q := 1171^(2*j+1)
  let n := (q+1)/4*((q-1)*r+1)+1
  have eq : q % 72 = 19 := by
    unfold q
    rw [pow_add,pow_mul,pow_one,Nat.mul_mod,Nat.pow_mod (1171^2),
      show 1171^2%72 = 1 by decide, one_pow]
    decide
  have geq : 1171 ≤ q := by
    unfold q
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right 1171 (show 1 ≤ 1171^(2*j) from Nat.succ_le_of_lt (pow_pos (by decide) _))
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+1)
    (Nat.lt_pow_self (by decide : 1 < 1171))
  have lo : q-1 ≤ (q-1)*r := by
    simpa using Nat.mul_le_mul_left (q-1) (show 1 ≤ r by omega)
  have ge : (q-1)*r+1 ≤ (q+1)/4*((q-1)*r+1) := by
    simpa using Nat.mul_le_mul_right ((q-1)*r+1) (show 1 ≤ (q+1)/4 by omega)
  have odd : ((q-1)*r+1)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show (q-1)%2 = 0 by omega, zero_mul]
    decide
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show ((q+1)/4)%2 = 1 by omega, odd]
  have mod9 : (4*n-3)%9 = 3 := by
    have shape : 4*n-3 = (q+1)*((q-1)*r+1)+1 := by
      unfold n
      rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
      omega
    have l : ((q-1)*r+1)%9 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, show (q-1)%9 = 0 by omega, zero_mul]
      decide
    rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 2 by omega, l]
  have hp : Nat.Prime 1171 := by decide +kernel
  have res : q%4 = 3 := by omega
  have tri : IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
    by_cases small : r ≤ 13
    · exact tile_six_prime_power r 1171 (2*j+1) hp (by omega) res (by
        change Tile.Plane.Range r ((q+1)/4)
        unfold Tile.Plane.Range Tile.Seeds.Range
        omega)
    · have hg : r = 17 ∨ r = 25 ∨ r = 29 := by omega
      have ha : 1171%(r+1) = 1 := by rcases hg with rfl|rfl|rfl <;> decide
      exact larger_plane_prime_power r 1171 (2*j+1) hg hp (by omega) res (by
        rw [Nat.pow_mod,ha,one_pow,Nat.mod_eq_of_lt (by omega)])
  exact ⟨show j < n by unfold n; omega, ev, tri.1, tri.2.2 (Or.inl mod9), tri.2.1⟩

theorem value_112954_112956 : IsBookRamsey 112954 112956 451821 :=
  (larger_plane_prime_power 17 163 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).1

theorem Bip.value_112956 : Bip.IsRamsey 112956 451821 :=
  (larger_plane_prime_power 17 163 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).2.1

theorem KTwo.value_112956 : KTwo.IsRamsey 112956 451821 :=
  (larger_plane_prime_power 17 163 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).2.2 (by decide)

theorem value_107282_107284 : IsBookRamsey 107282 107284 429133 :=
  (larger_plane_prime_power 25 131 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).1

theorem Bip.value_107284 : Bip.IsRamsey 107284 429133 :=
  (larger_plane_prime_power 25 131 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).2.1

theorem value_322822_322824 : IsBookRamsey 322822 322824 1291293 :=
  (larger_plane_prime_power 29 211 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).1

theorem Bip.value_322824 : Bip.IsRamsey 322824 1291293 :=
  (larger_plane_prime_power 29 211 1 (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide)).2.1

end Book
