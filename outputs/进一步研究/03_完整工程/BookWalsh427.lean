import BookRamsey
import BookQuartet

/-! ## Walsh427 -/

/-!
# A difference construction on 71 groups of size 24

The signed pattern consists of a negative loop, five edges and two
symmetric conference matrices of order 6. The labels on the two
conference blocks have distinct unsigned differences modulo 71.
The five isolated edges supply the remaining differences.

The vectors come from a normalized Paley Hadamard matrix of order 12.
The eleven nonconstant rows are tensored with (1,1), the full set with
(1,−1). The weights are respectively 1 and 5. This gives energy −49
within a doubled column and −1 between different doubled columns.

All masks are written in row order, starting at the least significant bit.
The owner table supplies both a covering certificate and uniqueness.
-/

namespace Book.Walsh.Case427

def pattern (i j : Fin 23) : ℤ :=
  let p : ℕ := 521724756378949456670897405417652536738127642714683826037240191249378318715573381127265452091617735420604249045120048463678630707222173138894035619923439386624
  let n : ℕ := 329510307326626181129554150096152676868321079436879402571824890182391727125372400801655953476001201410017625806609775036222998799019118740937783504777362014209
  let k := 23*i.val + j.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

def vectors (i : Fin 23) (x : Fin 24) : ℤ :=
  let n : ℕ := 5145543541732141097711235606104966386222079991802940507883728916563124330117963329379095974955722135237444681574839058156914624051974924256602620620870491340341756108
  if n.testBit (24*i.val + x.val) then -1 else 1

def label (i : Fin 23) : ZMod 71 :=
  ([0,0,11,0,25,0,26,0,28,0,33,0,1,3,7,16,51,0,5,17,39,47,57] :
    List (ZMod 71)).getD i.val 0

def owner (d : ZMod 71) : Fin 23 :=
  ([0,11,12,11,13,17,12,11,20,14,21,1,18,13,22,12,11,17,20,22,16,16,19,16,21,3,5,16,7,21,19,22,20,9,18,15,16,20,10,17,19,21,18,8,14,6,4,17,13,20,12,11,18,22,19,15,15,17,15,19,2,22,15,21,14,14,18,14,13,13,12] :
    List (Fin 23)).getD d.val 0

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem checked : Kit pattern label vectors := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · exact ⟨0,rfl⟩
  · decide +kernel
  · have cover : ∀ d, pattern (owner d) (owner (-d)) ≠ 0 ∧
        label (owner (-d)) - label (owner d) = d := by decide +kernel
    exact fun d => ⟨_,_,cover d⟩
  · have unique : ∀ i j, pattern i j ≠ 0 → owner (label j - label i) = i := by
      decide +kernel
    intro i j a b e g q
    exact (unique i j e).symm.trans ((congrArg owner q).trans (unique a b g))
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · have norm : ∀ i, dot pattern i i = if i.val < 11 then (1 : ℤ) else 5 := by
      decide +kernel
    simp only [norm]
    decide +kernel

end Book.Walsh.Case427

namespace Book

theorem value_425_427 : IsBookRamsey 425 427 1705 :=
  Walsh.Case427.checked.exact_value (n := 427) (by simp) (by decide) (by decide)

theorem KTwo.value_427 : KTwo.IsRamsey 427 1705 :=
  ⟨KTwo.nonsquare_upper 427 (by decide)
    (KTwo.not_two_squares (p := 11) (by decide) (by decide) (by decide) (by decide)),
    (Walsh.Case427.checked.joint_lower (n := 427) (by simp)).2⟩

theorem Bip.value_427 : Bip.IsRamsey 427 1705 :=
  Walsh.Case427.checked.bipartite (by simp) (by decide)

theorem joint_427 :
    IsBookRamsey 425 427 1705 ∧ KTwo.IsRamsey 427 1705 ∧ Bip.IsRamsey 427 1705 :=
  ⟨value_425_427,KTwo.value_427,Bip.value_427⟩

end Book

/-! ## Odd469 -/

/-!
# The odd interval through 469

At 427 use two disjoint difference sets on 71 points. At 429 use the
three balanced path arrays with weights 8, 8, 10. The remaining entries
of the interval use the established prime-power constructions.
-/

namespace Book

theorem joint_429 :
    IsBookRamsey 427 429 1713 ∧ KTwo.IsRamsey 429 1713 ∧ Bip.IsRamsey 429 1713 := by
  have r := WalshShift.triangle (WalshShift.Balanced.binary 3)
    (WalshShift.Balanced.binary 3) (WalshShift.Balanced.golay 0 1 0)
    (by decide) (by decide) (by decide)
  exact ⟨r.1,⟨KTwo.nonsquare_upper 429 (by decide)
    (KTwo.not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide)),
    r.2.1⟩,r.2.2⟩

theorem value_427_429 : IsBookRamsey 427 429 1713 := joint_429.1

theorem KTwo.value_429 : KTwo.IsRamsey 429 1713 := joint_429.2.1

theorem Bip.value_429 : Bip.IsRamsey 429 1713 := joint_429.2.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
theorem gap_two_odd_through_469 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 469) (ho : Odd n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  by_cases h : n ≤ 425
  · exact gap_two_odd_through_425 n lo h ho
  obtain ⟨k,hk⟩ := ho
  have a : 213 ≤ k := by omega
  have b : k ≤ 234 := by omega
  subst n
  interval_cases k
  · exact value_425_427
  · exact value_427_429
  · exact szekeres 431 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 431 1 (by decide +kernel) (by decide) ⟨215,rfl⟩
  · exact odd_prime_power 433 1 (by decide +kernel) (by decide) ⟨216,rfl⟩
  · exact sixteen_prime_power 109 1 (by decide +kernel) (by decide) (by decide)
  · exact szekeres 439 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 439 1 (by decide +kernel) (by decide) ⟨219,rfl⟩
  · exact szekeres 443 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 443 1 (by decide +kernel) (by decide) ⟨221,rfl⟩
  · exact double_odd_prime_power 223 1 (by decide +kernel) (by decide) ⟨111,rfl⟩
  · exact skew_prime_power 223 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 449 1 (by decide +kernel) (by decide) ⟨224,rfl⟩
  · exact sixteen_prime_power 113 1 (by decide +kernel) (by decide) (by decide)
  · exact double_odd_prime_power 227 1 (by decide +kernel) (by decide) ⟨113,rfl⟩
  · exact skew_prime_power 227 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 457 1 (by decide +kernel) (by decide) ⟨228,rfl⟩
  · exact Board.tile_prime_power Board.available4 229 1 (by decide +kernel) (by decide) (by decide)
      (n := 461) (by decide) (by decide) (by decide)
  · exact odd_prime_power 461 1 (by decide +kernel) (by decide) ⟨230,rfl⟩
  · exact odd_prime_power 463 1 (by decide +kernel) (by decide) ⟨231,rfl⟩
  · exact szekeres 467 1 (by decide +kernel) (by decide) (by decide)
  · exact odd_prime_power 467 1 (by decide +kernel) (by decide) ⟨233,rfl⟩

end Book
