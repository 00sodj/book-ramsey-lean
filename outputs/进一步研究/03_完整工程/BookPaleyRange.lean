import BookRamsey
import BookTileDouble
import BookPropagation
import BookAdjacentInterval
import BookCyclicDouble
import BookCyclic134
import BookOffset

/-! ## EvenTilePaley -/

/-!
# Consecutive book numbers from a negative Paley reflection

If q is a prime power congruent to 3 modulo 8, the reflected array has
a tile of order q−1. Its ordinary and doubled colourings give consecutive
values at m and 2m, for m=(q+1)/4. The same tile supplies the two-page
gap at q. This includes every odd power of a prime congruent to 3 mod 8.
-/

namespace Book.EvenTilePaley

theorem triple (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 8 = 3)
    {m : ℕ} (size : p^e + 1 = 4*m) :
    IsBookRamsey (m-1) m (4*m-1) ∧
    IsBookRamsey (2*m-1) (2*m) (8*m-1) ∧
    IsBookRamsey (p^e-2) (p^e) (4*p^e-3) := by
  obtain ⟨X,fX,C,hc,order⟩ := MarkedHadamard.paley_tile p e hp he hq
  refine ⟨Saturation.of_tile hc (by omega),?_,
    MarkedHadamard.exact_tile hc order (by omega) (by omega)⟩
  by_cases small : m = 1
  · subst m
    exact SmallAdjacent.at_2
  rw [show 8*m-1 = 4*(2*m)-1 by omega]
  exact adjacent_double_of_tile hc (by omega) (by omega) (by omega)

theorem prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 8 = 3)
    {n : ℕ} (size : p^e + 1 = 2*n) : IsBookRamsey (n-1) n (4*n-1) := by
  have r := (triple p e hp he hq (m := n/2) (by omega)).2.1
  rw [show 2*(n/2)=n by omega,show 8*(n/2)-1=4*n-1 by omega] at r
  exact r

theorem odd_powers (p k : ℕ) (hp : p.Prime) (res : p%8 = 3) :
    let n := (p^(2*k+1)+1)/2
    k < n ∧ n%4 = 2 ∧ IsBookRamsey (n-1) n (4*n-1) := by
  have z : p^(2*k+1)%8 = 3 := by
    have u : p^2%8=1 := by rw [Nat.pow_mod,res]
    rw [pow_add,pow_mul,pow_one,Nat.mul_mod,Nat.pow_mod (p^2),u,one_pow,res]
    decide
  have gt : 2*k+1 < p^(2*k+1) := Nat.lt_pow_self hp.one_lt
  dsimp only
  exact ⟨by omega,by omega,prime_power p _ hp (by omega) z (by omega)⟩

theorem unbounded (B : ℕ) :
    ∃ n : ℕ, B < n ∧ n%4=2 ∧ IsBookRamsey (n-1) n (4*n-1) :=
  ⟨_,odd_powers 3 B (by decide) (by decide)⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem at_66 : IsBookRamsey 65 66 263 :=
  prime_power (n := 66) 131 1 (by decide) (by decide) (by decide) (by decide)

theorem at_70 : IsBookRamsey 69 70 279 :=
  prime_power (n := 70) 139 1 (by decide) (by decide) (by decide) (by decide)

theorem at_82 : IsBookRamsey 81 82 327 :=
  prime_power (n := 82) 163 1 (by decide) (by decide) (by decide) (by decide)

theorem at_90 : IsBookRamsey 89 90 359 :=
  prime_power (n := 90) 179 1 (by decide) (by decide) (by decide) (by decide)

theorem at_106 : IsBookRamsey 105 106 423 :=
  prime_power (n := 106) 211 1 (by decide) (by decide) (by decide) (by decide)

theorem at_114 : IsBookRamsey 113 114 455 :=
  prime_power (n := 114) 227 1 (by decide) (by decide) (by decide) (by decide)

theorem at_122 : IsBookRamsey 121 122 487 :=
  prime_power (n := 122) 3 5 (by decide) (by decide) (by decide) (by decide)

theorem at_126 : IsBookRamsey 125 126 503 :=
  prime_power (n := 126) 251 1 (by decide) (by decide) (by decide) (by decide)

theorem at_142 : IsBookRamsey 141 142 567 :=
  prime_power (n := 142) 283 1 (by decide) (by decide) (by decide) (by decide)

theorem at_154 : IsBookRamsey 153 154 615 :=
  prime_power (n := 154) 307 1 (by decide) (by decide) (by decide) (by decide)

theorem at_166 : IsBookRamsey 165 166 663 :=
  prime_power (n := 166) 331 1 (by decide) (by decide) (by decide) (by decide)

theorem at_174 : IsBookRamsey 173 174 695 :=
  prime_power (n := 174) 347 1 (by decide) (by decide) (by decide) (by decide)

theorem at_190 : IsBookRamsey 189 190 759 :=
  prime_power (n := 190) 379 1 (by decide) (by decide) (by decide) (by decide)

end Book.EvenTilePaley

/-! ## EvenTileRange -/

/-!
# All consecutive cases n = 2 modulo 4 up to 198

The first 16 values come from the initial interval. The following 34
use the doubled reflection, explicit marked arrays, conference graphs
and a shifted construction. Together they give 50 exact values.
-/

namespace Book.EvenTileRange
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem block (k : ℕ) (hi : k ≤ 33) :
    IsBookRamsey (4*k+66-1) (4*k+66) (4*(4*k+66)-1) := by
  interval_cases k
  · exact EvenTilePaley.at_66
  · exact EvenTilePaley.at_70
  · exact SmallAdjacent.large_field (n := 74) 73 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact value_77_78
  · exact EvenTilePaley.at_82
  · exact value_85_86
  · exact EvenTilePaley.at_90
  · exact value_93_94
  · exact SmallAdjacent.large_field (n := 98) 97 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact SmallAdjacent.large_field (n := 102) 101 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact EvenTilePaley.at_106
  · exact SmallAdjacent.large_field (n := 110) 109 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact EvenTilePaley.at_114
  · exact adjacent_of_conference (n := 118) Ridge117.conference (by rw [Fintype.card_fin])
  · exact EvenTilePaley.at_122
  · exact EvenTilePaley.at_126
  · exact value_129_130
  · exact value_133_134
  · exact SmallAdjacent.large_field (n := 138) 137 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact EvenTilePaley.at_142
  · exact value_145_146
  · exact SmallAdjacent.large_field (n := 150) 149 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact EvenTilePaley.at_154
  · exact SmallAdjacent.large_field (n := 158) 157 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact value_161_162
  · exact EvenTilePaley.at_166
  · exact SmallAdjacent.large_field (n := 170) 13 2 (by decide) (by decide)
      (by decide) (by decide)
  · exact EvenTilePaley.at_174
  · exact value_177_178
  · exact SmallAdjacent.large_field (n := 182) 181 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact adjacent_of_conference (n := 186) Ridge185.conference (by rw [Fintype.card_fin])
  · exact EvenTilePaley.at_190
  · exact SmallAdjacent.large_field (n := 194) 193 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact SmallAdjacent.large_field (n := 198) 197 1 (by decide) (by decide)
      (by decide) (by decide)

theorem through_198 (n : ℕ) (res : n%4 = 2) (hi : n ≤ 198) :
    IsBookRamsey (n-1) n (4*n-1) := by
  by_cases small : n ≤ 63
  · exact adjacent_through_63 n (by omega) small
  have h := block ((n-66)/4) (by omega)
  rwa [show 4*((n-66)/4)+66=n by omega] at h

theorem fifty (k : ℕ) (hi : k < 50) :
    IsBookRamsey (4*k+1) (4*k+2) (16*k+7) := by
  have h := through_198 (4*k+2) (by omega) (by omega)
  rwa [show 4*k+2-1 = 4*k+1 by omega,show 4*(4*k+2)-1=16*k+7 by omega] at h

end Book.EvenTileRange
