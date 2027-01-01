import BookRamsey
import BookOrderSeeds
import BookPairedOrders

/-! ## OffsetSmall -/

/-!
# A corresponding interval of ordinary, off-diagonal Ramsey numbers

No premise about the existence of a matrix remains in the statements.
-/

namespace Book.KTwo.Offset
namespace Order

set_option maxHeartbeats 7400000 in
set_option maxRecDepth 12000 in
theorem through_100 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 100) : Order k := by
  interval_cases k
  · exact paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 3) 11 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)) 2
  · exact paley_first (k := 5) 19 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 3) 11 1 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 7) 3 3 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)) 3
  · exact paley_second (k := 9) 17 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 5) 19 1 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 11) 43 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 3) 11 1 (by decide) (by decide) (by decide)) 2
  · exact paley_second (k := 13) 5 2 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 7) 3 3 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 15) 59 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)) 4
  · exact paley_first (k := 17) 67 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 9) 17 1 (by decide) (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 19) 37 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 5) 19 1 (by decide) (by decide) (by decide)) 2
  · exact paley_first (k := 21) 83 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 11) 43 1 (by decide) (by decide) (by decide)) 1
  · exact seed_23
  · exact pow_two (paley_first (k := 3) 11 1 (by decide) (by decide) (by decide)) 3
  · exact paley_second (k := 25) 7 2 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 13) 5 2 (by decide) (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 27) 107 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 7) 3 3 (by decide) (by decide) (by decide)) 2
  · exact seed_29
  · exact pow_two (paley_first (k := 15) 59 1 (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 31) 61 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)) 5
  · exact paley_first (k := 33) 131 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 17) 67 1 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 35) 139 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 9) 17 1 (by decide) (by decide) (by decide) (by decide)) 2
  · exact paley_second (k := 37) 73 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 19) 37 1 (by decide) (by decide) (by decide) (by decide)) 1
  · exact seed_39
  · exact pow_two (paley_first (k := 5) 19 1 (by decide) (by decide) (by decide)) 3
  · exact paley_first (k := 41) 163 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 21) 83 1 (by decide) (by decide) (by decide)) 1
  · exact seed_43
  · exact pow_two (paley_first (k := 11) 43 1 (by decide) (by decide) (by decide)) 2
  · exact paley_first (k := 45) 179 1 (by decide) (by decide) (by decide)
  · exact pow_two (seed_23) 1
  · exact seed_47
  · exact pow_two (paley_first (k := 3) 11 1 (by decide) (by decide) (by decide)) 4
  · exact paley_second (k := 49) 97 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 25) 7 2 (by decide) (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 51) 101 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 13) 5 2 (by decide) (by decide) (by decide) (by decide)) 2
  · exact paley_first (k := 53) 211 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 27) 107 1 (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 55) 109 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 7) 3 3 (by decide) (by decide) (by decide)) 3
  · exact paley_first (k := 57) 227 1 (by decide) (by decide) (by decide)
  · exact pow_two (seed_29) 1
  · exact seed_59
  · exact pow_two (paley_first (k := 15) 59 1 (by decide) (by decide) (by decide)) 2
  · exact paley_first (k := 61) 3 5 (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 31) 61 1 (by decide) (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 63) 251 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 1) 3 1 (by decide) (by decide) (by decide)) 6
  · exact seed_65
  · exact pow_two (paley_first (k := 33) 131 1 (by decide) (by decide) (by decide)) 1
  · exact seed_67
  · exact pow_two (paley_first (k := 17) 67 1 (by decide) (by decide) (by decide)) 2
  · exact paley_second (k := 69) 137 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 35) 139 1 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 71) 283 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 9) 17 1 (by decide) (by decide) (by decide) (by decide)) 3
  · exact seed_73
  · exact pow_two (paley_second (k := 37) 73 1 (by decide) (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 75) 149 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 19) 37 1 (by decide) (by decide) (by decide) (by decide)) 2
  · exact paley_first (k := 77) 307 1 (by decide) (by decide) (by decide)
  · exact pow_two (seed_39) 1
  · exact paley_second (k := 79) 157 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 5) 19 1 (by decide) (by decide) (by decide)) 4
  · exact seed_81
  · exact pow_two (paley_first (k := 41) 163 1 (by decide) (by decide) (by decide)) 1
  · exact paley_first (k := 83) 331 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 21) 83 1 (by decide) (by decide) (by decide)) 2
  · exact paley_second (k := 85) 13 2 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (seed_43) 1
  · exact paley_first (k := 87) 347 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 11) 43 1 (by decide) (by decide) (by decide)) 3
  · exact seed_89
  · exact pow_two (paley_first (k := 45) 179 1 (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 91) 181 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (seed_23) 2
  · exact seed_93
  · exact pow_two (seed_47) 1
  · exact paley_first (k := 95) 379 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 3) 11 1 (by decide) (by decide) (by decide)) 5
  · exact paley_second (k := 97) 193 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 49) 97 1 (by decide) (by decide) (by decide) (by decide)) 1
  · exact paley_second (k := 99) 197 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two (paley_second (k := 25) 7 2 (by decide) (by decide) (by decide) (by decide)) 2

set_option maxRecDepth 12000 in
theorem from_102 (k : ℕ) (lo : 102 ≤ k) (hi : k ≤ 106) : Order k := by
  interval_cases k
  · exact pow_two (paley_second (k := 51) 101 1 (by decide) (by decide) (by decide) (by decide)) 1
  · exact seed_103
  · exact pow_two (paley_second (k := 13) 5 2 (by decide) (by decide) (by decide) (by decide)) 3
  · exact paley_first (k := 105) 419 1 (by decide) (by decide) (by decide)
  · exact pow_two (paley_first (k := 53) 211 1 (by decide) (by decide) (by decide)) 1

end Order

theorem through_100 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 100) : IsRamsey k (k+1) (4*k) :=
  (Order.through_100 k lo hi).adjacent lo

theorem dyadic_100 (k r : ℕ) (lo : 1 ≤ k) (hi : k ≤ 100) :
    IsRamsey (2^r*k) (2^r*k+1) (4*(2^r*k)) :=
  (Order.through_100 k lo hi).family lo r

end Book.KTwo.Offset

/-! ## OffsetRange -/

/-!
# Complete intervals for ordinary K₂,ₖ versus K₂,ₖ₊₁
-/

namespace Book.KTwo.Offset

theorem Order.through_106 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 106) : Order k := by
  by_cases a : k ≤ 100
  · exact Order.through_100 k lo a
  by_cases b : k = 101
  · subst k
    exact Paired.Case101.symmetric_order
  exact Order.from_102 k (by omega) hi

theorem symmetric_106 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 106) :
    ∃ A : Matrix (Fin (4*k)) (Fin (4*k)) ℤ, A.IsSymm ∧ A.IsHadamard :=
  (Order.through_106 k lo hi).standard

theorem through_106 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 106) : IsRamsey k (k+1) (4*k) :=
  (Order.through_106 k lo hi).adjacent lo

theorem dyadic_106 (k r : ℕ) (lo : 1 ≤ k) (hi : k ≤ 106) :
    IsRamsey (2^r*k) (2^r*k+1) (4*(2^r*k)) :=
  (Order.through_106 k lo hi).family lo r

end Book.KTwo.Offset
