import BookRamsey
import BookBipRange335
import BookFactorFive

/-! ## BipRange377 -/

/-!
# The interval through 377, excluding 302
-/
namespace Book.Bip

private theorem shortPrime (n : ℕ) (h : 2 ≤ n) (cap : Nat.sqrt n < 40)
    (s : ∀ j : Fin 40, 2 ≤ j.val → ¬ j.val ∣ n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h,?_⟩
  intro j hj b
  exact s ⟨j,lt_of_le_of_lt b cap⟩ hj

theorem border_366 : IsRamsey 366 1461 :=
  border_prime_power 1459 1 366
    (shortPrime _ (by decide) (by decide +kernel) (by decide +kernel))
    (by decide) (by decide) (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
theorem through_377_except_302 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 377) (e : n ≠ 302) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 335
  · exact through_335_except_302 n lo small e
  by_cases odd : n%2=1
  · exact odd_through_603 n lo (by omega) odd
  have a : 168 ≤ n/2 := by omega
  have b : n/2 ≤ 188 := by omega
  rw [show n = 2*(n/2) by omega]
  interval_cases n/2
  · exact twice_power_plus_two 167 1 (by decide) (by decide)
  · exact all_prime_power 337 1 (by decide) (by decide)
  · exact twice_power_plus_two 13 2 (by decide) (by decide)
  · exact half_prime_power 683 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 7 3 (by decide) (by decide)
  · exact half_prime_power 691 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 347 1 (by decide) (by decide)
  · exact all_prime_power 349 1 (by decide) (by decide)
  · exact twice_skew_prime_power 43 1 3 (by decide) (by decide) (by decide)
  · exact all_prime_power 353 1 (by decide) (by decide)
  · exact value_356
  · exact of_prime_order 1429 1 (shortPrime _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 359 1 (by decide) (by decide)
  · exact all_prime_power 19 2 (by decide) (by decide)
  · exact half_prime_power 727 1 (by decide) (by decide) (by decide) (by decide)
  · exact border_366
  · exact all_prime_power 367 1 (by decide) (by decide)
  · exact half_prime_power 739 1 (by decide) (by decide) (by decide) (by decide)
  · exact half_prime_power 743 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 373 1 (by decide) (by decide)
  · exact half_prime_power 751 1 (by decide) (by decide) (by decide) (by decide)

end Book.Bip
