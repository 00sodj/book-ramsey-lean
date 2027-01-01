import BookRamsey
import BookBip298
import BookQuarticPair

/-! ## BipRange333 -/

/-!
# The interval through 333, with two exceptions
-/
namespace Book.Bip

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem through_333_except_238_302 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 333)
    (e : n ≠ 238) (f : n ≠ 302) : IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 301
  · exact through_301_except_238 n lo small e
  by_cases odd : n%2=1
  · exact odd_through_603 n lo (by omega) odd
  have a : 152 ≤ n/2 := by omega
  have b : n/2 ≤ 166 := by omega
  rw [show n = 2*(n/2) by omega]
  interval_cases n/2
  · exact half_prime_power 607 1 (by decide) (by decide) (by decide) (by decide)
  · exact quartic_306
  · exact all_prime_power 307 1 (by decide) (by decide)
  · exact half_prime_power 619 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 311 1 (by decide) (by decide)
  · exact all_prime_power 313 1 (by decide) (by decide)
  · exact half_prime_power 631 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 317 1 (by decide) (by decide)
  · exact of_prime_order 1277 1 (by decide) (by decide) (by decide) (by decide)
  · exact half_prime_power 643 1 (by decide) (by decide) (by decide) (by decide)
  · exact half_prime_power 647 1 (by decide) (by decide) (by decide) (by decide)
  · exact of_prime_order 1301 1 (by decide) (by decide) (by decide) (by decide)
  · exact twice_power_plus_two 163 1 (by decide) (by decide)
  · exact half_prime_power 659 1 (by decide) (by decide) (by decide) (by decide)
  · exact all_prime_power 331 1 (by decide) (by decide)

end Book.Bip
