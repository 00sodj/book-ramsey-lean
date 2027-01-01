import BookRamsey
import BookBipRange333
import BookBipBorder

/-! ## BipRange335 -/

/-!
# Closing the gap at 238 and reaching 335

The same bordered construction gives both 238 and 334. The second
case uses the field of order 11³.
-/
namespace Book.Bip

theorem through_301 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 301) : IsRamsey n (4*n-3) := by
  by_cases e : n = 238
  · subst n
    exact value_238
  exact through_301_except_238 n lo hi e

theorem value_334 : IsRamsey 334 1333 :=
  border_prime_power 11 3 334 (by decide) (by decide) (by decide) (by decide)

theorem through_335_except_302 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 335) (e : n ≠ 302) :
    IsRamsey n (4*n-3) := by
  by_cases a : n ≤ 301
  · exact through_301 n lo a
  by_cases b : n ≤ 333
  · exact through_333_except_238_302 n lo b (by omega) e
  by_cases f : n = 334
  · subst n
    exact value_334
  exact odd_through_603 n lo (by omega) (by omega)

theorem through_333_except_302 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 333) (e : n ≠ 302) :
    IsRamsey n (4*n-3) := through_335_except_302 n lo (by omega) e

end Book.Bip
