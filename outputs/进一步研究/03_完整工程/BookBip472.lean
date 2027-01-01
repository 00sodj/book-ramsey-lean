import BookRamsey
import BookHigher
import BookDoubling
import BookBip452
import BookBipThirteen

/-! ## Bip472 -/

/-!
# Doubling a skew conference matrix without a companion

The four length-59 circulants are from R. J. Fletcher, C. Koukouvinos
and J. Seberry, Discrete Mathematics 286 (2004), 251–253.
https://www.sciencedirect.com/science/article/pii/S0012365X04002687
Numerical data are as tabulated by SageMath in GS_skew_hadamard_smallcases
for order 236, with each minus sign represented by a set bit.
The autocorrelation and skew identities are independently checked here.
-/
namespace Book.BipSkew
set_option maxRecDepth 48000 in
set_option maxHeartbeats 44000000 in
theorem fks : Conference (BipGS.words 59
    0x22b62183e7b92ba 0x22b62183e7b92ba 0x7bb5beefcd8a3c8 0x7ed3487aea9d8c0).array :=
  BipGS.of_words _ _ _ _ _ (by unfold BipGS.Test; decide +kernel)

end Book.BipSkew

namespace Book.Bip

theorem fks_powers (k : ℕ) : IsRamsey (2^k*236) (4*(2^k*236)-3) :=
  skew_powers BipSkew.fks (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
    (by decide) k

theorem value_472 : IsRamsey 472 1885 := fks_powers 1

end Book.Bip

/-! ## BipComplete489 -/

/-!
# A continuous interval of exact values up to 489
-/
namespace Book.Bip

private theorem provePrime489 (p : ℕ) (h : 2 ≤ p) (cap : Nat.sqrt p < 45)
    (s : ∀ j : Fin 45, 2 ≤ j.val → ¬ j.val ∣ p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h,?_⟩
  exact fun j a b => s ⟨j,lt_of_le_of_lt b cap⟩ a

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem through_489 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 489) : IsRamsey n (4*n-3) := by
  by_cases e : n ≤ 471
  · exact through_471 n lo e
  by_cases o : n%2 = 1
  · exact odd_through_5545 n lo (by omega) o
  have a : 236 ≤ n/2 := by omega
  have b : n/2 ≤ 244 := by omega
  rw [show n = 2*(n/2) by omega]
  interval_cases n/2
  · exact value_472
  · exact half_prime_power 947 1 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact of_prime_order 1901 1 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact border_prime_power 1907 1 478 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 479 1 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact thirteen_quartic 37 1 (by decide) (by decide) (by decide)
  · exact half_prime_power 967 1 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact half_prime_power 971 1 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 487 1 (provePrime489 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)

end Book.Bip
