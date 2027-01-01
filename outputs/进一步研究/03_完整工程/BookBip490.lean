import BookRamsey
import BookBip490Data
import BookBip472
import BookQuarticPair

/-! ## Bip490Orth -/

/-!
# Local orthogonality and packet multiplicities
-/
namespace Book.Bip490
open BipPacketForm
set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

private def Ortho (a : Fin 3) (c : Fin 31) := ∀ e (u v : Axis), u.val < width (d.mode a c) →
    v.val < width (d.mode a e) →
    BipGrid.gram (d.size a) (d.mask a) (d.word a c u) (d.word a e v) =
      if c=e ∧ u=v then (d.size a : ℤ) else 0

theorem orthogonal : ∀ a c, Ortho a c := by
  intro a
  fin_cases a <;> unfold Ortho <;> decide +kernel

private def Counts (i : Fin 47) := ∀ c, d.weight (d.typ i) c =
  total (fun j => if d.select i j = c then (d.height j : ℤ) else 0)

private def CountsBatch (k : ℕ) := ∀ i : Fin (47), k ≤ i.val → i.val < k + 4 → Counts i

private theorem counts0 : CountsBatch 0 := by unfold CountsBatch Counts; decide +kernel
private theorem counts4 : CountsBatch 4 := by unfold CountsBatch Counts; decide +kernel
private theorem counts8 : CountsBatch 8 := by unfold CountsBatch Counts; decide +kernel
private theorem counts12 : CountsBatch 12 := by unfold CountsBatch Counts; decide +kernel
private theorem counts16 : CountsBatch 16 := by unfold CountsBatch Counts; decide +kernel
private theorem counts20 : CountsBatch 20 := by unfold CountsBatch Counts; decide +kernel
private theorem counts24 : CountsBatch 24 := by unfold CountsBatch Counts; decide +kernel
private theorem counts28 : CountsBatch 28 := by unfold CountsBatch Counts; decide +kernel
private theorem counts32 : CountsBatch 32 := by unfold CountsBatch Counts; decide +kernel
private theorem counts36 : CountsBatch 36 := by unfold CountsBatch Counts; decide +kernel
private theorem counts40 : CountsBatch 40 := by unfold CountsBatch Counts; decide +kernel
private theorem counts44 : CountsBatch 44 := by unfold CountsBatch Counts; decide +kernel
private theorem countsAll : ∀ i : Fin (47), Counts i := by
  intro i
  by_cases h0 : i.val < 4
  · exact counts0 i (by omega) h0
  by_cases h4 : i.val < 8
  · exact counts4 i (by omega) h4
  by_cases h8 : i.val < 12
  · exact counts8 i (by omega) h8
  by_cases h12 : i.val < 16
  · exact counts12 i (by omega) h12
  by_cases h16 : i.val < 20
  · exact counts16 i (by omega) h16
  by_cases h20 : i.val < 24
  · exact counts20 i (by omega) h20
  by_cases h24 : i.val < 28
  · exact counts24 i (by omega) h24
  by_cases h28 : i.val < 32
  · exact counts28 i (by omega) h28
  by_cases h32 : i.val < 36
  · exact counts32 i (by omega) h32
  by_cases h36 : i.val < 40
  · exact counts36 i (by omega) h36
  by_cases h40 : i.val < 44
  · exact counts40 i (by omega) h40
  exact counts44 i (by omega) (by omega)

theorem multiplicities : ∀ i c, d.weight (d.typ i) c =
    total (fun j => if d.select i j = c then (d.height j : ℤ) else 0) := countsAll

end Book.Bip490

/-! ## Bip490Pair -/

/-!
# Cancellation between different groups
-/
namespace Book.Bip490
open BipPacketForm
set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

private def PairBatch (k : ℕ) := ∀ i : Fin (47), k ≤ i.val → i.val < k + 4 → d.Counterpart i

private theorem pair0 : PairBatch 0 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair4 : PairBatch 4 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair8 : PairBatch 8 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair12 : PairBatch 12 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair16 : PairBatch 16 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair20 : PairBatch 20 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair24 : PairBatch 24 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair28 : PairBatch 28 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair32 : PairBatch 32 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair36 : PairBatch 36 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair40 : PairBatch 40 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pair44 : PairBatch 44 := by unfold PairBatch Table.Counterpart Table.Opposite; decide +kernel
private theorem pairAll : ∀ i : Fin (47), d.Counterpart i := by
  intro i
  by_cases h0 : i.val < 4
  · exact pair0 i (by omega) h0
  by_cases h4 : i.val < 8
  · exact pair4 i (by omega) h4
  by_cases h8 : i.val < 12
  · exact pair8 i (by omega) h8
  by_cases h12 : i.val < 16
  · exact pair12 i (by omega) h12
  by_cases h16 : i.val < 20
  · exact pair16 i (by omega) h16
  by_cases h20 : i.val < 24
  · exact pair20 i (by omega) h20
  by_cases h24 : i.val < 28
  · exact pair24 i (by omega) h24
  by_cases h28 : i.val < 32
  · exact pair28 i (by omega) h28
  by_cases h32 : i.val < 36
  · exact pair32 i (by omega) h32
  by_cases h36 : i.val < 40
  · exact pair36 i (by omega) h36
  by_cases h40 : i.val < 44
  · exact pair40 i (by omega) h40
  exact pair44 i (by omega) (by omega)

theorem matched : ∀ i, d.Counterpart i := pairAll

end Book.Bip490

/-! ## Bip490 -/

/-!
# The exact bipartite and ordinary Ramsey numbers at 490
-/
namespace Book.Bip490
open BipPacketForm
set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

private def Within0_Batch (k : ℕ) := ∀ i : Fin (d.size 0), k ≤ i.val → i.val < k + 4 → d.Local 0 i

private theorem within0_0 : Within0_Batch 0 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_4 : Within0_Batch 4 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_8 : Within0_Batch 8 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_12 : Within0_Batch 12 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_16 : Within0_Batch 16 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_20 : Within0_Batch 20 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_24 : Within0_Batch 24 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_28 : Within0_Batch 28 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_32 : Within0_Batch 32 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_36 : Within0_Batch 36 := by unfold Within0_Batch Table.Local; decide +kernel
private theorem within0_All : ∀ i : Fin (d.size 0), d.Local 0 i := by
  intro i
  by_cases h0 : i.val < 4
  · exact within0_0 i (by omega) h0
  by_cases h4 : i.val < 8
  · exact within0_4 i (by omega) h4
  by_cases h8 : i.val < 12
  · exact within0_8 i (by omega) h8
  by_cases h12 : i.val < 16
  · exact within0_12 i (by omega) h12
  by_cases h16 : i.val < 20
  · exact within0_16 i (by omega) h16
  by_cases h20 : i.val < 24
  · exact within0_20 i (by omega) h20
  by_cases h24 : i.val < 28
  · exact within0_24 i (by omega) h24
  by_cases h28 : i.val < 32
  · exact within0_28 i (by omega) h28
  by_cases h32 : i.val < 36
  · exact within0_32 i (by omega) h32
  exact within0_36 i (by omega) i.isLt

private def Within1_Batch (k : ℕ) := ∀ i : Fin (d.size 1), k ≤ i.val → i.val < k + 4 → d.Local 1 i

private theorem within1_0 : Within1_Batch 0 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_4 : Within1_Batch 4 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_8 : Within1_Batch 8 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_12 : Within1_Batch 12 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_16 : Within1_Batch 16 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_20 : Within1_Batch 20 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_24 : Within1_Batch 24 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_28 : Within1_Batch 28 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_32 : Within1_Batch 32 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_36 : Within1_Batch 36 := by unfold Within1_Batch Table.Local; decide +kernel
private theorem within1_All : ∀ i : Fin (d.size 1), d.Local 1 i := by
  intro i
  by_cases h0 : i.val < 4
  · exact within1_0 i (by omega) h0
  by_cases h4 : i.val < 8
  · exact within1_4 i (by omega) h4
  by_cases h8 : i.val < 12
  · exact within1_8 i (by omega) h8
  by_cases h12 : i.val < 16
  · exact within1_12 i (by omega) h12
  by_cases h16 : i.val < 20
  · exact within1_16 i (by omega) h16
  by_cases h20 : i.val < 24
  · exact within1_20 i (by omega) h20
  by_cases h24 : i.val < 28
  · exact within1_24 i (by omega) h24
  by_cases h28 : i.val < 32
  · exact within1_28 i (by omega) h28
  by_cases h32 : i.val < 36
  · exact within1_32 i (by omega) h32
  exact within1_36 i (by omega) i.isLt

private def Within2_Batch (k : ℕ) := ∀ i : Fin (d.size 2), k ≤ i.val → i.val < k + 4 → d.Local 2 i

private theorem within2_0 : Within2_Batch 0 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_4 : Within2_Batch 4 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_8 : Within2_Batch 8 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_12 : Within2_Batch 12 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_16 : Within2_Batch 16 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_20 : Within2_Batch 20 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_24 : Within2_Batch 24 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_28 : Within2_Batch 28 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_32 : Within2_Batch 32 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_36 : Within2_Batch 36 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_40 : Within2_Batch 40 := by unfold Within2_Batch Table.Local; decide +kernel
private theorem within2_All : ∀ i : Fin (d.size 2), d.Local 2 i := by
  intro i
  by_cases h0 : i.val < 4
  · exact within2_0 i (by omega) h0
  by_cases h4 : i.val < 8
  · exact within2_4 i (by omega) h4
  by_cases h8 : i.val < 12
  · exact within2_8 i (by omega) h8
  by_cases h12 : i.val < 16
  · exact within2_12 i (by omega) h12
  by_cases h16 : i.val < 20
  · exact within2_16 i (by omega) h16
  by_cases h20 : i.val < 24
  · exact within2_20 i (by omega) h20
  by_cases h24 : i.val < 28
  · exact within2_24 i (by omega) h24
  by_cases h28 : i.val < 32
  · exact within2_28 i (by omega) h28
  by_cases h32 : i.val < 36
  · exact within2_32 i (by omega) h32
  by_cases h36 : i.val < 40
  · exact within2_36 i (by omega) h36
  exact within2_40 i (by omega) i.isLt

theorem bounds : ∀ a x, d.Local a x := by
  intro a
  fin_cases a
  · exact within0_All
  · exact within1_All
  · exact within2_All

theorem verify : d.Verified :=
  ⟨masks, legal, entries, balance, orthogonal, joins, signs, symmetric, multiplicities,
    matched, bounds⟩

theorem witness : KLift.Witness 489 := verify.witnessGrid size

end Book.Bip490

theorem Book.Bip.value_490 : Book.Bip.IsRamsey 490 1957 :=
  Book.Bip490.witness.bip (by decide)

theorem Book.KTwo.value_490 : Book.KTwo.IsRamsey 490 1957 :=
  Book.Bip490.witness.nonsquare (by decide)
    (Book.KTwo.not_two_squares (p:=19) (by decide) (by decide) (by decide) (by decide))

/-! ## BipComplete537 -/

/-!
# A continuous interval of exact values up to 537
-/
namespace Book.Bip

private theorem provePrime537 (p : ℕ) (h : 2 ≤ p) (cap : Nat.sqrt p < 47)
    (s : ∀ j : Fin 47, 2 ≤ j.val → ¬ j.val ∣ p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h,?_⟩
  exact fun j a b => s ⟨j,lt_of_le_of_lt b cap⟩ a

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem through_537 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 537) : IsRamsey n (4*n-3) := by
  by_cases e : n ≤ 489
  · exact through_489 n lo e
  by_cases o : n%2 = 1
  · exact odd_through_5545 n lo (by omega) o
  have a : 245 ≤ n/2 := by omega
  have b : n/2 ≤ 268 := by omega
  rw [show n = 2*(n/2) by omega]
  interval_cases n/2
  · exact value_490
  · exact all_prime_power 491 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact of_prime_order 1973 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact half_prime_power 991 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact border_prime_power 1987 1 498 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 499 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact border_prime_power 2003 1 502 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 503 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact five_quartic 101 1 (by decide) (by decide) (by decide)
  · exact of_prime_order 2029 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 509 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact twice_skew_prime_power 127 1 2 (by decide) (by decide) (by decide)
  · exact of_prime_order 2053 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact half_prime_power 1031 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact of_prime_order 2069 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact half_prime_power 1039 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact all_prime_power 521 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact all_prime_power 523 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact half_prime_power 1051 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact twice_power_plus_two 263 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide)
  · exact all_prime_power 23 2 (by decide) (by decide)
  · exact half_prime_power 1063 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact border_prime_power 2131 1 534 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)
  · exact of_prime_order 2141 1 (provePrime537 _ (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) (by decide)

end Book.Bip
