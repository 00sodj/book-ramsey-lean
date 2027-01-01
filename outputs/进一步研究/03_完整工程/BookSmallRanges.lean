import BookRamsey
import BookRanges
import BookBipartite
import BookOrdinary
import BookTiles
import BookTwins
import BookAdjacent
import BookMarked

/-! ## Synopsis81 -/

/-!
# Summary up to 81

Keep the ordinary and bipartite host graphs explicit. The hypothesis
excluding seven parameters is used only in the ordinary problem.
-/
namespace Book

theorem gap_two_through_71 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 71) :
    IsBookRamsey (n-2) n (if n = 6 then 22 else 4*n-3) := by
  by_cases h : n ≤ 69
  · exact gap_two_through_69 n lo h
  rw [ite_eq_right (show n ≠ 6 by omega)]
  by_cases k : n = 70
  · subst n
    exact value_68_70
  exact gap_two_odd_through_321 n lo (by omega) (Nat.odd_iff.mpr (by omega))

theorem gap_two_cases_81 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 81) (a : n ≠ 72) (b : n ≠ 78) :
    IsBookRamsey (n-2) n (if n = 6 then 22 else 4*n-3) := by
  by_cases h : n ≤ 71
  · exact gap_two_through_71 n lo h
  rw [ite_eq_right (show n ≠ 6 by omega)]
  by_cases p : n = 74
  · subst n
    exact value_72_74
  by_cases q : n = 76
  · subst n
    exact value_74_76
  by_cases r : n = 80
  · subst n
    exact value_78_80
  exact gap_two_odd_through_321 n lo (by omega) (Nat.odd_iff.mpr (by omega))

theorem simultaneous_81 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 81) :
    Bip.IsRamsey n (4*n-3) ∧
    (n ≠ 72 → n ≠ 78 → IsBookRamsey (n-2) n (if n = 6 then 22 else 4*n-3)) ∧
    (KTwo.IsRamsey n (4*n-3) ∨ KTwo.IsRamsey n (4*n-2)) ∧
    (n ∉ KTwo.undecided81 →
      (KTwo.IsRamsey n (4*n-2) ↔ ∃ x y : ℕ, 4*n-3 = x^2+y^2)) := by
  refine ⟨Bip.through_217 n (by omega) (by omega), gap_two_cases_81 n lo hi,
    KTwo.endpoints_through_81 n (by omega) hi, ?_⟩
  intro h
  rcases KTwo.classified81 n (by omega) hi h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨fun _ => a, fun _ => b⟩
  · exact ⟨fun u => False.elim (u.2 _ (by omega) b.1), fun t => False.elim (a t)⟩

end Book

/-! ## Odd405 -/

namespace Book

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem gap_two_odd_through_405 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 405) (ho : Odd n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  by_cases sm : n ≤ 321
  · exact gap_two_odd_through_321 n lo sm ho
  obtain ⟨k,hk⟩ := ho
  have a : 161 ≤ k := by omega
  have b : k ≤ 202 := by omega
  subst n
  interval_cases k
  · exact value_321_323
  · exact sixteen_prime_power 3 4 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 163 1 (by decide) (by decide) ⟨81,rfl⟩
  · exact skew_prime_power 163 1 (by decide) (by decide) (by decide)
  · exact szekeres 331 1 (by decide) (by decide) (by decide)
  · exact value_331_333
  · exact double_odd_prime_power 167 1 (by decide) (by decide) ⟨83,rfl⟩
  · exact skew_prime_power 167 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 337 1 (by decide) (by decide) ⟨168,rfl⟩
  · exact Board.tile_prime_power Board.available4 13 2 (by decide) (by decide) (by decide) (n := 341) (by decide) (by decide) (by decide)
  · exact szekeres 7 3 (by decide) (by decide) (by decide)
  · exact odd_prime_power 7 3 (by decide) (by decide) ⟨171,rfl⟩
  · exact szekeres 347 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 347 1 (by decide) (by decide) ⟨173,rfl⟩
  · exact odd_prime_power 349 1 (by decide) (by decide) ⟨174,rfl⟩
  · exact amicable_skew 43 1 2 (by decide) (by decide) (by decide)
  · exact odd_prime_power 353 1 (by decide) (by decide) ⟨176,rfl⟩
  · exact sixteen_prime_power 89 1 (by decide) (by decide) (by decide)
  · exact szekeres 359 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 359 1 (by decide) (by decide) ⟨179,rfl⟩
  · exact odd_prime_power 19 2 (by decide) (by decide) ⟨180,rfl⟩
  · exact Board.tile_prime_power Board.available4 181 1 (by decide) (by decide) (by decide) (n := 365) (by decide) (by decide) (by decide)
  · exact szekeres 367 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 367 1 (by decide) (by decide) ⟨183,rfl⟩
  · exact value_369_371
  · exact Board.tile_prime_power Board.available12 61 1 (by decide) (by decide) (by decide) (n := 373) (by decide) (by decide) (by decide)
  · exact odd_prime_power 373 1 (by decide) (by decide) ⟨186,rfl⟩
  · exact value_375_377
  · exact szekeres 379 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 379 1 (by decide) (by decide) ⟨189,rfl⟩
  · exact szekeres 383 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 383 1 (by decide) (by decide) ⟨191,rfl⟩
  · exact double_odd_prime_power 193 1 (by decide) (by decide) ⟨96,rfl⟩
  · exact sixteen_prime_power 97 1 (by decide) (by decide) (by decide)
  · exact value_389_391
  · exact Board.tile_prime_power Board.available8 97 1 (by decide) (by decide) (by decide) (n := 393) (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 197 1 (by decide) (by decide) ⟨98,rfl⟩
  · exact Board.tile_prime_power Board.available4 197 1 (by decide) (by decide) (by decide) (n := 397) (by decide) (by decide) (by decide)
  · exact odd_prime_power 397 1 (by decide) (by decide) ⟨198,rfl⟩
  · exact skew_prime_power 199 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 401 1 (by decide) (by decide) ⟨200,rfl⟩
  · exact sixteen_prime_power 101 1 (by decide) (by decide) (by decide)

end Book
