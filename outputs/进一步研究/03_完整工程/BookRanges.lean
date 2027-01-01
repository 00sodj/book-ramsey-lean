import BookRamsey
import BookTwins
import Mathlib.Tactic.FinCases

/-! ## KTwist64 -/

/-!
# Partial reflection on the elementary abelian group of order nine

The index is x₀ + 3 x₁ + 9 (y + 7 t). The two coordinates modulo 3
are added separately. Reflection negates only the coordinate modulo 7.
The kernel checks the symmetries, sums, diagonal and all 125 nonzero shifts.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private def twistIndex64 (x : (Fin 3 × Fin 3) × Fin 7 × Fin 2) : ℕ :=
  x.1.1.val + 3 * x.1.2.val + 9 * (x.2.1.val + 7 * x.2.2.val)

theorem value_62_64 : IsBookRamsey 62 64 253 :=
  KTwist.gap_index KTwist.reflect 64 twistIndex64
    0x3f24e883b94f5f8b922bca0d87e09c06
    0x23c26793c84d1e65695364321a6f4a7e
    (by decide +kernel) (by decide +kernel)
    (by simp [Fintype.card_prod]) (by decide) (by decide)

end Book

/-! ## First67 -/

namespace Book

/-- On 252 vertices use the reflected construction on F₃² × Z₇ × Z₂.
For the complete bipartite targets use the eight-layer construction over F₃₁. -/
theorem triple_64 :
    IsBookRamsey 62 64 253 ∧ KTwo.IsRamsey 64 253 ∧ Bip.IsRamsey 64 253 :=
  ⟨value_62_64, (KTwo.powers_thirty_one 0).2⟩

theorem gap_two_through_67 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 67) :
    IsBookRamsey (n-2) n (if n = 6 then 22 else 4*n-3) := by
  by_cases h : n ≤ 63
  · exact gap_two_through_63 n lo h
  rw [ite_eq_right (show n ≠ 6 by omega)]
  by_cases h₁ : n=64
  · subst n
    exact value_62_64
  by_cases h₂ : n=66
  · subst n
    exact value_64_66
  exact gap_two_odd_through_267 n lo (by omega) (Nat.odd_iff.mpr (by omega))

theorem gap_two_interval_67 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 67) (hne : n ≠ 6) :
    IsBookRamsey (n-2) n (4*n-3) := by
  simpa only [hne, ↓reduceIte] using gap_two_through_67 n lo hi

end Book

/-! ## KTwist68 -/

/-!
# Two words for 68

The position of (x, 0, t) is x + 67 t. The order-three multiplier
preserving these words helped find them. The verification tests all
nonzero shifts directly, without assuming any multiplier symmetry.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_66_68 : IsBookRamsey 66 68 269 :=
  KTwist.gap_product 68 67 1
    0x36afd82333106fd5b54b08b0f9f0d10d2a
    0x18b6adf92d95819e72ba247ab3b81c830a
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-! ## KTwist70 -/

/-!
# Two words for 70

The bit position of (x, y, t) is x + 23 (y + 3 t). Reflection
negates only y. All 137 nonzero shifts are verified directly.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_68_70 : IsBookRamsey 68 70 277 :=
  KTwist.gap_product 70 23 3
    0x2a15031a58d99b667a79e5923f1254ff2a
    0x33f5c167eb82240cfc790b94f2172d11c53
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-! ## KTwist74 -/

/-!
# Two words for 74

The bit position of (x, 0, t) is x + 73 t. An order-3 multiplier
helped find the two words. All 145 nonzero shifts are verified directly.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_72_74 : IsBookRamsey 72 74 293 :=
  KTwist.gap_product 74 73 1
    0x21fbac329094c35df84d49ba27586b91764ac
    0x27621b0fde74722e63c510923e086e978edca
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-! ## KTwist76 -/

/-!
# Partial reflection on a group of order 150

Use x₀ + 5 x₁ + 25 (y + 3 t), adding the coordinates modulo 5
separately. The order-three map (x₀,x₁) ↦ (−x₁,x₀−x₁) reduced the
search. The verification directly checks all 149 nonzero shifts.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private def twistIndex76 (x : (Fin 5 × Fin 5) × Fin 3 × Fin 2) : ℕ :=
  x.1.1.val + 5 * x.1.2.val + 25 * (x.2.1.val + 3 * x.2.2.val)

theorem value_74_76 : IsBookRamsey 74 76 301 :=
  KTwist.gap_index KTwist.reflect 76 twistIndex76
    0x22928fd536173564f46badae008fea19b80af2
    0x18cf0a0c6785f3b6934325abe192d5ee3f909
    (by decide +kernel) (by decide +kernel)
    (by simp [Fintype.card_prod]) (by decide) (by decide)

end Book

/-! ## KTwist80 -/

/-!
# Two words for 80

The bit position of (x, 0, t) is x + 79 t. An order-3 multiplier
helped find the two words. All 157 nonzero shifts are verified directly.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_78_80 : IsBookRamsey 78 80 317 :=
  KTwist.gap_product 80 79 1
    0xdd3bd325a16932f72ec572a39880ff0119c54ea
    0x1707052df785d33fe5a239244ac1c4d2908e74fe
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-! ## KTwist92 -/

/-!
# Two words for 92

The bit position of (x, y, t) is x + 13 (y + 7 t). Reflection
negates only y. All 181 nonzero shifts are verified directly.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_90_92 : IsBookRamsey 90 92 365 :=
  KTwist.gap_product 92 13 7
    0x2bd6f3d402eb5c2420c1fff0fc324c738666532b42d61a
    0x11d43ac5a32d187588eaa3a20fe59a7633b1cb3507eb8a
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-! ## KTwist94 -/

/-!
# Two words for 94

The bit position of (x, y, t) is x + 31 (y + 3 t). Reflection
negates only y. All 185 nonzero shifts are verified directly.
-/

namespace Book
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem value_92_94 : IsBookRamsey 92 94 373 :=
  KTwist.gap_product 94 31 3
    0x2b02d03590c7e309de7039edd8b6d1b94fd2fca1915a898
    0x1d92ad91bb255b231795de5c431f8c20863f1845f15a8fa
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)

end Book

/-! ## Walsh377 -/

/-!
# Four signed cycles on 47 groups of size 32

The first fifteen Walsh vectors have weight one. They carry a negative
loop and the seven differences from 17 through 23. The last sixteen
vectors have weight two. For a = 1, 5, 9, 13 the cycle with potentials
(0,a,2a+3,a+1) carries the four consecutive differences starting at a.
Giving the closing edge a negative sign makes opposite rows orthogonal.
-/

namespace Book.WalshShift.Case377

abbrev L := Fin 31
abbrev V := Fin 32

def vector (i : L) (x : V) : ℤ :=
  let w : ℕ := 0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff0069699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff000069966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa
  if w.testBit (32*i.val + x.val) then -1 else 1

private def digit (w : ℕ) (z : ZMod 47) := (w >>> (8*z.val)) % 256

def idx (d : ZMod 47) : L :=
  ⟨digit 0x1012111114161515181a19191c1e1d1d020406080a0c0e0d0b09070503011c1e1b1b181a17171416131310120f0f00 d % 31, Nat.mod_lt _ (by decide)⟩

def sign (d : ZMod 47) : ℤ :=
  if (0x222200004445 : ℕ).testBit d.val then -1 else 1

def mate (d _e : ZMod 47) : ZMod 47 :=
  (digit 0x4032b2c080727280c0b2324100f1f201e1d1c1b1a19181716151413121122210d0e2625090a2a2905062e2d010200 d : ℕ)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def lo (t : Fin 8) (a : Fin 4) : L :=
  ⟨(4*t.val + a.val) % 31, Nat.mod_lt _ (by decide)⟩

private def hi (t : Fin 8) (a : Fin 4) : V :=
  ⟨4*t.val + a.val, by omega⟩

private def Orth (t : Fin 8) : Prop := ∀ a j, lo t a ≠ j →
  (∑ x, vector (lo t a) x * vector j x) = 0

private def Energy (t : Fin 8) : Prop := ∀ a y, hi t a ≠ y →
  (∑ d, vector (idx d) (hi t a) * vector (idx d) y) ≤ 0

private theorem o0 : Orth 0 := by unfold Orth; decide +kernel
private theorem o1 : Orth 1 := by unfold Orth; decide +kernel
private theorem o2 : Orth 2 := by unfold Orth; decide +kernel
private theorem o3 : Orth 3 := by unfold Orth; decide +kernel
private theorem o4 : Orth 4 := by unfold Orth; decide +kernel
private theorem o5 : Orth 5 := by unfold Orth; decide +kernel
private theorem o6 : Orth 6 := by unfold Orth; decide +kernel
private theorem o7 : Orth 7 := by unfold Orth; decide +kernel
private theorem e0 : Energy 0 := by unfold Energy; decide +kernel
private theorem e1 : Energy 1 := by unfold Energy; decide +kernel
private theorem e2 : Energy 2 := by unfold Energy; decide +kernel
private theorem e3 : Energy 3 := by unfold Energy; decide +kernel
private theorem e4 : Energy 4 := by unfold Energy; decide +kernel
private theorem e5 : Energy 5 := by unfold Energy; decide +kernel
private theorem e6 : Energy 6 := by unfold Energy; decide +kernel
private theorem e7 : Energy 7 := by unfold Energy; decide +kernel

private theorem orthogonal (i : L) : ∀ j, i ≠ j → (∑ x, vector i x * vector j x) = 0 := by
  have cover : ∀ j : L, ∃ t a, lo t a = j := by decide +kernel
  have h : ∀ t : Fin 8, Orth t := by
    intro t
    fin_cases t
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · exact o4
    · exact o5
    · exact o6
    · exact o7
  obtain ⟨t,a,eq⟩ := cover i
  subst i
  exact h t a

private theorem energy (i : V) : ∀ y, i ≠ y → (∑ d, vector (idx d) i * vector (idx d) y) ≤ 0 := by
  have cover : ∀ j : V, ∃ t a, hi t a = j := by decide +kernel
  have h : ∀ t : Fin 8, Energy t := by
    intro t
    fin_cases t
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
  obtain ⟨t,a,eq⟩ := cover i
  subst i
  exact h t a

theorem checked : Kit idx sign mate vector := by
  constructor
  · unfold Sign
    decide +kernel
  · decide +kernel
  · rfl
  · intro i x
    simp only [vector, Sign]
    split <;> simp
  · decide +kernel
  · exact orthogonal
  · exact energy
  · decide +kernel

end Book.WalshShift.Case377

namespace Book

theorem value_375_377 : IsBookRamsey 375 377 1505 :=
  WalshShift.Case377.checked.exact_value (n := 377) (by simp) (by decide) (by decide)

theorem KTwo.value_377 : KTwo.IsRamsey 377 1505 :=
  ⟨KTwo.nonsquare_upper 377 (by decide)
    (KTwo.not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide)),
    (WalshShift.Case377.checked.joint_lower (n := 377) (by simp)).2⟩

theorem Bip.value_377 : Bip.IsRamsey 377 1505 :=
  Bip.regular WalshShift.Case377.checked.valid WalshShift.Case377.checked.diag
    WalshShift.Case377.checked.rows WalshShift.Case377.checked.nonpos (by decide) (by simp)

theorem triple_377 :
    IsBookRamsey 375 377 1505 ∧ KTwo.IsRamsey 377 1505 ∧ Bip.IsRamsey 377 1505 :=
  ⟨value_375_377, KTwo.value_377, Bip.value_377⟩

end Book

/-! ## ExtendedRange -/

namespace Book

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem gap_two_odd_through_321 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 321) (ho : Odd n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  by_cases sm : n ≤ 267
  · exact gap_two_odd_through_267 n lo sm ho
  obtain ⟨k,hk⟩ := ho
  have a : 134 ≤ k := by omega
  have b : k ≤ 160 := by omega
  subst n
  interval_cases k
  · exact value_267_269
  · exact odd_prime_power 269 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 271 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 137 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 137 1 (by decide) (by decide) (by decide) (n := 277) (by decide) (by decide) (by decide)
  · exact odd_prime_power 277 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 139 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 281 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 283 1 (by decide) (by decide) (by decide)
  · exact value_285_287
  · exact amicable_skew 71 1 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 17 2 (by decide) (by decide) (by decide)
  · exact sixteen_prime_power 73 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 293 1 (by decide) (by decide) (by decide)
  · exact (Amicable.available_dyadic 2).power (by decide) 37 1 (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 149 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 149 1 (by decide) (by decide) (by decide) (n := 301) (by decide) (by decide) (by decide)
  · exact double_odd_prime_power 151 1 (by decide) (by decide) (by decide)
  · exact skew_prime_power 151 1 (by decide) (by decide) (by decide)
  · exact szekeres 307 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 307 1 (by decide) (by decide) (by decide)
  · exact szekeres 311 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 311 1 (by decide) (by decide) (by decide)
  · exact odd_prime_power 313 1 (by decide) (by decide) (by decide)
  · exact Board.tile_prime_power Board.available4 157 1 (by decide) (by decide) (by decide) (n := 317) (by decide) (by decide) (by decide)
  · exact odd_prime_power 317 1 (by decide) (by decide) (by decide)
  · exact odd_pair_prime_powers 31 1 5 1 (by decide) (by decide) ⟨15,rfl⟩ (by decide) (by decide) (by decide)

theorem gap_two_through_69 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 69) :
    IsBookRamsey (n-2) n (if n = 6 then 22 else 4*n-3) := by
  by_cases h : n ≤ 67
  · exact gap_two_through_67 n lo h
  rw [ite_eq_right (show n ≠ 6 by omega)]
  by_cases k : n = 68
  · subst n
    exact value_66_68
  exact gap_two_odd_through_321 n lo (by omega) (Nat.odd_iff.mpr (by omega))

theorem triple_76 :
    IsBookRamsey 74 76 301 ∧ KTwo.IsRamsey 76 301 ∧ Bip.IsRamsey 76 301 :=
  ⟨value_74_76, KTwo.value_76, KLift.seventyfive.bip (by decide)⟩

end Book
