import BookRamsey
import BookPaleyRange
import BookTileDouble
import BookGraph405

/-! ## EvenTileResidue -/

/-!
# An infinite subfamily with arithmetic restrictions on the auxiliary orders

At n = (67^(84k+1)+1)/2 neither n−1 nor 4n−3 is a sum of two squares.
None of n−1, 4n−3, 4n−1 is a prime power. Both statements follow from
fixed residue classes. The exact book value comes from the order 2n−1.
-/

namespace Book.EvenTilePaley
set_option maxRecDepth 18000
set_option maxHeartbeats 850000

private theorem mod_sq (m : ℕ) (pos : 0 < m)
    (check : ∀ x y : Fin m, (x.val^2+y.val^2)%m = 0 → x.val = 0 ∧ y.val = 0)
    (a b : ℕ) (h : (a^2+b^2)%m = 0) : (a^2+b^2)%(m*m) = 0 := by
  have r : ((a%m)^2+(b%m)^2)%m=0 := by
    rw [Nat.add_mod] at h ⊢
    rwa [Nat.pow_mod a,Nat.pow_mod b] at h
  have w := check ⟨a%m,Nat.mod_lt _ pos⟩ ⟨b%m,Nat.mod_lt _ pos⟩ r
  obtain ⟨x,hx⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show a%m=0 from w.1)
  obtain ⟨y,hy⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show b%m=0 from w.2)
  exact Nat.dvd_iff_mod_eq_zero.mp ⟨x^2+y^2,by rw [hx,hy];ring⟩

private theorem nonsquares {n : ℕ} (s : (n-1)%9=6) (t : (4*n-3)%49=35)
    (a b : ℕ) : n-1 ≠ a^2+b^2 ∧ 4*n-3 ≠ a^2+b^2 := by
  constructor
  · intro e
    rw [e] at s
    have h : (a^2+b^2)%3=0 := by rw [← Nat.mod_mod_of_dvd _ (show 3 ∣ 9 by decide),s]
    have w := mod_sq 3 (by decide) (by decide +kernel) a b h
    exact absurd (w.symm.trans s) (by decide)
  · intro e
    rw [e] at t
    have h : (a^2+b^2)%7=0 := by rw [← Nat.mod_mod_of_dvd _ (show 7 ∣ 49 by decide),t]
    have w := mod_sq 7 (by decide) (by decide +kernel) a b h
    exact absurd (w.symm.trans t) (by decide)

private theorem two_primes {d p e : ℕ} (hd : d.Prime) (hp : p.Prime)
    (r : (p^e)%d=0) : d = p :=
  ((Nat.dvd_prime hp).mp (hd.dvd_of_dvd_pow
    (Nat.dvd_iff_mod_eq_zero.mpr r))).resolve_left hd.ne_one

private theorem nonpowers {n : ℕ} (s : (n-1)%9=6) (t : (4*n-3)%49=35)
    (u : (4*n-1)%15=0) (p e : ℕ) (hp : p.Prime) :
    n-1 ≠ p^e ∧ 4*n-3 ≠ p^e ∧ 4*n-1 ≠ p^e := by
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [z] at s
    have eq := two_primes (d := 3) (e := e) (by decide) hp
      (by rw [← Nat.mod_mod_of_dvd _ (show 3 ∣ 9 by decide),s])
    rw [← eq] at s
    match e with
    | 0 | 1 => contradiction
    | k+2 =>
      rw [pow_add,Nat.mul_mod] at s
      norm_num at s
  · intro z
    rw [z] at t
    have eq := two_primes (d := 7) (e := e) (by decide) hp
      (by rw [← Nat.mod_mod_of_dvd _ (show 7 ∣ 49 by decide),t])
    rw [← eq] at t
    match e with
    | 0 | 1 => contradiction
    | k+2 =>
      rw [pow_add,Nat.mul_mod] at t
      norm_num at t
  · intro z
    rw [z] at u
    have v := two_primes (d := 3) (e := e) (by decide) hp
      (by rw [← Nat.mod_mod_of_dvd _ (show 3 ∣ 15 by decide),u])
    have w := two_primes (d := 5) (e := e) (by decide) hp
      (by rw [← Nat.mod_mod_of_dvd _ (show 5 ∣ 15 by decide),u])
    exact absurd (v.trans w.symm) (by decide)

private theorem residues (n r j : ℕ) (eq : 67 + 4410*j = r) (hn : n=(r+1)/2) :
    (n-1)%9=6 ∧ (4*n-3)%49=35 ∧ (4*n-1)%15=0 := by
  have ne : n=34+2205*j := by omega
  clear eq hn
  refine ⟨?_,?_,?_⟩
  · rw [show n-1=33+2205*j by omega,Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [show 4*n-3=133+8820*j by omega,Nat.add_mod,Nat.mul_mod]
    norm_num
  · rw [show 4*n-1=135+8820*j by omega,Nat.add_mod,Nat.mul_mod]
    norm_num

theorem restricted_family (k : ℕ) :
    let n := (67^(84*k+1)+1)/2
    k < n ∧ n%4=2 ∧
    (∀ a b : ℕ, n-1 ≠ a^2+b^2 ∧ 4*n-3 ≠ a^2+b^2) ∧
    (∀ p e : ℕ, p.Prime → n-1 ≠ p^e ∧ 4*n-3 ≠ p^e ∧ 4*n-1 ≠ p^e) ∧
    IsBookRamsey (n-1) n (4*n-1) := by
  have small : k ≤ 42*k := by omega
  let n := (67^(84*k+1)+1)/2
  have res := odd_powers 67 (42*k) (by decide) (by decide)
  rw [show 2*(42*k)+1=84*k+1 by omega] at res
  have q : 67^(84*k+1)%4410=67 := by
    rw [pow_add,pow_mul,pow_one,Nat.mul_mod,Nat.pow_mod (67^84),
      show (67:ℕ)^84%4410=1 by decide,one_pow]
    decide
  let j := 67^(84*k+1)/4410
  have eq : 67 + 4410*j = 67^(84*k+1) := by
    have h := Nat.mod_add_div (67^(84*k+1)) 4410
    rwa [q] at h
  obtain ⟨s,t,u⟩ := residues n _ j eq rfl
  exact ⟨lt_of_le_of_lt small res.1,res.2.1,nonsquares s t,nonpowers s t u,res.2.2⟩

theorem restricted_unbounded (B : ℕ) :
    ∃ n : ℕ, B < n ∧ n%4=2 ∧
    (∀ a b : ℕ, n-1 ≠ a^2+b^2 ∧ 4*n-3 ≠ a^2+b^2) ∧
    (∀ p e : ℕ, p.Prime → n-1 ≠ p^e ∧ 4*n-3 ≠ p^e ∧ 4*n-1 ≠ p^e) ∧
    IsBookRamsey (n-1) n (4*n-1) :=
  ⟨_,restricted_family B⟩

end Book.EvenTilePaley

/-! ## EvenTileBeyond -/

/-!
# The residue class 2 modulo 4 through 414

This extends the first 50 cases. The list just records the 12 positions
omitted from this particular argument. No claim of impossibility is made
for any omitted position.
-/

namespace Book.EvenTileRange
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem at_206 : IsBookRamsey 205 206 823 :=
  Kiyasu.prime_power_double GoodBlocks.checked52 101 1 (by decide) (by decide)
    (by decide) (by decide)

theorem at_226 : IsBookRamsey 225 226 903 := by
  obtain ⟨X,fX,H,size,conf⟩ := MarkedHadamard.ConferenceOrder.from_skew (s := 15)
    (Amicable.available_dyadic 4)
  exact adjacent_of_conference (n := 226) conf (by rw [size])

theorem at_254 : IsBookRamsey 253 254 1015 :=
  Kiyasu.amicable_double (Amicable.available_dyadic 6) 5 3 (by decide)
    (by decide) (by decide) (by decide)

theorem at_366 : IsBookRamsey 365 366 1463 :=
  Kiyasu.prime_power_double GoodBlocks.checked92 181 1 (by decide) (by decide)
    (by decide) (by decide)

def omitted : Finset ℕ := {202,214,218,238,266,298,306,334,358,378,382,386}

private theorem next_block (k : ℕ) (hi : k ≤ 53) :
    4*k+202 ∈ omitted ∨ IsBookRamsey (4*k+202-1) (4*k+202) (4*(4*k+202)-1) := by
  interval_cases k
  · exact Or.inl (by decide)
  · exact Or.inr (at_206)
  · exact Or.inr (EvenTilePaley.prime_power (n := 210) 419 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (EvenTilePaley.prime_power (n := 222) 443 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (at_226)
  · exact Or.inr (SmallAdjacent.large_field (n := 230) 229 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 234) 233 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (SmallAdjacent.large_field (n := 242) 241 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 246) 491 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 250) 499 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (at_254)
  · exact Or.inr (SmallAdjacent.large_field (n := 258) 257 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 262) 523 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (SmallAdjacent.large_field (n := 270) 269 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 274) 547 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 278) 277 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 282) 281 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 286) 571 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 290) 17 2 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 294) 293 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (value_301_302)
  · exact Or.inl (by decide)
  · exact Or.inr (EvenTilePaley.prime_power (n := 310) 619 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 314) 313 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 318) 317 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 322) 643 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (value_325_326)
  · exact Or.inr (EvenTilePaley.prime_power (n := 330) 659 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (SmallAdjacent.large_field (n := 338) 337 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 342) 683 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 346) 691 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 350) 349 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 354) 353 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (SmallAdjacent.large_field (n := 362) 19 2 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (at_366)
  · exact Or.inr (EvenTilePaley.prime_power (n := 370) 739 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 374) 373 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (SmallAdjacent.large_field (n := 390) 389 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 394) 787 1 (by decide)
      (by decide) (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 398) 397 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (SmallAdjacent.large_field (n := 402) 401 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (value_405_406)
  · exact Or.inr (SmallAdjacent.large_field (n := 410) 409 1 (by decide) (by decide)
      (by decide) (by decide))
  · exact Or.inr (EvenTilePaley.prime_power (n := 414) 827 1 (by decide)
      (by decide) (by decide) (by decide))

theorem through_414 (n : ℕ) (res : n%4=2) (hi : n ≤ 414) (ok : n ∉ omitted) :
    IsBookRamsey (n-1) n (4*n-1) := by
  by_cases sm : n ≤ 198
  · exact through_198 n res sm
  have e := next_block ((n-202)/4) (by omega)
  rw [show 4*((n-202)/4)+202=n by omega] at e
  exact e.resolve_left ok

def covered := (Finset.range 104).filter fun k => 4*k+2 ∉ omitted

theorem count : covered.card = 92 := by unfold covered omitted; decide +kernel

theorem all_covered (k : ℕ) (hk : k ∈ covered) :
    IsBookRamsey (4*k+1) (4*k+2) (16*k+7) := by
  obtain ⟨r,h⟩ := Finset.mem_filter.mp hk
  have hi := Finset.mem_range.mp r
  have z := through_414 (4*k+2) (by omega) (by omega) h
  rwa [show 4*k+2-1 = 4*k+1 by omega,show 4*(4*k+2)-1=16*k+7 by omega] at z

end Book.EvenTileRange
