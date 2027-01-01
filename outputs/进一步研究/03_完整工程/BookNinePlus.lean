import BookRamsey
import BookNine
import BookFactorFive

/-! ## LatinNineValues -/

/-!
# Exact values for two hosts

When q ≡ 3 modulo 4, q ≡ −1 modulo 7 and q ≢ 34 modulo 49,
the prime 7 divides 36q+1 once. Every prime matching these conditions
yields unbounded simultaneous examples through powers of exponent 14k+1.
-/

namespace Book
namespace LatinNine

theorem both (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3)
    (bad : ¬∃ a b : ℕ, 36*p^e+1 = a^2+b^2) :
    KTwo.IsRamsey (9*p^e+1) (36*p^e+1) ∧ Bip.IsRamsey (9*p^e+1) (36*p^e+1) :=
  ⟨KTwo.nine_prime_power p e hp he hq bad,Bip.nine_prime_power p e hp he hq⟩

theorem seven (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3)
    (r : p^e%7 = 6) (s : p^e%49 ≠ 34) :
    KTwo.IsRamsey (9*p^e+1) (36*p^e+1) ∧ Bip.IsRamsey (9*p^e+1) (36*p^e+1) := by
  exact both p e hp he hq
    (KTwo.not_two_squares (p := 7) (by decide) (by decide) (by omega) (by norm_num; omega))

private theorem cycle {p : ℕ} (r : p%7 = 6) : p^14%49 = 1 := by
  rw [Nat.pow_mod]
  rcases (show p%49=6 ∨ p%49=13 ∨ p%49=20 ∨ p%49=27 ∨
    p%49=34 ∨ p%49=41 ∨ p%49=48 by omega) with a|a|a|a|a|a|a <;> rw [a]

theorem powers (p k : ℕ) (hp : p.Prime) (hq : p%4 = 3)
    (r : p%7 = 6) (s : p%49 ≠ 34) :
    let q := p^(14*k+1)
    k < 9*q+1 ∧ KTwo.IsRamsey (9*q+1) (36*q+1) ∧ Bip.IsRamsey (9*q+1) (36*q+1) := by
  have gt : k < p^(14*k+1) := lt_of_le_of_lt (by omega : k ≤ 14*k+1)
    (Nat.lt_pow_self hp.one_lt)
  have a : p^(14*k+1)%4 = 3 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (p^14),Nat.pow_mod p,hq,
      show (3:ℕ)^14%4 = 1 by decide,one_pow]
    decide
  have b : p^(14*k+1)%49 = p%49 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,cycle r,one_pow,show 1%49=1 by decide,one_mul,Nat.mod_mod]
  exact ⟨by omega,seven p _ hp (by omega) a (by omega) (by omega)⟩

end LatinNine

set_option maxRecDepth 24000

theorem nine_powers_139 (k : ℕ) :
    let q := 139^(14*k+1)
    k < 9*q+1 ∧ KTwo.IsRamsey (9*q+1) (36*q+1) ∧ Bip.IsRamsey (9*q+1) (36*q+1) :=
  LatinNine.powers 139 k (by decide) (by decide) (by decide) (by decide)

theorem nine_604 : KTwo.IsRamsey 604 2413 ∧ Bip.IsRamsey 604 2413 :=
  LatinNine.both 67 1 (by decide) (by decide) (by decide)
    (KTwo.not_two_squares (p := 19) (by decide) (by decide) (by decide) (by decide))

theorem nine_1252 : KTwo.IsRamsey 1252 5005 ∧ Bip.IsRamsey 1252 5005 :=
  (nine_powers_139 0).2

theorem nine_1504 : KTwo.IsRamsey 1504 6013 ∧ Bip.IsRamsey 1504 6013 :=
  LatinNine.seven 167 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nine_1900 : KTwo.IsRamsey 1900 7597 ∧ Bip.IsRamsey 1900 7597 :=
  LatinNine.both 211 1 (by decide) (by decide) (by decide)
    (KTwo.not_two_squares (p := 71) (by decide) (by decide) (by decide) (by decide))

theorem nine_2008 : KTwo.IsRamsey 2008 8029 ∧ Bip.IsRamsey 2008 8029 :=
  LatinNine.seven 223 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nine_2044 : KTwo.IsRamsey 2044 8173 ∧ Bip.IsRamsey 2044 8173 :=
  LatinNine.both 227 1 (by decide) (by decide) (by decide)
    (KTwo.not_two_squares (p := 11) (by decide) (by decide) (by decide) (by decide))

theorem nine_2260 : KTwo.IsRamsey 2260 9037 ∧ Bip.IsRamsey 2260 9037 :=
  LatinNine.seven 251 1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nine_2440 : KTwo.IsRamsey 2440 9757 ∧ Bip.IsRamsey 2440 9757 :=
  LatinNine.both 271 1 (by decide) (by decide) (by decide)
    (KTwo.not_two_squares (p := 11) (by decide) (by decide) (by decide) (by decide))

end Book

/-! ## LatinNineSequence -/

/-!
# A simultaneous family outside several earlier formulas

Here q = 1019^(1320k+1). The key arithmetic obstruction uses the
possible residues of a divisor u of 9q. The surviving residues force a
short length in the Hadamard–Golay formula, and then reduction modulo
1019 gives a contradiction.
-/

namespace Book
namespace LatinNine

set_option maxRecDepth 32000
set_option maxHeartbeats 440000

private theorem p1019 : Nat.Prime 1019 := by decide +kernel

private theorem classify {u e : ℕ} (d : u ∣ 9*1019^e) :
    ∃ r j : ℕ, (r=1 ∨ r=3 ∨ r=9) ∧ r*1019^j = u := by
  obtain ⟨r,s,hr,hs,eq⟩ := Nat.dvd_mul.mp d
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow p1019).mp hs
  refine ⟨r,j,?_,eq⟩
  have lo : 0 < r := Nat.pos_of_dvd_of_pos hr (by decide)
  have hi : r ≤ 9 := Nat.le_of_dvd (by decide) hr
  interval_cases r <;> (first | decide | norm_num at hr)

private theorem div_cases {u e : ℕ} (d : u ∣ 9*1019^e) :
    u ≤ 9 ∨ 1019 ∣ u := by
  obtain ⟨r,j,h,rfl⟩ := classify d
  by_cases z : j = 0
  · left
    rw [z,pow_zero,mul_one]
    omega
  exact Or.inr (dvd_mul_of_dvd_right (dvd_pow_self 1019 z) r)

private theorem div_mod {u e : ℕ} (d : u ∣ 9*1019^e) :
    u%2040 = 1 ∨ u%2040 = 3 ∨ u%2040 = 9 ∨
    u%2040 = 1019 ∨ u%2040 = 1017 ∨ u%2040 = 1011 := by
  obtain ⟨r,j,h,rfl⟩ := classify d
  have c : 1019^j%2040 = 1 ∨ 1019^j%2040 = 1019 := by
    clear d
    induction j with
    | zero => left; decide
    | succ j ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with a|a <;> rw [a] <;> decide
  rw [Nat.mul_mod]
  rcases h with rfl|rfl|rfl <;> rcases c with a|a <;> rw [a] <;> decide

private theorem project {N u L : ℕ} (h : N = u*((2*u-1)*L+1)) (m : ℕ) :
    N%m = ((u%m) * ((((2*u-1)%m*(L%m))%m + 1%m)%m))%m := by
  rw [h,Nat.mul_mod u,Nat.add_mod ((2*u-1)*L),Nat.mul_mod (2*u-1)]

private theorem short {N u L : ℕ} (h : N = u*((2*u-1)*L+1)) (hL : ¬17 ∣ L)
    (r : N%22462440 = 9171)
    (d : u%2040 = 1 ∨ u%2040 = 3 ∨ u%2040 = 9 ∨
      u%2040 = 1019 ∨ u%2040 = 1017 ∨ u%2040 = 1011) :
    L%8 = 2 := by
  have a : u%8 = 1 := by
    rcases d with s|s|s|s|s|s
    · omega
    · have c := project h 5
      rw [show u%5=3 by omega,show (2*u-1)%5=0 by omega,zero_mul] at c
      omega
    · have c := project h 17
      rw [show u%17=9 by omega,show (2*u-1)%17=0 by omega,zero_mul] at c
      omega
    · have c := project h 3
      rw [show u%3=2 by omega,show (2*u-1)%3=0 by omega,zero_mul] at c
      omega
    · omega
    · have c := project h 17
      rw [show N%17=8 by omega,show u%17=8 by omega,show (2*u-1)%17=15 by omega] at c
      have lo : 1 ≤ L%17 := by omega
      have hi : L%17 ≤ 16 := by omega
      interval_cases e : L%17 <;> contradiction
  have c := project h 8
  rw [a,show (2*u-1)%8=1 by omega,one_mul,one_mul] at c
  omega

private theorem no_length {e : ℕ} (r : (9*1019^e)%22462440=9171) (u L : ℕ)
    (hL : ¬17 ∣ L) (small : ¬4 ∣ L → L ≤ 26) :
    9*1019^e+1 ≠ u*((2*u-1)*L+1)+1 := by
  intro eq
  have h := Nat.add_right_cancel eq
  have du : u ∣ 9*1019^e := ⟨_,h⟩
  have a := short h hL r (div_mod du)
  have b := small (by omega)
  have lo : 9171 ≤ 9*1019^e := r ▸ Nat.mod_le (9*1019^e) 22462440
  have pu : 1019 ∣ u := by
    rcases div_cases du with c|c
    · have x : u*((2*u-1)*L+1) ≤ 9*(17*26+1) := Nat.mul_le_mul c
        (Nat.add_le_add_right (Nat.mul_le_mul (by omega : 2*u-1 ≤ 17) b) 1)
      rw [h] at lo
      exact False.elim ((by decide : ¬9171 ≤ 9*(17*26+1)) (lo.trans x))
    exact c
  have dt : (2*u-1)*L+1 ∣ 9*1019^e := by
    rw [h]
    exact Nat.dvd_mul_left _ _
  have une : u ≠ 0 := by rintro rfl; simp at h
  have ul := Nat.le_of_dvd (Nat.pos_of_ne_zero une) pu
  have pt : 1019 ∣ (2*u-1)*L+1 := by
    rcases div_cases dt with c|c
    · have x := Nat.mul_le_mul (by omega : 1019 ≤ 2*u-1) (by omega : 2 ≤ L)
      exact False.elim ((by decide : ¬1019*2+1 ≤ 9)
        ((Nat.add_le_add_right x 1).trans c))
    exact c
  have y : 1019 ∣ (2*u-1)*L+L := by
    rw [← Nat.succ_mul,show Nat.succ (2*u-1) = 2*u by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pu 2) L
  clear h eq du dt hL small r lo ul une pu
  omega

private theorem lengths (a b c : ℕ) : ¬17 ∣ 2^a*10^b*26^c ∧
    (¬4 ∣ 2^a*10^b*26^c → 2^a*10^b*26^c ≤ 26) := by
  constructor
  · have p : Nat.Prime 17 := by decide
    intro h
    rcases p.dvd_mul.mp h with u|u
    · rcases p.dvd_mul.mp u with v|v
      · exact (by decide : ¬17 ∣ 2) (p.dvd_of_dvd_pow v)
      · exact (by decide : ¬17 ∣ 10) (p.dvd_of_dvd_pow v)
    · exact (by decide : ¬17 ∣ 26) (p.dvd_of_dvd_pow u)
  intro h
  have dv : 2^(a+b+c) ∣ 2^a*10^b*26^c := by
    rw [pow_add,pow_add]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)) (pow_dvd_pow_of_dvd (by decide : 2 ∣ 26) _)
  have sm : a+b+c ≤ 1 := by
    by_contra! hg
    exact h (dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ a+b+c)) dv)
  rcases (show (a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=0 ∧ c=0) ∨
    (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

open Bip.FiveSequence

private theorem no_skew {n : ℕ} (res : n%8 = 4) (h : CompositePowers (n-1))
    (h2 : CompositePowers (n/2-1)) (h4 : CompositePowers (n/4-1)) :
    ∀ p e b : ℕ, p.Prime → n ≠ 2^b*(p^e+1) := by
  intro p e b hp a
  by_cases hi : 3 ≤ b
  · have d : 8 ∣ n := by rw [a]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hi) _
    omega
  have x := h p e hp
  have y := h2 p e hp
  have z := h4 p e hp
  interval_cases b <;> norm_num at a <;> omega

private theorem separate {e : ℕ} (he : e ≠ 0) (r : 1019^e%22462440=1019) :
    Separated (9*1019^e+1) := by
  have aux : (9*1019^e)%22462440 = 9171 := by omega
  have res : (9*1019^e+1)%8=4 := by omega
  have single : CompositePowers (9*1019^e+1-1) := by
    have d : 1019 ∣ 1019^e := dvd_pow_self _ he
    exact distinct (r := 3) (s := 1019) (by decide) p1019 (by decide) (by omega) (by omega)
  have twice : CompositePowers ((9*1019^e+1)/2-1) :=
    distinct (r := 5) (s := 7) (by decide) (by decide) (by decide) (by omega) (by omega)
  have quarter : CompositePowers ((9*1019^e+1)/4-1) :=
    distinct (r := 2) (s := 3) (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨res,single,?_,?_,twice,quarter,no_skew res single twice quarter,?_,?_⟩
  · exact distinct (r := 13) (s := 17) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact distinct (r := 5) (s := 11) (by decide) (by decide) (by decide) (by omega) (by omega)
  · intro u a b c
    exact no_length aux u _ (lengths a b c).1 (lengths a b c).2
  · intro u t ht
    rw [show 4*u-2 = (2*u-1)*2 by omega,mul_assoc]
    exact no_length aux u (2*t) (by omega) (by omega)

private theorem period : 1019^1320%22462440=1 := by
  rw [show 1320=120*11 by decide,pow_mul,Nat.pow_mod]
  decide +kernel

/-- Both Ramsey numbers have the same exact value. None of the listed
arithmetic formulas or the recently obtained factor-five formula applies. -/
theorem sequence (k : ℕ) :
    let n := 9*1019^(1320*k+1)+1
    k < n ∧ Separated n ∧ ¬5 ∣ n-1 ∧ KTwo.IsRamsey n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) := by
  let q := 1019^(1320*k+1)
  have grow : k < q := lt_of_le_of_lt (by omega : k ≤ 1320*k+1)
    (Nat.lt_pow_self (by decide : 1 < 1019))
  have r : q%22462440 = 1019 := by
    unfold q
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,period,one_pow]
    rfl
  change k < 9*q+1 ∧ Separated (9*q+1) ∧ ¬5 ∣ 9*q+1-1 ∧
    KTwo.IsRamsey (9*q+1) (4*(9*q+1)-3) ∧ Bip.IsRamsey (9*q+1) (4*(9*q+1)-3)
  refine ⟨by omega,separate (by omega) r,by omega,?_⟩
  rw [show 4*(9*q+1)-3=36*q+1 by omega]
  exact both 1019 (1320*k+1) p1019 (by omega) (by change q%4=3;omega)
    (KTwo.not_two_squares (p := 11) (by decide) (by decide)
      (by change 11 ∣ 36*q+1;omega) (by change ¬11^2 ∣ 36*q+1;norm_num;omega))

end LatinNine

theorem nine_9172 : KTwo.IsRamsey 9172 36685 ∧ Bip.IsRamsey 9172 36685 :=
  (LatinNine.sequence 0).2.2.2

end Book
