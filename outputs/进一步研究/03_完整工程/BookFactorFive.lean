import BookRamsey

/-! ## BipMultiplier -/

/-!
# A factor of five for skew conference cores

Let D be a skew conference core of order q. Suppose H is a Hadamard matrix
of order 4u and C is a balanced sign matrix of the same order. Assume the
distinct rows and distinct columns of C have nonpositive inner products
and the cross-products HCᵀ and HᵀC are symmetric. The block array
D ⊗ H + I ⊗ C attains the bipartite Ramsey bound at n = uq+1.

The explicit order 20 pair below was found by searching four by four
arrays of circulant blocks of order five. It gives n = 5q+1.
-/

namespace Book.BipMultiplier
open Finset Amicable BipSkew

section Generic

variable {I V : Type} [Fintype I] [Fintype V]
    {D : V → V → ℤ} {H C : I → I → ℤ}

def cross (H C : I → I → ℤ) (i j : I) : ℤ :=
  ∑ k, H i k * C j k

structure Side (H C : I → I → ℤ) : Prop where
  had : Design.Hadamard H
  full : Bip.Full C
  good : Bip.Good C
  commute : ∀ i j, cross H C i j = cross C H i j

section Array
variable [DecidableEq V]

def array (D : V → V → ℤ) (H C : I → I → ℤ) (u v : V × I) :=
  D u.1 v.1 * H u.2 v.2 + if u.1 = v.1 then C u.2 v.2 else 0

omit [Fintype I] [Fintype V] in
theorem transpose (D : V → V → ℤ) (H C : I → I → ℤ) :
    Bip.tr (array D H C) = array (Bip.tr D) (Bip.tr H) (Bip.tr C) := by
  funext u v
  simp only [Bip.tr,array,eq_comm (a := v.1) (b := u.1)]

theorem full (h : Core D) (a : Side H C) : Bip.Full (array D H C) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y
  · subst y
    simpa [array,h.diag] using a.full i j
  · simpa [array,e] using prod_sign (h.sign x y e) (a.had.sign i j)

private theorem array_rows (h : Core D) (a : Side H C) (x : V) (i : I) : row (array D H C) (x,i) = 0 := by
  have e : ∑ z, D x z = 0 := h.rows x
  have c : ∑ k, C i k = 0 := a.good.rows i
  unfold row
  rw [Fintype.sum_prod_type,sum_comm]
  simp [array,sum_add_distrib,← sum_mul,e,c]

private theorem products (h : Core D) (a : Side H C) (x y : V) (i j : I) :
    dot (array D H C) (x,i) (y,j) = dot D x y * dot H i j + if x=y then dot C i j else 0 := by
  have each (k : I) :
      (∑ z, array D H C (x,i) (z,k) * array D H C (y,j) (z,k)) =
        dot D x y * (H i k * H j k) +
        D x y * (H i k * C j k) + D y x * (C i k * H j k) +
        (if x=y then C i k * C j k else 0) := by
    have e : (∑ z, (D x z * H i k) * (D y z * H j k)) =
        dot D x y * (H i k * H j k) := by
      unfold dot
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    simp only [array, add_mul, mul_add, sum_add_distrib, e]
    by_cases n : x=y
    · subst y
      simp [mul_ite,ite_mul]
      ring
    · simp [mul_ite,ite_mul,n]
      ring
  have c : D x y * cross H C i j + D y x * cross C H i j = 0 := by
    rw [a.commute, h.skew x y]
    ring
  unfold dot
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [each, sum_add_distrib, ← mul_sum]
  unfold cross at c
  rw [add_assoc _ (D x y * _),c,add_zero]
  by_cases e : x=y <;> simp [e,dot]

theorem good (h : Core D) (a : Side H C) : Bip.Good (array D H C) := by
  refine ⟨fun ⟨x,i⟩ => array_rows h a x i, ?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ ne
  rw [products h a]
  by_cases e : x=y
  · subst y
    have n : i ≠ j := fun a => ne (by rw [a])
    simpa [a.had.ortho i j n] using a.good.off i j n
  · rw [h.corr _ _ e, ite_eq_right e]
    by_cases e' : i = j
    · subst j
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by decide)
        (sum_nonneg (fun _ _ => mul_self_nonneg _))) le_rfl
    · simp [a.had.ortho _ _ e']

end Array

theorem lift (d : Core D) (a : Side H C) (b : Side (Bip.tr H) (Bip.tr C))
    {u q : ℕ} (ci : Fintype.card I = 4*u) (cv : Fintype.card V = q)
    (hu : 0 < u) (hq : 0 < q) : Bip.IsRamsey (u*q+1) (4*(u*q)+1) := by
  classical
  have hpos : 0 < u*q := Nat.mul_pos hu hq
  rw [show 4*(u*q)+1 = 4*(u*q+1)-3 by omega]
  refine Bip.exact_of_good (full d a) (good d a) ?_ (by omega) ?_
  · rw [transpose]
    exact good d.transpose b
  · rw [Fintype.card_prod,ci,cv]
    ring

end Generic

namespace Five

-- Entries are read in 20-bit rows, starting with the least significant bits.
private def signAt (w : ℕ) (i : Fin 20) : ℤ :=
  if w.testBit i.val then -1 else 1

def H (i j : Fin 20) : ℤ :=
  signAt (0xeb20af190578c92bc449de034c5ca866e44375221fa818bd500c90e8248745053228391161c521c8290e490a6248721a4390 >>> (20*i.val)) j

def C (i j : Fin 20) : ℤ :=
  signAt (0x32e6a1d7258eb92c35c9658f4b60b95b25ca992ed0e876c553335961d8cb8ac75c563a66b0dac6ccd61666b2a3b1b5158db8 >>> (20*i.val)) j

section
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

theorem left : Side H C := by
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩
  · unfold Sign
    decide +kernel
  · decide +kernel
  · unfold Bip.Full Sign
    decide +kernel
  all_goals decide +kernel

theorem right : Side (Bip.tr H) (Bip.tr C) := by
  refine ⟨⟨fun i j => left.had.sign j i,Design.columns left.had⟩,
    left.full.transpose,⟨?_,?_⟩,?_⟩
  all_goals decide +kernel

end
end Five
end Book.BipMultiplier

namespace Book.Bip

theorem five_core {V : Type} [Fintype V] {D : V → V → ℤ}
    (d : BipSkew.Core D) {q : ℕ} (c : Fintype.card V = q) (hq : 0 < q) :
    IsRamsey (5*q+1) (20*q+1) := by
  rw [show 20*q+1 = 4*(5*q)+1 by omega]
  exact BipMultiplier.lift d BipMultiplier.Five.left BipMultiplier.Five.right
    (by decide) c (by decide) hq

theorem five_skew {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : BipSkew.Conference S) {q : ℕ} (hc : Fintype.card X = q+1) (hq : 0 < q) :
    IsRamsey (5*q+1) (20*q+1) := by
  classical
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  exact five_core (BipSkew.core b h)
    (by rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ,hc,Nat.add_sub_cancel]) hq

theorem five_skew_paley (p e k : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%4 = 3) :
    let q := 2^k*(p^e+1)-1
    IsRamsey (5*q+1) (20*q+1) := by
  obtain ⟨X,iX,H,S,c,h⟩ := (Amicable.available_paley p e hp he hq).pow_two_mul k
  have pos : 0 < p^e := pow_pos hp.pos _
  have le := Nat.mul_le_mul_right (p^e+1) (show 1 ≤ 2^k from pow_pos (by decide : 0 < (2:ℕ)) k)
  exact five_skew (S := S) ⟨h.diag,h.sign,h.skew,h.orth⟩ (by omega) (by omega)

set_option maxRecDepth 20000

theorem value_356 : IsRamsey 356 1421 :=
  five_skew_paley 71 1 0 (by decide) (by decide) (by decide)

theorem value_836 : IsRamsey 836 3341 :=
  five_skew_paley 167 1 0 (by decide) (by decide) (by decide)

theorem value_996 : IsRamsey 996 3981 :=
  five_skew_paley 199 1 0 (by decide) (by decide) (by decide)

end Book.Bip

/-! ## BipFiveSequence -/

/-!
# A separated unbounded family from the order 20 pair

For n = 5 · 2663^(48k+1) + 1 we give an exact Ramsey value and
arithmetic obstructions to several other parameter formulas. In
particular, no Hadamard order works with a Golay length in the
Hadamard–Golay formula, and none of the six tile weights works.
-/

namespace Book.Bip
namespace FiveSequence

/-- The elementary prime-power obstruction we use at five different orders. -/
def CompositePowers (m : ℕ) := ∀ p e : ℕ, p.Prime → m ≠ p^e

theorem distinct {r s m : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ne : r ≠ s) (dr : r ∣ m) (ds : s ∣ m) : CompositePowers m := by
  rintro p e hp h
  rw [h] at dr ds
  have a := (Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow dr)
  have b := (Nat.dvd_prime hp).mp (hs.dvd_of_dvd_pow ds)
  exact ne ((a.resolve_left hr.ne_one).trans (b.resolve_left hs.ne_one).symm)

structure Separated (n : ℕ) : Prop where
  residue : n % 8 = 4
  single : CompositePowers (n-1)
  double : CompositePowers (2*n-1)
  upper : CompositePowers (4*n-3)
  twice : CompositePowers (n/2-1)
  quarter : CompositePowers (n/4-1)
  skew : ∀ p e b : ℕ, p.Prime → n ≠ 2^b*(p^e+1)
  golay : ∀ u a b c : ℕ, n ≠ u*((2*u-1)*(2^a*10^b*26^c)+1)+1
  tiles : ∀ u r : ℕ, r=1 ∨ r=4 ∨ r=5 ∨ r=8 ∨ r=9 ∨ r=13 →
    n ≠ u*((4*u-2)*r+1)+1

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

private theorem no_length {n : ℕ} (hn : (n-1)%3=1) (u L : ℕ) (hL : ¬3 ∣ L) :
    n ≠ u*((2*u-1)*L+1)+1 := by
  intro h
  by_cases hu : u = 0
  · subst u
    simp at h
    omega
  have eq : (n-1) + u*L = 2*u*u*L + u := by
    rw [h,Nat.add_sub_cancel,show 2*u*u*L = u*(2*u)*L by ring,
      show 2*u = (2*u-1)+1 by omega]
    rw [Nat.add_sub_cancel]
    ring
  have a := congrArg (fun t : ℕ => t % 3) eq
  change ((n-1) + u*L)%3 = (2*u*u*L + u)%3 at a
  rw [Nat.add_mod,Nat.add_mod (2*u*u*L),hn,Nat.mul_mod u L,
    Nat.mul_mod (2*u*u),Nat.mul_mod (2*u) u,Nat.mul_mod 2 u] at a
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with r|r|r <;>
    rcases (show L%3=1 ∨ L%3=2 by omega) with s|s <;>
    rw [r,s] at a <;> contradiction

private theorem no_nine {n : ℕ} (hn : (n-1)%7=1) (u : ℕ) :
    n ≠ u*((4*u-2)*9+1)+1 := by
  intro h
  by_cases hu : u = 0
  · subst u
    simp at h
    omega
  have eq : (n-1)+17*u = 36*u*u := by
    rw [h,Nat.add_sub_cancel]
    have e : (4*u-2)*9+1+17 = 36*u := by omega
    linear_combination u * e
  have a := congrArg (fun t : ℕ => t % 7) eq
  change ((n-1)+17*u)%7 = (36*u*u)%7 at a
  rw [Nat.add_mod,hn,Nat.mul_mod 17 u,Nat.mul_mod (36*u) u,Nat.mul_mod 36 u] at a
  have small : u%7 ≤ 6 := by omega
  interval_cases e : u%7 <;> contradiction

private theorem golay_length (a b c : ℕ) : ¬3 ∣ 2^a*10^b*26^c := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with u|u
  · rcases Nat.prime_three.dvd_mul.mp u with w|w
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow w)
    · exact (by decide : ¬ 3 ∣ 10) (Nat.prime_three.dvd_of_dvd_pow w)
  · exact (by decide : ¬ 3 ∣ 26) (Nat.prime_three.dvd_of_dvd_pow u)

theorem separated {n : ℕ} (res : n%8 = 4) (single : CompositePowers (n-1))
    (double : CompositePowers (2*n-1)) (upper : CompositePowers (4*n-3))
    (twice : CompositePowers (n/2-1)) (quarter : CompositePowers (n/4-1))
    (h3 : (n-1)%3 = 1) (h7 : (n-1)%7 = 1) : Separated n := by
  refine ⟨res,single,double,upper,twice,quarter,no_skew res single twice quarter,
    fun u a b c => no_length h3 u _ (golay_length a b c),?_⟩
  intro u r hr
  by_cases e : r = 9
  · subst r
    exact no_nine h7 u
  rw [show 4*u-2 = (2*u-1)*2 by omega,mul_assoc]
  exact no_length h3 u (2*r) (by omega)

end FiveSequence

open FiveSequence
set_option maxRecDepth 34000 in
private theorem prime2663 : Nat.Prime 2663 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  intro i hi h
  have cap : Nat.sqrt 2663 < 52 := by decide +kernel
  exact (show ∀ j : Fin 52, 2 ≤ j.val → ¬j.val ∣ 2663 by decide +kernel) ⟨i,lt_of_le_of_lt h cap⟩ hi

set_option maxHeartbeats 3000000 in
/-- The index is unbounded, the five auxiliary orders are not prime powers,
and the Hadamard–Golay and six tile formulas all miss this sequence. -/
theorem five_sequence (k : ℕ) :
    let n := 5*2663^(48*k+1)+1
    k < n ∧ Separated n ∧ IsRamsey n (4*n-3) := by
  let q := 2663^(48*k+1)
  have grow : k < q :=
    lt_of_le_of_lt (by omega : k ≤ 48*k+1) (Nat.lt_pow_self (by decide : 1 < 2663))
  have r : q % 408408 = 2663 := by
    unfold q
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show (2663:ℕ)^48 % 408408 = 1 by decide +kernel,one_pow]
    rfl
  change k < 5*q+1 ∧ Separated (5*q+1) ∧ IsRamsey (5*q+1) (4*(5*q+1)-3)
  refine ⟨by omega,separated (by omega) ?_ ?_ ?_ ?_ ?_ (by omega) (by omega),?_⟩
  · have d : 2663 ∣ q := dvd_pow_self _ (by omega : 48*k+1 ≠ 0)
    exact distinct (r := 5) (s := 2663) (by decide) prime2663 (by decide) (by omega) (by omega)
  · exact distinct (r := 3) (s := 11) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact distinct (r := 13) (s := 17) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact distinct (r := 3) (s := 7) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact distinct (r := 2) (s := 13) (by decide) (by decide) (by decide) (by omega) (by omega)
  · have h := five_skew_paley 2663 (48*k+1) 0 prime2663 (by omega) (by change q%4=3; omega)
    simpa only [pow_zero,one_mul,Nat.add_sub_cancel,show 4*(5*q+1)-3 = 20*q+1 by omega]
      using h

end Book.Bip
