import BookRamsey
import BookBipartite

/-! ## BipGolayLift -/

/-!
# A Hadamard lift of complementary arrays

Take a Hadamard matrix of order h and a balanced two-by-two array of
weight w. Keep one of the h−1 normalized vectors for a single shift.
Pair the other h−2 vectors and assign the same array on disjoint intervals
to every pair. This gives a balanced bipartite witness of order
h((h−2)w+1). The proof uses the row and column cancellations separately.

The construction also admits any number of channels in place of two
provided the input is an arc array with constant left and right weights.
-/

namespace Book.WalshShift
open Finset

/-- Equal multiplicities of each left and each right endpoint. -/
structure Uniform {I : Type} [Fintype I] {l : ℕ} (A : Arc I l) (w : ℕ) : Prop where
  src : ∀ f : I → ℤ, (∑ x, f (A.src x)) = (w:ℤ) * ∑ i, f i
  dst : ∀ f : I → ℤ, (∑ x, f (A.dst x)) = (w:ℤ) * ∑ i, f i

namespace Arc
variable {I : Type} {l w : ℕ} (A : Arc I l)

/-- Several copies with disjoint labels and disjoint shift intervals. -/
def copies (k : ℕ) : Arc (Fin k × I) (k*l) where
  E := Fin k × A.E
  ft := inferInstance
  card := by rw [Fintype.card_prod,Fintype.card_fin,A.card]
  pos := fun x => (x.1.val:ℤ)*l + A.pos x.2
  span := by
    rintro ⟨i,x⟩
    have hx := A.span x
    have hi : (i.val:ℤ) + 1 ≤ k := by omega
    have ht := mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg l)
    dsimp only
    push_cast
    constructor
    · exact add_nonneg (by positivity) hx.1
    · linarith only [ht,hx.2]
  inj := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    dsimp only at h
    have hx := A.span x
    have hy := A.span y
    have e : i = j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with t | t | t
      · have u := mul_le_mul_of_nonneg_right (show (i.val:ℤ)+1 ≤ j.val by omega)
          (Int.natCast_nonneg l)
        linarith
      · exact t
      · have u := mul_le_mul_of_nonneg_right (show (j.val:ℤ)+1 ≤ i.val by omega)
          (Int.natCast_nonneg l)
        linarith
    subst j
    exact Prod.ext rfl (A.inj (add_left_cancel h))
  src := fun x => (x.1,A.src x.2)
  dst := fun x => (x.1,A.dst x.2)
  sg := fun x => A.sg x.2
  sign := fun x => A.sign x.2
  fwd := fun x y => (x.1,A.fwd x.2 y.2)
  rev := fun x y => (x.1,A.rev x.2 y.2)
  front := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h e
    obtain ⟨rfl,g⟩ := Prod.mk.inj e
    have r := A.front x y (fun t => h (by rw [t])) g
    exact ⟨Prod.ext rfl r.first,Prod.ext rfl r.second,Prod.ext rfl r.common,
      r.neg, by dsimp only; linear_combination r.disp,Prod.ext rfl r.inv⟩
  back := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h e
    obtain ⟨rfl,g⟩ := Prod.mk.inj e
    have r := A.back x y (fun t => h (by rw [t])) g
    exact ⟨Prod.ext rfl r.first,Prod.ext rfl r.second,Prod.ext rfl r.common,
      r.neg, by dsimp only; linear_combination r.disp,Prod.ext rfl r.inv⟩

theorem uniform_copies [Fintype I] (h : Uniform A w) (k : ℕ) :
    Uniform (A.copies k) w := by
  have t (g : A.E → I) (a : ∀ f : I → ℤ, (∑ x, f (g x)) = (w:ℤ) * ∑ i, f i)
      (f : Fin k × I → ℤ) :
      (∑ x : Fin k × A.E, f (x.1,g x.2)) = (w:ℤ) * ∑ i, f i := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
    exact sum_congr rfl fun i _ => a (fun z => f (i,z))
  exact ⟨t A.src h.src,t A.dst h.dst⟩

private def offset : Option A.E → ℤ
  | none => 0
  | some x => A.pos x + 1

private def label (i : A.E → I) (x : Option A.E) := Option.map i x
private def phase : Option A.E → ℤ
  | none => -1
  | some x => A.sg x

private def matchEdge (m : A.E → A.E → A.E) :
    Option A.E → Option A.E → Option A.E
  | some x, some y => some (m x y)
  | a, _ => a

private theorem span' (x : Option A.E) : 0 ≤ A.offset x ∧ A.offset x ≤ l := by
  cases x with
  | none => simp [offset]
  | some x => have := A.span x; simp only [offset]; omega

private theorem inj' : Function.Injective A.offset := by
  rintro (_ | x) (_ | y) h
  · rfl
  · have := A.span y; simp only [offset] at h; omega
  · have := A.span x; simp only [offset] at h; omega
  · simp only [offset, add_left_inj] at h
    rw [A.inj h]

private def residue (x : Option A.E) : ZMod (l+1) := (A.offset x : ZMod (l+1))

private noncomputable def perm : Option A.E ≃ ZMod (l+1) :=
  Equiv.ofBijective A.residue ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y e
      have t : (↑(A.offset x - A.offset y) : ZMod (l+1)) = 0 := by
        rw [Int.cast_sub]
        exact sub_eq_zero.mpr e
      have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t
      have a := A.span' x
      have b := A.span' y
      exact A.inj' (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega))),
    by rw [Fintype.card_option, A.card, ZMod.card]⟩)

private noncomputable def tag (i : A.E → I) (d : ZMod (l+1)) :=
  A.label i (A.perm.symm d)
private noncomputable def signAt (d : ZMod (l+1)) := A.phase (A.perm.symm d)
private noncomputable def mate (m : A.E → A.E → A.E) (d e : ZMod (l+1)) :=
  A.perm (A.matchEdge m (A.perm.symm d) (A.perm.symm e))

variable [Fintype I] {X : Type} [Fintype X]

private theorem energy {v : Option I → X → ℤ} (h : Design.Frame v)
    (hw : 0 < w) (x y : X) (ne : x ≠ y) :
    v none x * v none y + (w : ℤ) * (∑ i : I, v (some i) x * v (some i) y) ≤ 0 := by
  have t := h.dual x y ne
  rw [Fintype.sum_option] at t
  have p : -1 ≤ v none x * v none y := by
    rcases h.sign none x with e | e <;> rcases h.sign none y with f | f <;>
      rw [e,f] <;> decide
  have u : (∑ i : I, v (some i) x * v (some i) y) ≤ 0 := by omega
  have r := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (w:ℤ) - 1 by omega) u
  linarith only [r,t]

private theorem side {v : Option I → X → ℤ} (h : Design.Frame v)
    (hw : 0 < w) (i j : A.E → I) (m : A.E → A.E → A.E)
    (hs : ∀ f : I → ℤ, (∑ x, f (i x)) = (w:ℤ) * ∑ a, f a)
    (hm : ∀ x y, x ≠ y → j x = j y → Pairing i j A.sg A.pos m x y) :
    Rect (A.tag i) (A.tag j) A.signAt (A.mate m) v := by
  refine ⟨?_,h.sign,h.balanced,h.ortho,?_,?_⟩
  · intro d
    unfold signAt
    cases A.perm.symm d with
    | none => exact Or.inl rfl
    | some x => exact A.sign x
  · intro x y ne
    rw [← Equiv.sum_comp A.perm (fun d => v (A.tag i d) x * v (A.tag i d) y)]
    simp only [tag, Equiv.symm_apply_apply, Fintype.sum_option, label,
      Option.map_some, Option.map_none]
    rw [hs (fun a => v (some a) x * v (some a) y)]
    exact energy h hw x y ne
  · intro d e
    obtain ⟨x,rfl⟩ := A.perm.surjective d
    obtain ⟨y,rfl⟩ := A.perm.surjective e
    intro ne eq
    have u : x ≠ y := fun t => ne (by rw [t])
    simp only [tag, label, Equiv.symm_apply_apply] at eq
    rcases x with _ | x <;> rcases y with _ | y
    · exact False.elim (u rfl)
    · cases eq
    · cases eq
    have z := hm x y (fun t => u (by rw [t])) (Option.some.inj eq)
    have dis : A.perm (some (m y x)) =
        A.perm (some (m x y)) - A.perm (some x) + A.perm (some y) := by
      change A.residue _ = A.residue _ - A.residue _ + A.residue _
      unfold residue
      rw [← Int.cast_sub, ← Int.cast_add]
      apply congrArg (Int.cast (R := ZMod (l+1)))
      simp only [offset]
      have := z.disp
      omega
    simp only [tag, label, signAt, mate, Equiv.symm_apply_apply, matchEdge, ← dis,
      Option.map_some, phase, z.first, z.second, z.common, z.neg, z.inv, and_self]

/-- A uniform array with h−2 labels lifts through a Hadamard matrix of order h. -/
theorem bipartite {H : X → X → ℤ} (h : Design.Hadamard H) (unif : Uniform A w)
    (hw : 0 < w) (hc : Fintype.card I + 2 = Fintype.card X)
    {n : ℕ} (hn : 2 ≤ n) (size : (l+1) * Fintype.card X + 4 = 4*n) :
    Bip.IsRamsey n (4*n-3) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let e : Option I ≃ ↥((univ : Finset X).erase p) := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ]
    omega)
  have b := Design.frame h p
  have v : Design.Frame (fun i => Design.normalize H p (e i)) := by
    refine ⟨fun i => b.sign (e i),fun i => b.balanced (e i),
      fun i j ne => b.ortho (e i) (e j) (fun t => ne (e.injective t)),?_⟩
    intro x y ne
    rw [Equiv.sum_comp e (fun t => Design.normalize H p t x * Design.normalize H p t y)]
    exact b.dual x y ne
  apply Rect.both (k := A.mate A.rev)
    (A.side v hw A.src A.dst A.fwd unif.src A.front)
    (A.side v hw A.dst A.src A.rev unif.dst A.back) hn
  rw [ZMod.card,size]

end Arc

namespace Balanced

theorem uniform {w : ℕ} (A : Balanced w) : Uniform A.arr w := by
  constructor
  · intro f
    simpa [Fintype.sum_bool,add_comm] using A.weights f (fun _ => 0)
  · intro f
    simpa [Fintype.sum_bool,add_comm] using A.weights (fun _ => 0) f

/-- The two-by-two array can have half of any nontrivial Golay length as its weight. -/
theorem half_golay {w : ℕ} (a b c : ℕ) (e : 2*w = 2^a*10^b*26^c) :
    Nonempty (Balanced w) := by
  cases a with
  | succ a =>
    have eq : w = 2^a*10^b*26^c := by
      rw [pow_succ] at e
      linarith only [e]
    rw [eq]
    exact ⟨golay a b c⟩
  | zero =>
    rw [pow_zero,one_mul] at e
    cases b with
    | succ b =>
      have eq : w = 5*(2*5)^b*(2*13)^c := by
        rw [pow_succ] at e
        norm_num
        linarith only [e]
      rw [eq]
      exact ⟨(five.extend five b).extend thirteen c⟩
    | zero =>
      rw [pow_zero,one_mul] at e
      cases c with
      | zero => omega
      | succ c =>
        have eq : w = 13*(2*13)^c := by
          rw [pow_succ] at e
          norm_num
          linarith only [e]
        rw [eq]
        exact ⟨thirteen.extend thirteen c⟩

/-- Pair all but one normalized Hadamard row, with a copy of A on each pair. -/
theorem lift_hadamard {w u : ℕ} (A : Balanced w) (hw : 0 < w)
    {X : Type} [Fintype X] {H : X → X → ℤ} (h : Design.Hadamard H)
    (hu : 0 < u) (hc : Fintype.card X = 4*u) :
    let n := u*((4*u-2)*w+1)+1
    Bip.IsRamsey n (4*n-3) := by
  let k := 2*u-1
  have hk : 2*k = 4*u-2 := by unfold k; omega
  have pos : 0 < u*((4*u-2)*w+1) := by positivity
  apply (A.arr.copies k).bipartite h (A.arr.uniform_copies A.uniform k) hw
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  · omega
  · rw [hc,← hk]
    ring

end Balanced
end Book.WalshShift

namespace Book.Bip
open WalshShift.Balanced

/-- The parameters for a Hadamard order and a Golay length can be chosen independently. -/
theorem golay_hadamard {X : Type} [Fintype X] {H : X → X → ℤ}
    (h : Design.Hadamard H) {u : ℕ} (hu : 0 < u) (hc : Fintype.card X = 4*u)
    (a b c : ℕ) (pos : 0 < a+b+c) :
    let n := u*((2*u-1)*(2^a*10^b*26^c)+1)+1
    IsRamsey n (4*n-3) := by
  let L := 2^a*10^b*26^c
  have hl : 0 < L := by unfold L; positivity
  have ev : 2 ∣ L := by
    unfold L
    by_cases ha : 0 < a
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
    by_cases hb : 0 < b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self _ hb.ne')) _) _
    exact dvd_mul_of_dvd_right
      (dvd_trans (by decide : 2 ∣ 26) (dvd_pow_self _ (show c ≠ 0 by omega))) _
  obtain ⟨w,hw⟩ := ev
  obtain ⟨A⟩ := half_golay a b c hw.symm
  change IsRamsey (u*((2*u-1)*L+1)+1) _
  have e : (2*u-1)*L = (4*u-2)*w := by
    rw [hw,← mul_assoc,show (2*u-1)*2 = 4*u-2 by omega]
  have t := A.lift_hadamard (by omega) h hu hc
  rw [← e] at t
  exact t

/-- A version requiring only a prime power congruent to three modulo four. -/
theorem golay_paley (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3)
    (a b c : ℕ) (pos : 0 < a+b+c) :
    let u := (p^e+1)/4
    let n := u*((2*u-1)*(2^a*10^b*26^c)+1)+1
    IsRamsey n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  have h := Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq)
  exact golay_hadamard h (u := (p^e+1)/4) (by omega)
    (by rw [Fintype.card_option,card]; omega) a b c pos

/-- Half-weights also give every nontrivial Golay length plus two directly. -/
theorem golay_plus_two (a b c : ℕ) (pos : 0 < a+b+c) :
    let n := 2^a*10^b*26^c+2
    IsRamsey n (4*n-3) := by
  have h := golay_paley 3 1 (by decide) (by decide) (by decide) a b c pos
  change IsRamsey (1*(1*(2^a*10^b*26^c)+1)+1) _ at h
  simpa using h

theorem value_604 : IsRamsey 604 2413 :=
  golay_paley 11 1 (by decide) (by decide) (by decide) 2 1 0 (by decide)

theorem value_1504 : IsRamsey 1504 6013 :=
  golay_paley 11 1 (by decide) (by decide) (by decide) 0 2 0 (by decide)

theorem value_2886 : IsRamsey 2886 11541 :=
  golay_paley 19 1 (by decide) (by decide) (by decide) 6 0 0 (by decide)

end Book.Bip

/-! ## BipGolaySequence -/

/-!
# An infinite subsequence outside three prime-power tests

At n = 180·2^(468k)+6 the parameters n−1, 2n−1, 4n−3 each have at
least two different prime factors. Also n−2 is not a Golay length of
the form 2^a 10^b 26^c. We use a fixed Hadamard matrix of order 20.
-/

namespace Book.Bip

private theorem no_power {r s m : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ne : r ≠ s) (dr : r ∣ m) (ds : s ∣ m) :
    ∀ p e : ℕ, p.Prime → m ≠ p^e := by
  rintro p e hp h
  rw [h] at dr ds
  have a := (Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow dr)
  have b := (Nat.dvd_prime hp).mp (hs.dvd_of_dvd_pow ds)
  have ar := hr.two_le
  have bs := hs.two_le
  omega

/-- Conditions on the bipartite parameter only. -/
structure OutsidePowers (n : ℕ) : Prop where
  even : n % 4 = 2
  first : ∀ p e : ℕ, p.Prime → n-1 ≠ p^e
  half : ∀ p e : ℕ, p.Prime → 2*n-1 ≠ p^e
  upper : ∀ p e : ℕ, p.Prime → 4*n-3 ≠ p^e
  direct : ∀ a b c : ℕ, n-2 ≠ 2^a*10^b*26^c

private theorem no_length {m : ℕ} (big : 8 < m) (five : ¬ 5 ∣ m)
    (thirteen : ¬ 13 ∣ m) (sixteen : ¬ 16 ∣ m) :
    ∀ a b c : ℕ, m ≠ 2^a*10^b*26^c := by
  intro a b c h
  by_cases hb : b ≠ 0
  · apply five
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self _ hb)) _) _
  by_cases hc : c ≠ 0
  · apply thirteen
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_trans (by decide : 13 ∣ 26) (dvd_pow_self _ hc)) _
  simp only [not_not.mp hb,not_not.mp hc,pow_zero,mul_one] at h
  by_cases ha : 4 ≤ a
  · apply sixteen
    rw [h]
    exact pow_dvd_pow 2 ha
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 3 by omega)
  omega

/-- The index k is arbitrary. The exact value follows from a length
2^(468k+2) and a Hadamard matrix of order 20. -/
theorem golay_sequence (k : ℕ) :
    let n := 180*2^(468*k)+6
    k < n ∧ OutsidePowers n ∧ IsRamsey n (4*n-3) := by
  have pos : k < 2^(468*k) :=
    lt_of_le_of_lt (by omega : k ≤ 468*k) (Nat.lt_pow_self (by decide : 1 < 2))
  have residue : 2^(468*k) % 535353 = 1 := by
    rw [pow_mul,Nat.pow_mod,show (2:ℕ)^468 % 535353 = 1 by
      rw [show (468:ℕ) = 234*2 by decide,pow_mul,Nat.pow_mod]; decide,one_pow]
    rfl
  have small : ¬ 16 ∣ 180*2^(468*k)+6-2 := by
    by_cases zero : k = 0
    · subst k
      decide
    have d : 4 ∣ 2^(468*k) := pow_dvd_pow 2 (by omega : 2 ≤ 468*k)
    omega
  dsimp only
  refine ⟨by omega,⟨by omega,?_,?_,?_,?_⟩,?_⟩
  · exact no_power (r := 5) (s := 37) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact no_power (r := 7) (s := 53) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact no_power (r := 3) (s := 13) (by decide) (by decide) (by decide) (by omega) (by omega)
  · exact no_length (by omega) (by omega) (by omega) small
  · have h := golay_paley 19 1 (by decide) (by decide) (by decide) (468*k+2) 0 0 (by omega)
    change IsRamsey (5*(9*(2^(468*k+2)*10^0*26^0)+1)+1)
      (4*(5*(9*(2^(468*k+2)*10^0*26^0)+1)+1)-3) at h
    rw [show 5*(9*(2^(468*k+2)*10^0*26^0)+1)+1 = 180*2^(468*k)+6 by
      rw [pow_add]; ring] at h
    exact h

end Book.Bip
