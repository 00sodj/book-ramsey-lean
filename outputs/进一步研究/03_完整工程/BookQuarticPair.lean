import BookRamsey
import BookTwins

/-! ## BipFiveQuartic -/

/-!
# A factor of five for odd quartic characters

On F × C₁₀ take two sign words depending on the field coordinate only
through the five values of a quartic character. Pair the terms at x and
−t−x in each correlation. A small, field-independent check reduces the
result to the autocorrelation of the quartic character.
-/

namespace Book.Bip.FiveQuartic
open Finset Quartic TwinQuartic Fin.CommRing

abbrev p : ℕ := 0x2e69f981464ab
abbrev q : ℕ := 0x13fa3173b0037

def tile (w : ℕ) (a : U) (i : Fin 10) := EvenPair.word w (10*a.val+i.val)

def pairDot (s : Fin 10) (a b : U) : ℤ :=
  ∑ i, (tile p a i * tile p b (i+s) + tile q a i * tile q b (i+s))

theorem rowSum : ∀ a : U,
    (∑ i, tile p a i) + (∑ i, tile p (-a) i) = 0 ∧
    (∑ i, tile q a i) + (∑ i, tile q (-a) i) = 0 := by
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 18000 in
theorem paired : ∀ (s : Fin 10) (a b : U), (s ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) →
    pairDot s a b + pairDot s (-b) (-a) ≤ (if s = 0 then 40 else 0) * W a b := by
  decide +kernel

variable {F : Type} [Field F] [Fintype F] {c : F → U}

def label (c : F → U) (z : F × Fin 10) : ℕ := 10*(c z.1).val+z.2.val

theorem balanced (h : OddChar c) (w : ℕ)
    (r : ∀ a, (∑ i, tile w a i) + (∑ i, tile w (-a) i) = 0) :
    ∑ z : F × Fin 10, EvenPair.word w (label c z) = 0 := by
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ i, tile w (c x) i) = 0
  have z := Equiv.sum_comp (Equiv.neg F) (fun x => ∑ i, tile w (c x) i)
  have t : (∑ x, ∑ i, tile w (c x) i) + (∑ x, ∑ i, tile w (c x) i) = 0 := by
    conv_lhs => rhs; rw [← z]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro x _
    change (∑ i, tile w (c x) i) + (∑ i, tile w (c (-x)) i) = 0
    rw [h.neg, r]
  omega

theorem nonpositive (h : OddChar c) (t : F) (s : Fin 10) (hn : (t,s) ≠ 0) :
    (∑ x, pairDot s (c x) (c (x+t))) ≤ 0 := by
  classical
  let e := Equiv.subLeft (-t)
  have twice : (∑ x, pairDot s (c x) (c (x+t))) +
      (∑ x, pairDot s (c x) (c (x+t))) ≤
      (if s = 0 then 40 else 0) * ∑ x, W (c x) (c (x+t)) := by
    have eq : (∑ x, pairDot s (c x) (c (x+t))) =
        (∑ x, pairDot s (-c (x+t)) (-c x)) := by
      rw [← e.sum_comp (fun x => pairDot s (c x) (c (x+t)))]
      apply sum_congr rfl
      intro x _
      change pairDot s (c (-t-x)) (c (-t-x+t)) = _
      rw [show -t-x = -(x+t) by abel, show -(x+t)+t = -x by abel, h.neg, h.neg]
    conv_lhs => rhs; rw [eq]
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    apply paired
    by_cases hs : s = 0
    · right
      by_cases hx : x = 0
      · right
        apply h.nz
        rw [hx,zero_add]
        intro ht
        exact hn (by rw [ht, hs]; rfl)
      · exact Or.inl (h.nz _ hx)
    · exact Or.inl hs
  by_cases hs : s = 0
  · have ht : t ≠ 0 := fun ht => hn (by rw [ht,hs]; rfl)
    rw [ite_eq_left hs, h.sumW t, h.at_zero t, ite_eq_right ht] at twice
    omega
  · rw [ite_eq_right hs] at twice
    omega

theorem exact (h : OddChar c) :
    IsRamsey (5*Fintype.card F+1) (20*Fintype.card F+1) := by
  have pos := Fintype.card_pos (α := F)
  rw [show 20*Fintype.card F+1 = 4*(5*Fintype.card F+1)-3 by omega]
  refine Pair.of_index _ (label c) p q
    ⟨balanced h p (fun a => (rowSum a).1),balanced h q (fun a => (rowSum a).2),?_⟩
    (by rw [Fintype.card_prod, Fintype.card_fin]; omega) (by omega)
  rintro ⟨t,s⟩ hn
  unfold Double.corr
  rw [Fintype.sum_prod_type]
  exact nonpositive h t s hn

end Book.Bip.FiveQuartic

namespace Book.Bip

theorem five_quartic (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%8 = 5) :
    IsRamsey (5*p^e+1) (20*p^e+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨c,h,_⟩ := TwinQuartic.odd_exists_field (GaloisField p e) (by rw [card,hq])
  rw [← card]
  exact FiveQuartic.exact h

theorem quartic_306 : IsRamsey 306 1221 :=
  five_quartic 61 1 (by decide) (by decide) (by decide)

end Book.Bip
