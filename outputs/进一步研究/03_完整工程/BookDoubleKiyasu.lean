import BookRamsey
import BookTileDouble
import BookKiyasuSquares
import BookDoubleField
import BookQuadruple

/-! ## SymmetricDouble -/

/-!
# The doubled symmetric frame

A conference graph on s points and a prime power q = 2s-1 give
adjacent page numbers at q+2 and at 2q+4. Here we construct the latter.
-/

namespace Book.Kiyasu.Symmetric

private theorem transport_double {X T : Type} [Fintype X] [Fintype T]
    {S : X → X → ℤ} (h : Conference S) (e : T ≃ X) :
    Conference (fun i j => S (e i) (e j)) := by
  refine ⟨⟨fun _ _ => h.valid.1 _ _,fun _ _ ne => h.valid.2 _ _ (e.injective.ne ne)⟩,
    fun _ => h.diag _,?_,?_⟩
  · intro i
    exact (e.sum_comp (S (e i))).trans (h.balanced _)
  · intro i j ne
    exact (e.sum_comp (fun k => S (e i) k * S (e j) k)).trans (h.corr _ _ (e.injective.ne ne))

/-- The two conference orders are p^e and (p^e+1)/2. -/
theorem prime_power_double {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*Fintype.card X = p^e + 1) :
    IsBookRamsey (2*p^e+3) (2*p^e+4) (8*p^e+15) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨T,iT,dT,M,N,a,r⟩ := field_split (GaloisField p e) (by rw [card]; exact hq)
  let i : T ≃ X := Fintype.equivOfCardEq (by omega)
  obtain ⟨V,fV,K,hK,hc⟩ := tiles (transport_double h i) a
  have z := adjacent_double_of_tile (n := 2*p^e+4) hK (by omega) (by omega) (by omega)
  rw [show 2*p^e+4-1 = 2*p^e+3 by omega,show 4*(2*p^e+4)-1 = 8*p^e+15 by omega] at z
  exact z

theorem doubled_order {s : ℕ} (h : MarkedHadamard.ConferenceOrder s)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1)
    (size : 2*s = p^e + 1) :
    IsBookRamsey (2*p^e+3) (2*p^e+4) (8*p^e+15) := by
  obtain ⟨X,fX,S,c,hS⟩ := h
  exact prime_power_double hS p e hp he hq (by rw [c,size])

theorem doubled_fields (p e r k : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (hr : r.Prime) (hk : k ≠ 0) (hu : r^k % 4 = 1)
    (size : 2*r^k = p^e + 1) :
    IsBookRamsey (2*p^e+3) (2*p^e+4) (8*p^e+15) := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨F,fF,S,c,h⟩ := has_conference_of_prime_power r k hk hu
  exact prime_power_double h p e hp he hq (by rw [c,size])

end Book.Kiyasu.Symmetric

namespace Book

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem value_341_342 : IsBookRamsey 341 342 1367 :=
  Kiyasu.Symmetric.prime_power_double Verma85.checked 13 2 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem value_901_902 : IsBookRamsey 901 902 3607 :=
  Kiyasu.Symmetric.doubled_order (s := 15*15)
    (MarkedHadamard.ConferenceOrder.from_skew (Amicable.available_dyadic 4))
    449 1 (by decide) (by decide) (by decide) (by decide)

theorem value_6085_6086 : IsBookRamsey 6085 6086 24343 :=
  Kiyasu.Symmetric.doubled_order (s := 39*39)
    (MarkedHadamard.ConferenceOrder.from_skew
      (Amicable.available_paley 19 1 (by decide) (by decide) (by decide)).double)
    3041 1 (by decide) (by decide) (by decide) (by decide)

end Book

/-! ## EvenKiyasuMore -/

/-! Further instances of the doubled construction. -/

namespace Book

set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem value_469_470 : IsBookRamsey 469 470 1879 :=
  Kiyasu.Symmetric.prime_power_double Ridge117.conference 233 1 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem value_485_486 : IsBookRamsey 485 486 1943 :=
  Kiyasu.Symmetric.doubled_fields 241 1 11 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem value_589_590 : IsBookRamsey 589 590 2359 :=
  Kiyasu.prime_power_double GoodBlocks.checked148 293 1 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem value_781_782 : IsBookRamsey 781 782 3127 :=
  Kiyasu.prime_power_double GoodBlocks.checked196 389 1 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem value_917_918 : IsBookRamsey 917 918 3671 :=
  Kiyasu.Symmetric.doubled_fields 457 1 229 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem value_1157_1158 : IsBookRamsey 1157 1158 4631 :=
  Kiyasu.Symmetric.doubled_fields 577 1 17 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem Quartet.Case413.kiyasu_double (k p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (size : 2*(2^k*412) = p^e + 3) :
    IsBookRamsey (2*p^e+3) (2*p^e+4) (8*p^e+15) := by
  obtain ⟨Y,iY,T,g,s⟩ := skew.powers k
  rw [order] at s
  exact Kiyasu.prime_power_double g p e hp he (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem value_1645_1646 : IsBookRamsey 1645 1646 6583 :=
  Quartet.Case413.kiyasu_double 0 821 1 (by decide +kernel) (by decide) (by decide)

end Book
