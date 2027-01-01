import BookRamsey
import BookDoubleField
import BookPropagation

/-! ## KiyasuSquares -/

/-!
# The symmetric Kiyasu frame with composite conference orders

The small conference graph can be a square on a skew core. Only
the large field is needed for the split. This includes orders 225 and
1521, where the two small cores have 15 and 39 points.
-/

namespace Book

namespace Kiyasu.Symmetric

theorem of_order {s : ℕ} (h : MarkedHadamard.ConferenceOrder s)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1)
    (size : 2*s = p^e + 1) :
    IsBookRamsey (p^e + 1) (p^e + 2) (4*p^e + 7) ∧
    IsBookRamsey (4*p^e + 5) (4*p^e + 7) (16*p^e + 25) := by
  obtain ⟨X,fX,S,c,hS⟩ := h
  exact prime_power hS p e hp he hq (by rw [c,size])

theorem from_skew_square {s : ℕ} (a : Amicable.Available (s+1))
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*(s*s) = p^e + 1) :
    IsBookRamsey (p^e + 1) (p^e + 2) (4*p^e + 7) ∧
    IsBookRamsey (4*p^e + 5) (4*p^e + 7) (16*p^e + 25) := by
  exact of_order (MarkedHadamard.ConferenceOrder.from_skew a)
    p e hp he hq size

end Kiyasu.Symmetric

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem simultaneous_171_683 :
    IsBookRamsey 170 171 683 ∧ IsBookRamsey 681 683 2729 :=
  Kiyasu.Symmetric.prime_power Verma85.checked 13 2 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem simultaneous_451_1803 :
    IsBookRamsey 450 451 1803 ∧ IsBookRamsey 1801 1803 7209 :=
  Kiyasu.Symmetric.from_skew_square (s := 15) (Amicable.available_dyadic 4)
    449 1 (by decide) (by decide) (by decide) (by decide)

theorem simultaneous_3043_12171 :
    IsBookRamsey 3042 3043 12171 ∧ IsBookRamsey 12169 12171 48681 :=
  Kiyasu.Symmetric.from_skew_square (s := 39)
    (Amicable.available_paley 19 1 (by decide) (by decide) (by decide)).double
    3041 1 (by decide) (by decide) (by decide) (by decide)

end Book
