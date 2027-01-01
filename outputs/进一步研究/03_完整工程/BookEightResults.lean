import BookRamsey
import BookGraph405
import BookPropagation
import BookDoubling
import BookKiyasuSquares

/-! ## ConfEight -/

/-!
# Eight consequences of one conference graph

The first four fields concern books, the next one concerns the complete
host for K₂,ₙ and the last three concern the balanced bipartite host.
A sum-of-two-squares obstruction gives one further complete-host value.
-/

namespace Book

structure ConferenceValues (v : ℕ) : Prop where
  adjacent : IsBookRamsey ((v-1)/2) ((v+1)/2) (2*v+1)
  adjacent_double : IsBookRamsey v (v+1) (4*v+3)
  gap : IsBookRamsey v (v+2) (4*v+5)
  gap_double : IsBookRamsey (2*v-1) (2*v+1) (8*v+1)
  complete : KTwo.IsRamsey (v/4+1) (v+1)
  bip : Bip.IsRamsey (v/4+1) v
  bip_four : Bip.IsRamsey (v+1) (4*v+1)
  bip_eight : Bip.IsRamsey (2*v+2) (8*v+5)

namespace MarkedHadamard.ConferenceOrder

variable {v : ℕ}

theorem all_eight (h : ConferenceOrder v) (lo : 5 ≤ v) (res : v%4=1) :
    ConferenceValues v := by
  classical
  have ⟨a,b⟩ := h.simultaneous (n:=(v+1)/2) (by omega)
  obtain ⟨V,iV,S,card,conf⟩ := h
  have cp : 0 < Fintype.card V := by omega
  constructor
  · rw [show (v+1)/2-1=(v-1)/2 by omega,show 4*((v+1)/2)-1=2*v+1 by omega] at a
    exact a
  · have d := adjacent_of_conference conf (n:=v+1) (by omega)
    rw [Nat.add_sub_cancel,show 4*(v+1)-1=4*v+3 by omega] at d
    exact d
  · have d := (Compact.of_border (Board.border_ok conf cp)).exact_value (n:=v+2)
      (by rw [Fintype.card_option,card]) (by omega) (by omega)
    rw [Nat.add_sub_cancel,show 4*(v+2)-3=4*v+5 by omega] at d
    exact d
  · rw [show 4*((v+1)/2)-3=2*v-1 by omega,show 4*((v+1)/2)-1=2*v+1 by omega,
      show 16*((v+1)/2)-7=8*v+1 by omega] at b
    exact b
  · have u := KTwo.of_conference conf (n:=v/4+1) (by omega) (by omega)
    rwa [show 4*(v/4+1)-2=v+1 by omega] at u
  · have u := Bip.of_conference conf (n:=v/4+1) (by omega) (by omega)
    rwa [show 4*(v/4+1)-3=v by omega] at u
  · simpa only [card] using Bip.from_conference_order conf cp
  · simpa only [card] using Bip.double_conference conf

/-- In the additional case the two hosts and the gap-two books all have
the same threshold at exactly the same n. -/
theorem joint (h : ConferenceOrder v) (lo : 5 ≤ v) (res : v%4=1)
    (bad : ¬ ∃ x y : ℕ, 8*v+1 = x^2+y^2) :
    IsBookRamsey (2*v-1) (2*v+1) (8*v+1) ∧ KTwo.IsRamsey (2*v+1) (8*v+1) ∧
      Bip.IsRamsey (2*v+1) (8*v+1) := by
  classical
  refine ⟨(h.all_eight lo res).gap_double,?_⟩
  obtain ⟨V,iV,S,card,conf⟩ := h
  have w := KLift.twice_conference conf
  rw [card] at w
  rw [show 8*v+1=4*(2*v)+1 by omega] at bad ⊢
  exact ⟨w.nonsquare (by omega) bad,w.bip (by omega)⟩

end MarkedHadamard.ConferenceOrder
end Book

/-! ## Ridge405More -/

/-! The 405-vertex example and the Kiyasu construction at p = 809. -/

namespace Book

theorem joint_811 :
    IsBookRamsey 809 811 3241 ∧ KTwo.IsRamsey 811 3241 ∧ Bip.IsRamsey 811 3241 :=
  Ridge405.order_exists.joint (by decide) (by decide)
    (KTwo.not_two_squares (p:=7) (by decide) (by decide) (by decide) (by decide))

theorem KTwo.value_811 : KTwo.IsRamsey 811 3241 := joint_811.2.1
theorem Bip.value_811 : Bip.IsRamsey 811 3241 := joint_811.2.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem simultaneous_811_3243 :
    IsBookRamsey 810 811 3243 ∧ IsBookRamsey 3241 3243 12969 :=
  Kiyasu.Symmetric.of_order Ridge405.order_exists 809 1
    (by decide +kernel) (by decide) (by decide) (by decide)

theorem value_810_811 : IsBookRamsey 810 811 3243 := simultaneous_811_3243.1

theorem value_3241_3243 : IsBookRamsey 3241 3243 12969 := simultaneous_811_3243.2

end Book
