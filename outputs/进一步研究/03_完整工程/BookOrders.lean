import BookRamsey
import BookOrdinaryPairs
import BookMarked
import BookSymmetric652

/-! ## OffsetOrder -/

/-!
# Symmetric Hadamard orders and ordinary asymmetric Ramsey numbers

Here the parameter k denotes a quarter of the matrix order. In this
form one can combine a single construction with all its doublings.
-/

namespace Book.KTwo.Offset

def Order (k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : V → V → ℤ),
    Barrier.Hadamard H ∧ Fintype.card V = 4*k

namespace Order
variable {k : ℕ} {V : Type} [Fintype V] {H : V → V → ℤ}

theorem of_matrix (h : Barrier.Hadamard H) (hc : Fintype.card V = 4*k) : Order k :=
  ⟨V,_,H,h,hc⟩

theorem standard (h : Order k) :
    ∃ A : Matrix (Fin (4*k)) (Fin (4*k)) ℤ, A.IsSymm ∧ A.IsHadamard := by
  obtain ⟨T,iT,A,ha,sz⟩ := h
  exact ⟨_,Symmetric.to_matrix
    (Symmetric.change_index ha (Fintype.equivFinOfCardEq sz).symm)⟩

theorem adjacent (h : Order k) (hk : 1 ≤ k) : IsRamsey k (k+1) (4*k) := by
  obtain ⟨T,iT,A,ha,sz⟩ := h
  exact of_hadamard ha sz hk

theorem double (h : Order k) : Order (2*k) := by
  obtain ⟨T,iT,A,ha,sz⟩ := h
  exact of_matrix (MarkedHadamard.twice_had ha) (by
    rw [Fintype.card_prod,Fintype.card_bool,sz]; ring)

theorem pow_two (h : Order k) (r : ℕ) : Order (2^r*k) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    exact ih.double

theorem family (h : Order k) (hk : 1 ≤ k) (r : ℕ) :
    IsRamsey (2^r*k) (2^r*k+1) (4*(2^r*k)) :=
  (h.pow_two r).adjacent (Nat.mul_pos (by positivity) hk)

theorem of_tile (h : Board.Tile H) (hc : Fintype.card V + 2 = 4*k) : Order k := by
  have m := MarkedHadamard.complete_marked h (by omega)
  exact of_matrix m.toHadamard (by simp only [MarkedHadamard.Index,Fintype.card_option]; omega)

theorem paley_first (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (sz : p^e+1 = 4*k) :
    Order k := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  exact of_matrix (MarkedHadamard.reflected_had (F := GaloisField p e) (by omega))
    (by rw [Fintype.card_option,card,sz])

theorem of_conference {A : V → V → ℤ} (h : Conference A)
    (hc : Fintype.card V+1 = 2*k) : Order k := by
  classical
  exact of_matrix (KCross.twice_had (Board.border_ok h (by omega)))
    (by rw [Fintype.card_prod,Fintype.card_option,Fintype.card_bool]; omega)

theorem paley_second (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (sz : p^e+1 = 2*k) : Order k := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  exact of_conference (paley_conference (F := GaloisField p e) (by rw [card]; exact hq))
    (by rw [card,sz])

theorem from_652 (r : ℕ) : IsRamsey (2^r*163) (2^r*163+1) (4*(2^r*163)) :=
  (of_matrix Symmetric.construction652 (k := 163) Symmetric.size652).family (by decide) r

end Order
end Book.KTwo.Offset
