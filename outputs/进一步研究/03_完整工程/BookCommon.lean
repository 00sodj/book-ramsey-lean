import BookRamsey
import BookBipGrid
import BookMarked

/-! ## CommonSeed -/

/-!
# A common certificate for three Ramsey problems

A symmetric sign array with diagonal -1, zero row sums, and nonpositive
inner products between distinct rows controls both colours on both hosts.
Tensoring with a symmetric Hadamard matrix having diagonal 1 preserves
all these conditions.
-/

namespace Book.Common
open Finset

def Seed (q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (A : V → V → ℤ),
    Fintype.card V = 4*q ∧ KFour.Balanced A ∧ ∀ i, A i i = -1

variable {q : ℕ}

theorem Seed.hosts (s : Seed q) : KLift.Witness q := by
  obtain ⟨V,f,A,c,b,_⟩ := s
  exact ⟨V,f,A,c,b⟩

theorem Seed.books (s : Seed q) (h : 2 ≤ q) (e : q ≠ 5) :
    IsBookRamsey (q-1) (q+1) (4*q+1) := by
  classical
  obtain ⟨V,_,A,c,b,d⟩ := s
  have t := gap_two_upper (q+1) (by omega) (by omega)
  rw [show q+1-2=q-1 by omega,show 4*(q+1)-3=4*q+1 by omega] at t
  refine ⟨t,fun m hm => ?_⟩
  apply Book.witness b.valid _ _ (by omega)
  all_goals
    intro x y hxy ht
    have f := four_pages b.valid hxy ht
    rw [b.rows,b.rows,d,d] at f
    have u := b.nonpos x y hxy
    omega

theorem Seed.joint (s : Seed q) (h : 3 ≤ q) (e : q ≠ 5)
    (bad : ¬ ∃ a b : ℕ, 4*q+1 = a^2+b^2) :
    IsBookRamsey (q-1) (q+1) (4*q+1) ∧
    KTwo.IsRamsey (q+1) (4*q+1) ∧ Bip.IsRamsey (q+1) (4*q+1) :=
  ⟨s.books (by omega) e,s.hosts.nonsquare h bad,s.hosts.bip (by omega)⟩

theorem Seed.scale (s : Seed q) {X : Type} [Fintype X] {H : X → X → ℤ}
    (h : Barrier.Hadamard H) (d : ∀ i, H i i = 1) {m : ℕ} (size : Fintype.card X = m) :
    Seed (m*q) := by
  obtain ⟨V,_,A,c,b,t⟩ := s
  refine ⟨X × V,inferInstance,KLift.product H A,
    by rw [Fintype.card_prod,size,c,mul_left_comm],KLift.balanced h b,?_⟩
  intro i
  rw [KLift.product,d,t,one_mul]

theorem Seed.square (s : Seed q) {X : Type} [Fintype X] {H : X → X → ℤ}
    (h : Design.Hadamard H) {m : ℕ} (size : Fintype.card X = m) : Seed (m^2*q) := by
  apply s.scale (MarkedHadamard.square_had h) _ (by rw [Fintype.card_prod,size,pow_two])
  intro i
  unfold MarkedHadamard.square
  rcases h.sign i.1 i.2 with e|e <;> rw [e] <;> decide

theorem Seed.four (s : Seed q) : Seed (4*q) := by
  let A : Bool → Bool → ℤ := fun i j => if i && j then -1 else 1
  have u : Design.Hadamard A := by
    constructor
    · unfold Sign A; decide
    · intro i j e
      cases i <;> cases j <;> first | contradiction | simp [dot,A]
  exact s.square u (m := 2) Fintype.card_bool

theorem Seed.four_pow (s : Seed q) (k : ℕ) : Seed (4^k*q) := by
  induction k with
  | zero => simpa using s
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact ih.four

open BipGrid

/-- Test each unordered pair once. The mask discards unused bits. -/
abbrev Check {N : ℕ} (w : Fin N → ℕ) (m : ℕ) (i : Fin N) : Prop :=
  bit (w i) i.val = 1 ∧ 2*((w i &&& m)%4095) = N ∧
  ∀ j, i < j → bit (w i) j.val = bit (w j) i.val ∧
    N ≤ 2*(((w i ^^^ w j) &&& m)%4095)

theorem by_rows {N m : ℕ} {w : Fin N → ℕ} (hm : Mask N m)
    (ok : ∀ i, Check w m i) (sz : N = 4*q) : Seed q := by
  let K := fun i j : Fin N => value (w i) j.val
  have f (i j : Fin N) (h : i < j) : K i j = K j i ∧ dot K i j ≤ 0 := by
    obtain ⟨a,b⟩ := (ok i).2.2 j h
    constructor
    · simp only [K,value,a]
    · change (∑ k : Fin N, value (w i) k.val * value (w j) k.val) ≤ 0
      rw [products hm,gram]
      omega
  refine ⟨Fin N,inferInstance,K,by rw [Fintype.card_fin,sz],
    ⟨⟨?_,fun _ _ => values _ _⟩,fun i => sum_zero hm _ (ok i).2.1,?_⟩,?_⟩
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · exact (f _ _ h).1
    · rw [h]
    · exact (f _ _ h).1.symm
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact (f _ _ h).2
    have e : dot K i j = dot K j i := sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    exact (f _ _ h).2
  · intro i
    norm_num [K,value,(ok i).1]

end Book.Common
