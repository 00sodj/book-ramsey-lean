import BookRamsey
import BookRanges
import BookAdjacentInterval
import BookSymmetry

/-! ## Endpoints -/

/-!
# Three possible orders for each of the two remaining parameters

The lower bounds use an existing colouring with one smaller book.
The endpoint tests concern arbitrary symmetric two-colourings.
-/

namespace Book.Endpoints

private theorem takePages {V : Type} {a b : ℕ} {c : V → V → Bool} {t : Bool}
    (le : a ≤ b) (h : Contains c t b) : Contains c t a := by
  obtain ⟨x,y,ne,e,f,p⟩ := h
  exact ⟨x,y,ne,e,(Fin.castLEEmb le).trans f, fun i => p _⟩

private theorem shrink {a b a' b' m : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (h : Forces m a' b') : Forces m a b :=
  fun c s => (h c s).imp (takePages ha) (takePages hb)

theorem adjacent_bounds :
    (∀ m, m < 253 → ¬ Forces m 63 64) ∧ Forces 255 63 64 :=
  ⟨fun m h f => value_62_64.2 m h (shrink (by decide) le_rfl f),
    consecutive_upper 64 (by decide)⟩

theorem gap_bounds :
    (∀ m, m < 283 → ¬ Forces m 70 72) ∧ Forces 285 70 72 :=
  ⟨fun m h f => SmallAdjacent.at_71.2 m h (shrink le_rfl (by decide) f),
    gap_two_upper 72 (by decide) (by decide)⟩

private theorem casesOf {m a b : ℕ}
    (h : (∀ j, j < m → ¬ Forces j a b) ∧ Forces (m+2) a b) :
    IsBookRamsey a b m ∨ IsBookRamsey a b (m+1) ∨ IsBookRamsey a b (m+2) := by
  by_cases t : Forces m a b
  · exact .inl ⟨t,h.1⟩
  have lo : ∀ j, j < m+1 → ¬ Forces j a b := by
    intro j hj
    by_cases e : j = m
    · exact e ▸ t
    exact h.1 j (by omega)
  by_cases u : Forces (m+1) a b
  · exact .inr (.inl ⟨u,lo⟩)
  refine .inr (.inr ⟨h.2,fun j hj => ?_⟩)
  by_cases e : j = m+1
  · exact e ▸ u
  exact lo j (by omega)

theorem adjacent_cases :
    IsBookRamsey 63 64 253 ∨ IsBookRamsey 63 64 254 ∨ IsBookRamsey 63 64 255 :=
  casesOf adjacent_bounds

theorem gap_cases :
    IsBookRamsey 70 72 283 ∨ IsBookRamsey 70 72 284 ∨ IsBookRamsey 70 72 285 :=
  casesOf gap_bounds

private theorem last_iff {a b N : ℕ} (h : Forces (N+1) a b) :
    IsBookRamsey a b (N+1) ↔
    ∃ c : Fin N → Fin N → Bool, (∀ i j, c i j = c j i) ∧
      ¬ Contains c false a ∧ ¬ Contains c true b := by
  classical
  constructor
  · intro v
    by_contra k
    apply v.2 N (by omega)
    intro c s
    by_cases r : Contains c false a
    · exact .inl r
    exact .inr (Classical.byContradiction fun f => k ⟨c,s,r,f⟩)
  · rintro ⟨c,s,r,u⟩
    refine ⟨h,fun m hm f => ?_⟩
    let e := Fin.castLEEmb (show m ≤ N by omega)
    exact (f (fun i j => c (e i) (e j)) (fun i j => s _ _)).elim
      (fun t => r (Contains.map e t)) (fun t => u (Contains.map e t))

theorem adjacent_iff :
    IsBookRamsey 63 64 255 ↔
    ∃ c : Fin 254 → Fin 254 → Bool, (∀ i j, c i j = c j i) ∧
      ¬ Contains c false 63 ∧ ¬ Contains c true 64 :=
  last_iff adjacent_bounds.2

theorem gap_iff :
    IsBookRamsey 70 72 285 ↔
    ∃ c : Fin 284 → Fin 284 → Bool, (∀ i j, c i j = c j i) ∧
      ¬ Contains c false 70 ∧ ¬ Contains c true 72 :=
  last_iff gap_bounds.2

end Book.Endpoints

/-! ## Opposite -/

/-!
# Opposite internal colours on two equally sized parts

After identifying the two parts, assume the colours on the induced
graphs are opposite and that corresponding vertices have the same
number of blue neighbours across the cut.  The cross block need not
be symmetric.  At order 4n-2 the page bounds on the cross edges alone
force both internal graphs to be regular, and every cross edge attains
its page bound.  The fixed vector argument uses divisibility by powers
of two.
-/

namespace Book.Opposite
open Finset

variable {X : Type} [Fintype X]

theorem fixed {B : X → X → ℤ} (s : ∀ i j, Sign (B i j))
    (one : ∀ i, row B i = 1) {p : X → ℤ}
    (hp : ∀ i, (∑ j, B i j * p j) = p i) (i j : X) : p i = p j := by
  have dv : ∀ n : ℕ, ∀ x y, (2:ℤ)^n ∣ p x - p y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x y
      have diff : p x - p y = ∑ z, (B x z - B y z) * (p z - p x) := by
        simp only [sub_mul,mul_sub,sum_sub_distrib,hp,← sum_mul]
        unfold row at one
        rw [one,one]
        ring
      rw [diff,pow_succ']
      apply dvd_sum
      intro z _
      apply mul_dvd_mul _ (ih z x)
      rcases s x z with a|a <;> rcases s y z with b|b <;> rw [a,b] <;> decide
  let n := (p i-p j).natAbs
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dv n i j)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

abbrev Two (X : Type) := Bool × X
variable {K : Two X → Two X → ℤ} {n : ℕ}

def A (K : Two X → Two X → ℤ) (i j : X) := K (false,i) (false,j)
def B (K : Two X → Two X → ℤ) (i j : X) := K (false,i) (true,j)

structure Aligned (K : Two X → Two X → ℤ) : Prop where
  valid : Valid K
  diag : ∀ i, K i i = 0
  opposite : ∀ i j, K (true,i) (true,j) = -A K i j
  balance : ∀ i, (∑ j, B K j i) = row (B K) i

variable (h : Aligned K)

private def delta (K : Two X → Two X → ℤ) (i j : X) :=
  (∑ z, A K i z * B K z j) - (∑ z, B K i z * A K j z) +
    (row (A K) i - row (A K) j + row (B K) i + row (B K) j - 2) * B K i j

include h

private theorem sum_left (i : X) :
    ∑ j, delta K i j =
      (∑ z, A K i z * row (B K) z) - 2 * (∑ z, B K i z * row (A K) z)
      + (row (A K) i + row (B K) i - 2) * row (B K) i
      + ∑ z, B K i z * row (B K) z := by
  have u (z : X) : (∑ j, A K j z) = row (A K) z :=
    sum_congr rfl (fun j _ => h.valid.1 _ _)
  have f : (∑ j, ∑ z, A K i z * B K z j) =
      ∑ z, A K i z * row (B K) z := by
    rw [sum_comm]; simp only [← mul_sum,row]
  have g : (∑ j, ∑ z, B K i z * A K j z) =
      ∑ z, B K i z * row (A K) z := by
    rw [sum_comm]; simp only [← mul_sum,u]
  have t (j : X) :
      (row (A K) i - row (A K) j + row (B K) i + row (B K) j - 2) * B K i j =
      (row (A K) i + row (B K) i - 2) * B K i j -
        B K i j * row (A K) j + B K i j * row (B K) j := by ring
  simp only [delta,t,sum_add_distrib,sum_sub_distrib,f,g,← mul_sum]
  unfold row
  ring

private theorem total :
    (∑ i, ∑ j, delta K i j) = ∑ i, 2 * ((row (B K) i - 1) * row (B K) i) := by
  have left : (∑ i, ∑ z, A K i z * row (B K) z) =
      ∑ z, row (A K) z * row (B K) z := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← sum_mul]
    exact congrArg (· * row (B K) z) (sum_congr rfl (fun _ _ => h.valid.1 _ _))
  have right (C : X → X → ℤ) :
      (∑ i, ∑ z, B K i z * row C z) = ∑ z, row (B K) z * row C z := by
    rw [sum_comm]; simp only [← sum_mul,h.balance]
  simp only [sum_left h,sum_add_distrib,sum_sub_distrib,← mul_sum,left,right]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

private theorem rows_odd (sz : Fintype.card X + 1 = 2*n) (i : X) : row (B K) i % 2 = 1 := by
  have e (z : X) : 2*(if B K i z = 1 then (1:ℤ) else 0) = B K i z + 1 := by
    have u : Sign (B K i z) := h.valid.2 _ _ (by simp)
    rcases u with a|a <;> rw [a] <;> decide
  have u := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at u
  unfold row
  omega

variable [DecidableEq X]

def Cross (K : Two X → Two X → ℤ) (n : ℕ) : Prop :=
  ∀ i j, (pages K (B K i j) (false,i) (true,j)).card +
    (if B K i j = 1 then 1 else 2) ≤ n

private theorem pages_cross (sz : Fintype.card X + 1 = 2*n) (i j : X) :
    delta K i j =
    4 * ((pages K (B K i j) (false,i) (true,j)).card +
      (if B K i j = 1 then (1:ℤ) else 2) - n) := by
  have r : row K (false,i) = row (B K) i + row (A K) i := by
    simp only [row,Fintype.sum_prod_type,Fintype.sum_bool,B,A]
  have s : row K (true,j) = -row (A K) j + row (B K) j := by
    have t (z : X) : K (true,j) (false,z) = B K z j := h.valid.1 _ _
    unfold row
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [h.opposite,sum_neg_distrib,t,h.balance,row]
  have m : dot K (false,i) (true,j) =
      (∑ z, A K i z * B K z j) - (∑ z, B K i z * A K j z) := by
    have t (z : X) : K (true,j) (false,z) = B K z j := h.valid.1 _ _
    unfold dot
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [h.opposite,mul_neg,sum_neg_distrib,t,A,B]
    ring
  have v := four_pages h.valid (show (false,i) ≠ (true,j) by simp)
    (show K (false,i) (true,j) = B K i j by rfl)
  rw [m,r,s,h.diag,h.diag,Fintype.card_prod,Fintype.card_bool] at v
  have e : Sign (B K i j) := h.valid.2 _ _ (by simp)
  unfold delta
  rcases e with a|a <;> rw [a] at v ⊢ <;> norm_num at v ⊢ <;> omega

/-- All crossing edges must have exactly the maximum number of pages.
The result assumes no restriction on books with an internal spine. -/
theorem saturated (sz : Fintype.card X + 1 = 2*n) (ok : Cross K n) :
    (∀ i, row (B K) i = 1) ∧
    (∀ i j, row (A K) i = row (A K) j) ∧
    (∀ i j, (pages K (B K i j) (false,i) (true,j)).card +
       (if B K i j = 1 then 1 else 2) = n) := by
  have neg (i : X) (_ : i ∈ univ) (j : X) (_ : j ∈ univ) : delta K i j ≤ 0 := by
    rw [pages_cross h sz]
    have u := ok i j
    split <;> split at u <;> omega
  have left (i : X) (hi : i ∈ univ) : ∑ j, delta K i j ≤ 0 := sum_nonpos (neg i hi)
  have ge (i : X) (_ : i ∈ univ) : 0 ≤ 2 * ((row (B K) i - 1) * row (B K) i) := by
    apply mul_nonneg (by decide)
    rcases le_or_gt (row (B K) i) 0 with v|v
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) v
    exact mul_nonneg (by omega) (by omega)
  have z := total h
  have u := sum_nonpos left
  have v := sum_nonneg ge
  have ze : (∑ i, ∑ j, delta K i j) = 0 := by omega
  have zf := z.symm.trans ze
  have bet (i : X) : row (B K) i = 1 := by
    have e := (sum_eq_zero_iff_of_nonneg ge).mp zf i (mem_univ _)
    have w := rows_odd h sz i
    rcases mul_eq_zero.mp e with a|a
    · omega
    rcases mul_eq_zero.mp a with a|a <;> omega
  have ls (i : X) := (sum_eq_zero_iff_of_nonpos left).mp ze i (mem_univ _)
  have eq (i j : X) :=
    (sum_eq_zero_iff_of_nonpos (neg i (mem_univ _))).mp (ls i) j (mem_univ _)
  have same (i : X) :
      (∑ j, B K i j * row (A K) j) = row (A K) i := by
    have t := (sum_left h i).symm.trans (ls i)
    simp only [bet,mul_one] at t
    rw [show (∑ z, A K i z) = row (A K) i from rfl,
      show (∑ z, B K i z) = row (B K) i from rfl,bet] at t
    omega
  have sg (i j : X) : Sign (B K i j) := h.valid.2 _ _ (by simp)
  refine ⟨bet,fixed sg bet same,fun i j => ?_⟩
  have f := eq i j
  rw [pages_cross h sz] at f
  split <;> split at f <;> omega

/-- The two matrices commute. -/
theorem commute (sz : Fintype.card X + 1 = 2*n) (ok : Cross K n) (i j : X) :
    (∑ z, A K i z * B K z j) = ∑ z, B K i z * A K z j := by
  obtain ⟨bet,same,p⟩ := saturated h sz ok
  have e := pages_cross h sz i j
  have u := p i j
  have f : delta K i j = 0 := by split at e <;> split at u <;> omega
  unfold delta at f
  rw [bet,bet,same i j] at f
  have sy (z : X) : A K j z = A K z j := h.valid.1 _ _
  simp only [sy] at f
  linarith

end Book.Opposite

/-! ## OppositeRange -/

/-!
# Possible internal degrees in the two parts of order 127
-/

namespace Book.Opposite
open Finset
variable {X : Type} [Fintype X]

omit [Fintype X] in
private theorem even_sum (P : X → X → ℤ) (s : ∀ i j, P i j = P j i)
    (z : ∀ i, P i i = 0) (U : Finset X) : (2:ℤ) ∣ ∑ i ∈ U, ∑ j ∈ U, P i j := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [sum_insert hi,sum_insert hi,z,zero_add]
    have a : (∑ j ∈ U, ∑ k ∈ insert i U, P j k) =
        (∑ j ∈ U, P i j) + ∑ j ∈ U, ∑ k ∈ U, P j k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by rw [sum_insert hi,s j i])
    rw [a]
    omega

variable {K : Two X → Two X → ℤ} (h : Aligned K)

include h

private theorem parity (sz : Fintype.card X = 127) (x : X)
    (reg : ∀ i j, row (A K) i = row (A K) j) :
    row (A K) x % 4 = 2 := by
  classical
  let P (i j : X) : ℤ := if A K i j = 1 then 1 else 0
  have v : Valid (A K) :=
    ⟨fun _ _ => h.valid.1 _ _, fun i j ne => h.valid.2 _ _ (by simp [ne])⟩
  have z (i : X) : A K i i = 0 := h.diag _
  have e := even_sum P (fun i j => by simp only [P,v.1 i j])
    (fun i => by simp [P,z]) univ
  have eq (i : X) : 2*(∑ j, P i j) = row (A K) x + 126 := by
    rw [show 2*(∑ j, P i j) = _ from degree_eq v z i,reg i x,sz]
    ring
  have tot := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [← mul_sum,sum_const,card_univ,sz,nsmul_eq_mul] at tot
  omega

variable [DecidableEq X]

theorem bound (n : ℕ) (sz : Fintype.card X + 1 = 2*n)
    (ok : Bifold.Avoid K n) (x : X) :
    3 * (row (A K) x)^2 ≤ 2*(Fintype.card X:ℤ) - 2 := by
  obtain ⟨bet,reg,_⟩ := saturated h sz (fun i j => ok (false,i) (true,j) (by simp))
  let a := row (A K) x
  have whole (i : X) : row K (false,i) = a+1 := by
    unfold row
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change row (B K) i + row (A K) i = _
    rw [bet,reg i x,add_comm]
  have le (y : X) (_ : y ∈ univ) :
      dot K (false,x) (false,y) + 2*a*A K x y ≤
      if x=y then 2*(Fintype.card X:ℤ)-1 else 0 := by
    by_cases eq : x=y
    · subst y
      rw [ite_eq_left rfl,square_diag h.valid h.diag,
        show A K x x = 0 from h.diag _,mul_zero,add_zero]
      simp [Fintype.card_prod]
    have ne : (false,x) ≠ (false,y) := by simp [eq]
    have e := four_pages h.valid ne (rfl : K (false,x) (false,y) = K (false,x) (false,y))
    have f := ok (false,x) (false,y) ne
    rw [h.diag,h.diag,whole,whole,Fintype.card_prod,Fintype.card_bool] at e
    rw [ite_eq_right eq]
    unfold A
    rcases h.valid.2 _ _ ne with t|t <;> rw [t] at e f ⊢ <;> norm_num at e f ⊢ <;> omega
  have dots : (∑ y, dot K (false,x) (false,y)) = a*a + 1 := by
    have rowA (z : X) : (∑ y, K (false,y) (false,z)) = a := by
      rw [show a = row (A K) z from reg x z]
      exact sum_congr rfl fun y _ => h.valid.1 _ _
    have rowB (z : X) : (∑ y, K (false,y) (true,z)) = 1 := (h.balance z).trans (bet z)
    unfold dot
    rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [← mul_sum,rowA,rowB,mul_one,← sum_mul]
    change row (B K) x + row (A K) x * a = _
    rw [bet,add_comm]
  have f := sum_le_sum le
  rw [sum_add_distrib,dots,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ _)] at f
  change a*a+1 + 2*a*a ≤ _ at f
  change 3*a^2 ≤ _
  linarith

theorem choices_254 (sz : Fintype.card X = 127) (ok : Bifold.Avoid K 64) (x : X) :
    row (A K) x ∈ ([-6,-2,2,6] : List ℤ) := by
  have c : Fintype.card X + 1 = 2*64 := by omega
  have p := parity h sz x (saturated h c
    (fun i j => ok (false,i) (true,j) (by simp))).2.1
  have b := bound h 64 c ok x
  rw [sz] at b
  norm_num at b
  have lo : -9 ≤ row (A K) x := by by_contra! y; nlinarith
  have hi : row (A K) x ≤ 9 := by by_contra! y; nlinarith
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Book.Opposite
