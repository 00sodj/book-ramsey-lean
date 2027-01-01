import BookRamsey

/-! ## Complementary -/

/-!
# A necessary condition for consecutive book colourings

Two vertices are complementary if every other vertex sees them in
different colours. Such a pair forces equal colour classes and fixes
all within-class blue degrees. Every vertex of the whole graph has
one of two consecutive blue degrees.

The proof uses an integer Gram matrix. For a vertex of signed degree
r the diagonal is r − 1. An off-diagonal entry of the square records
four times the difference between the actual and permitted page counts.
-/

namespace Book.Complementary
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices other than the designated pair. -/
def outside (p q : V) : Finset V := (univ.erase p).erase q

theorem mem_outside {p q x : V} : x ∈ outside p q ↔ x ≠ p ∧ x ≠ q := by
  simp [outside, and_comm]

private theorem split_pair {p q : V} (hpq : p ≠ q) (f : V → ℤ) :
    ∑ x, f x = (∑ x ∈ outside p q, f x) + f p + f q := by
  have e := sum_erase_add _ f (mem_univ p)
  have e' := sum_erase_add _ f (show q ∈ univ.erase p by simp [hpq.symm])
  unfold outside
  omega

private theorem outside_size {p q : V} (hpq : p ≠ q) :
    ((outside p q).card : ℤ) + 2 = Fintype.card V := by
  have e := split_pair hpq (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at e
  omega

/-- The zero-diagonal sign matrix of the colouring. -/
def signed (c : V → V → Bool) (x y : V) : ℤ :=
  if x = y then 0 else val (c x y)

/-- The diagonal used in the Gram inequality. -/
def adjusted (c : V → V → Bool) (x y : V) : ℤ :=
  if x = y then row (signed c) x - 1 else val (c x y)

/-- A spine carries exactly as many pages as avoidance permits. -/
def Tight (c : V → V → Bool) (n : ℕ) (x y : V) : Prop :=
  (pages (adjusted c) (val (c x y)) x y).card + (if c x y then 1 else 2) = n

private structure Frame (K : V → V → ℤ) : Prop where
  valid : Valid K
  rows : ∀ x, row K x = 1 + 2 * K x x
  even : ∀ x, K x x % 2 = 0
  gram : ∀ x y, x ≠ y → dot K x y ≤ 0

private theorem off {c : V → V → Bool} {x y : V} (h : x ≠ y) :
    adjusted c x y = val (c x y) := by simp [adjusted, h]

private theorem get_frame {c : V → V → Bool} {n : ℕ}
    (order : Fintype.card V + 2 = 4*n) (symm : ∀ x y, c x y = c y x)
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) :
    Frame (adjusted c) := by
  have hv : Valid (adjusted c) := by
    constructor
    · intro x y
      by_cases h : x = y
      · subst y
        rfl
      rw [off h, off (Ne.symm h), symm]
    · intro x y h
      rw [off h]
      cases c x y <;> simp [Sign, val]
  have hraw : Valid (signed c) := by
    constructor
    · intro x y
      simp only [signed, symm x y, eq_comm (a := x) (b := y)]
    · intro x y h
      simpa [signed, adjusted, h] using hv.2 x y h
  have rows (x : V) : row (adjusted c) x = 1 + 2 * adjusted c x x := by
    have e (y : V) :
        adjusted c x y = signed c x y + if y = x then adjusted c x x else 0 := by
      by_cases h : y = x
      · subst y
        simp [signed]
      simp [signed, adjusted, h, Ne.symm h]
    calc
      row (adjusted c) x = row (signed c) x + adjusted c x x := by
        unfold row
        rw [sum_congr rfl (fun y _ => e y)]
        simp [sum_add_distrib]
      _ = _ := by simp [adjusted]; ring
  refine ⟨hv, rows, ?_, ?_⟩
  · intro x
    have e := degree_eq hraw (fun i => by simp [signed]) x
    simp only [adjusted, ↓reduceIte]
    omega
  · intro x y hxy
    rcases hv.2 x y hxy with h | h
    · have p : (pages (adjusted c) (-1) x y).card < n-1 := by
        by_contra! ht
        exact red ((contains_iff (K := adjusted c) (fun _ _ e => off e) false (n-1)).mpr
          ⟨x, y, hxy, h, ht⟩)
      have e := four_pages hv hxy h
      rw [rows, rows] at e
      omega
    · have p : (pages (adjusted c) 1 x y).card < n := by
        by_contra! ht
        exact blue ((contains_iff (K := adjusted c) (fun _ _ e => off e) true n).mpr
          ⟨x, y, hxy, h, ht⟩)
      have e := four_pages hv hxy h
      rw [rows, rows] at e
      omega

private theorem tight_of_dot {c : V → V → Bool} {n : ℕ}
    (order : Fintype.card V + 2 = 4*n) (h : Frame (adjusted c))
    {x y : V} (hne : x ≠ y) (he : dot (adjusted c) x y = 0) : Tight c n x y := by
  have e := four_pages h.valid hne (off (c := c) hne)
  rw [h.rows, h.rows, he] at e
  unfold Tight
  cases t : c x y <;> rw [t] at e <;> simp only [val, Bool.false_eq_true, ↓reduceIte] at * <;> omega

variable {K : V → V → ℤ} {p q : V}

private theorem diag_dot (h : Frame K) (x : V) :
    dot K x x = (Fintype.card V : ℤ) - 1 + K x x ^ 2 := by
  have e (z : V) : K x z * K x z = 1 + if z = x then K x x ^ 2 - 1 else 0 := by
    by_cases hz : z = x
    · subst z
      simp
      ring
    rcases h.valid.2 x z (Ne.symm hz) with f | f <;> norm_num [hz, f]
  unfold dot
  simp_rw [e]
  simp [sum_add_distrib]
  ring

private structure Split (K : V → V → ℤ) (p q : V) : Prop where
  balance : (∑ x ∈ outside p q, K p x) = 0
  pdiag : K p p = K p q - 1
  qdiag : K q q = K p q - 1
  mixed : ∀ x ∈ outside p q, dot K p x = 0 ∧ dot K q x = 0
  rows : ∀ x ∈ outside p q, (∑ z ∈ outside p q, K x z) = 1 + 2*K x x
  eigen : ∀ x ∈ outside p q, (∑ z ∈ outside p q, K x z * K p z) = K p x

private theorem split (h : Frame K) (hpq : p ≠ q)
    (opp : ∀ x ∈ outside p q, K q x = -K p x) : Split K p q := by
  let L := ∑ x ∈ outside p q, K p x
  have lq : (∑ x ∈ outside p q, K q x) = -L := by
    rw [sum_congr rfl opp, sum_neg_distrib]
  have dp : K p p = K p q + L - 1 := by
    have e := h.rows p
    unfold row at e
    rw [split_pair hpq] at e
    unfold L
    omega
  have dq : K q q = K p q - L - 1 := by
    have e := h.rows q
    unfold row at e
    rw [split_pair hpq, lq, h.valid.1 q p] at e
    omega
  have corr (x : V) (hx : x ∈ outside p q) :
      dot K p x + dot K q x = 2 * K p x * L := by
    have e : (∑ z ∈ outside p q, K q z * K x z) =
        -(∑ z ∈ outside p q, K p z * K x z) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z hz => by rw [opp z hz, neg_mul]
    unfold dot
    rw [split_pair hpq, split_pair hpq, e, dp, dq, h.valid.1 q p,
      h.valid.1 x p, h.valid.1 x q, opp x hx]
    ring
  have bound (x : V) (hx : x ∈ outside p q) : 2 * K p x * L ≤ 0 := by
    obtain ⟨xp,xq⟩ := mem_outside.mp hx
    rw [← corr x hx]
    exact add_nonpos (h.gram p x xp.symm) (h.gram q x xq.symm)
  have zero : L = 0 := by
    have e := sum_nonpos bound
    rw [← sum_mul, ← mul_sum] at e
    change 2 * L * L ≤ 0 at e
    nlinarith [sq_nonneg L]
  have mix (x : V) (hx : x ∈ outside p q) : dot K p x = 0 ∧ dot K q x = 0 := by
    obtain ⟨xp,xq⟩ := mem_outside.mp hx
    have e := corr x hx
    rw [zero, mul_zero] at e
    have a := h.gram p x xp.symm
    have b := h.gram q x xq.symm
    omega
  rw [zero, add_zero] at dp
  rw [zero, sub_zero] at dq
  refine ⟨zero, dp, dq, mix, ?_, ?_⟩
  · intro x hx
    have e := h.rows x
    unfold row at e
    rw [split_pair hpq, h.valid.1 x p, h.valid.1 x q, opp x hx] at e
    omega
  · intro x hx
    have e := (mix x hx).1
    unfold dot at e
    rw [split_pair hpq, dp, h.valid.1 x p, h.valid.1 x q, opp x hx] at e
    rw [sum_congr rfl (fun z _ => mul_comm (K x z) (K p z))]
    linear_combination e

omit [DecidableEq V] in
private theorem weighted (K : V → V → ℤ) (u : V → ℤ) (s : Finset V) :
    (∑ x ∈ s, ∑ y ∈ s, (1 + u x * u y) * dot K x y) =
      ∑ z, ((∑ x ∈ s, K x z)^2 + (∑ x ∈ s, K x z * u x)^2) := by
  have swap (f : V → V → V → ℤ) :
      (∑ x ∈ s, ∑ y ∈ s, ∑ z, f x y z) = ∑ z, ∑ x ∈ s, ∑ y ∈ s, f x y z := by
    calc
      _ = ∑ x ∈ s, ∑ z, ∑ y ∈ s, f x y z := sum_congr rfl (fun x _ => sum_comm)
      _ = _ := sum_comm
  simp only [dot, mul_sum]
  rw [swap]
  apply sum_congr rfl
  intro z _
  simp only [pow_two, sum_mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun x _ => sum_congr rfl fun y _ => by ring)

private def residual (K : V → V → ℤ) (p x y : V) : ℤ :=
  (1 + K p x * K p y) * dot K x y - if x = y then 2 * dot K x x else 0

private theorem residual_total (h : Frame K) (hpq : p ≠ q)
    (opp : ∀ x ∈ outside p q, K q x = -K p x) (s : Split K p q) :
    (∑ x ∈ outside p q, ∑ y ∈ outside p q, residual K p x y) =
      ∑ x ∈ outside p q, 2 * K x x * (K x x + 2) := by
  let T := outside p q
  let m : ℤ := T.card
  let energy := fun z : V =>
    (∑ x ∈ T, K x z)^2 + (∑ x ∈ T, K x z * K p x)^2
  have cp (x : V) (hx : x ∈ T) : K x p * K p x = 1 := by
    rw [h.valid.1 x p]
    rcases h.valid.2 p x (mem_outside.mp hx).1.symm with u | u <;> rw [u] <;> decide
  have ep : energy p = m^2 := by
    have a : (∑ x ∈ T, K x p) = 0 :=
      (sum_congr rfl fun x _ => h.valid.1 x p).trans s.balance
    unfold energy
    rw [a, sum_congr rfl cp]
    simp [m]
  have eq : energy q = m^2 := by
    have a : (∑ x ∈ T, K x q) = 0 := by
      calc
        _ = ∑ x ∈ T, -K p x := sum_congr rfl fun x hx => (h.valid.1 x q).trans (opp x hx)
        _ = 0 := by rw [sum_neg_distrib, s.balance, neg_zero]
    have b (x : V) (hx : x ∈ T) : K x q * K p x = -1 := by
      rw [h.valid.1 x q, opp x hx, neg_mul]
      exact congrArg Neg.neg (by rw [← cp x hx, h.valid.1 x p])
    unfold energy
    rw [a, sum_congr rfl b]
    simp [m]
  have en (x : V) (hx : x ∈ T) :
      energy x - 2 * dot K x x + 2 * m = 2 * K x x * (K x x + 2) := by
    have a : (∑ z ∈ T, K z x) = 1 + 2 * K x x :=
      (sum_congr rfl (fun z _ => h.valid.1 z x)).trans (s.rows x hx)
    have b : (∑ z ∈ T, K z x * K p z) = K p x :=
      (sum_congr rfl (fun z _ => by rw [h.valid.1 z x])).trans (s.eigen x hx)
    have count : m + 2 = Fintype.card V := outside_size hpq
    unfold energy
    rw [a, b, diag_dot h, ← count]
    rcases h.valid.2 p x (mem_outside.mp hx).1.symm with f | f <;> rw [f] <;> ring
  have diag : (∑ x ∈ T, ∑ y ∈ T, if x = y then 2 * dot K x x else 0) =
      ∑ x ∈ T, 2 * dot K x x := by
    apply sum_congr rfl
    intro x hx
    simp [hx]
  change (∑ x ∈ T, ∑ y ∈ T, residual K p x y) = ∑ x ∈ T, _
  simp only [residual, sum_sub_distrib]
  rw [diag, weighted]
  change (∑ z, energy z) - _ = _
  rw [split_pair hpq energy, ep, eq, ← sum_congr rfl en]
  conv_rhs => rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  change (∑ z ∈ T, energy z) + m^2 + m^2 - _ = _ + m * (2*m)
  ring

private theorem core_rigid (h : Frame K) (hpq : p ≠ q)
    (opp : ∀ x ∈ outside p q, K q x = -K p x) (s : Split K p q) :
    (∀ x ∈ outside p q, K x x = 0 ∨ K x x = -2) ∧
    (∀ x ∈ outside p q, ∀ y ∈ outside p q,
      x ≠ y → K p x = K p y → dot K x y = 0) := by
  have nonpos (x : V) (hx : x ∈ outside p q) (y : V) (hy : y ∈ outside p q) :
      residual K p x y ≤ 0 := by
    unfold residual
    by_cases e : x = y
    · subst y
      rcases h.valid.2 p x (mem_outside.mp hx).1.symm with t | t <;> rw [t] <;> simp
    simp only [e, ↓reduceIte, sub_zero]
    apply mul_nonpos_of_nonneg_of_nonpos _ (h.gram x y e)
    rcases h.valid.2 p x (mem_outside.mp hx).1.symm with a | a <;>
      rcases h.valid.2 p y (mem_outside.mp hy).1.symm with b | b <;> rw [a,b] <;> decide
  have nonneg (x : V) (_ : x ∈ outside p q) : 0 ≤ 2 * K x x * (K x x + 2) := by
    have he := h.even x
    by_cases hx : 0 ≤ K x x
    · exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have left (x : V) (hx : x ∈ outside p q) :
      ∑ y ∈ outside p q, residual K p x y ≤ 0 := sum_nonpos (nonpos x hx)
  have ht := residual_total h hpq opp s
  have h0 : (∑ x ∈ outside p q, ∑ y ∈ outside p q, residual K p x y) = 0 :=
    le_antisymm (sum_nonpos left) (ht.symm ▸ sum_nonneg nonneg)
  constructor
  · intro x hx
    have e := (sum_eq_zero_iff_of_nonneg nonneg).mp (ht.symm.trans h0) x hx
    rcases mul_eq_zero.mp e with z | z <;> omega
  · intro x hx y hy hne same
    have e := (sum_eq_zero_iff_of_nonpos left).mp h0 x hx
    have f := (sum_eq_zero_iff_of_nonpos (nonpos x hx)).mp e y hy
    simp only [residual, hne, ↓reduceIte, same] at f
    rcases h.valid.2 p y (mem_outside.mp hy).1.symm with z | z <;> rw [z] at f <;> omega

omit [DecidableEq V] in
private theorem dot_swap (K : V → V → ℤ) (x y : V) : dot K x y = dot K y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq V] in
private theorem apply_dot (h : Frame K) (x : V) (S : Finset V) (u : V → ℤ) :
    (∑ y ∈ S, dot K x y * u y) =
    ∑ z, K x z * ∑ y ∈ S, K z y * u y := by
  simp only [dot, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [h.valid.1 y z, mul_assoc]

private theorem signed_sum (h : Frame K)
    (opp : ∀ x ∈ outside p q, K q x = -K p x) (s : Split K p q)
    (hpq : p ≠ q) (x : V) (hx : x ∈ outside p q) :
    (∑ y ∈ outside p q, dot K x y * K p y) =
      (1 + 2 * ((outside p q).card : ℤ)) * K p x := by
  have a (z : V) (hz : z ∈ outside p q) : K p z * K p z = 1 := by
    rcases h.valid.2 p z (mem_outside.mp hz).1.symm with e | e <;> rw [e] <;> decide
  have b (z : V) (hz : z ∈ outside p q) : K q z * K p z = -1 := by
    rw [opp z hz, neg_mul, a z hz]
  have c (z : V) (hz : z ∈ outside p q) :
      K x z * (∑ y ∈ outside p q, K z y * K p y) = K x z * K p z := by
    rw [s.eigen z hz]
  rw [apply_dot h, split_pair hpq, sum_congr rfl c, s.eigen x hx,
    sum_congr rfl a, sum_congr rfl b, h.valid.1 x p, h.valid.1 x q, opp x hx]
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem gram_rows (h : Frame K) (hpq : p ≠ q)
    (opp : ∀ x ∈ outside p q, K q x = -K p x) (s : Split K p q)
    (diag : ∀ x, K x x = 0 ∨ K x x = -2)
    (g : ∀ x ∈ outside p q, ∀ y ∈ outside p q,
      x ≠ y → K p x = K p y → dot K x y = 0) (x : V) :
    ∑ y, dot K x y = 1 - 4 * K x x := by
  have m := outside_size hpq
  have e : dot K p q = -((outside p q).card : ℤ) + 2 * (K p q - 1) * K p q := by
    have b (z : V) (hz : z ∈ outside p q) : K p z * K q z = -1 := by
      rw [opp z hz]
      rcases h.valid.2 p z (mem_outside.mp hz).1.symm with f | f <;> rw [f] <;> decide
    unfold dot
    rw [split_pair hpq, sum_congr rfl b, sum_const, nsmul_eq_mul, h.valid.1 q p,
      s.pdiag,s.qdiag]
    ring
  rw [split_pair hpq]
  by_cases xp : x = p
  · subst x
    rw [sum_eq_zero (fun y hy => (s.mixed y hy).1), e, diag_dot h, s.pdiag]
    rcases h.valid.2 p q hpq with f | f <;> rw [f] <;> omega
  by_cases xq : x = q
  · subst x
    rw [sum_eq_zero (fun y hy => (s.mixed y hy).2), dot_swap K q p, e, diag_dot h, s.qdiag]
    rcases h.valid.2 p q hpq with f | f <;> rw [f] <;> omega
  have hx : x ∈ outside p q := mem_outside.mpr ⟨xp,xq⟩
  rw [dot_swap K x p, dot_swap K x q, (s.mixed x hx).1, (s.mixed x hx).2]
  have a (y : V) (hy : y ∈ outside p q) :
      dot K x y * K p x + dot K x y * K p y =
      if y = x then 2 * dot K x x * K p x else 0 := by
    by_cases he : y = x
    · subst y
      simp
      ring
    simp only [he, ↓reduceIte]
    by_cases f : K p x = K p y
    · rw [g x hx y hy (Ne.symm he) f]
      ring
    have r := h.valid.2 p x (Ne.symm xp)
    have t := h.valid.2 p y (mem_outside.mp hy).1.symm
    have b : K p y = -K p x := by unfold Sign at *; omega
    rw [b]
    ring
  have t := sum_congr rfl a
  rw [sum_add_distrib, ← sum_mul, signed_sum h opp s hpq x hx,
    sum_ite_eq', ite_eq_left hx, diag_dot h] at t
  rcases diag x with d | d <;>
    rcases h.valid.2 p x (Ne.symm xp) with w | w <;> rw [d,w] at t <;> omega

omit [DecidableEq V] in
private theorem eigen_diag (h : Frame K)
    (gr : ∀ x, ∑ y, dot K x y = 1 - 4 * K x x) (x : V) :
    ∑ y, K x y * K y y = -3 * K x x := by
  have e := apply_dot h x univ (fun _ => 1)
  simp only [mul_one, gr] at e
  change 1 - 4 * K x x = ∑ z, K x z * row K z at e
  simp_rw [h.rows, mul_add, mul_one, mul_left_comm (K x _) 2] at e
  rw [sum_add_distrib, ← mul_sum] at e
  have r := h.rows x
  unfold row at r
  omega

omit [DecidableEq V] in
private theorem different_dot (h : Frame K) (diag : ∀ x, K x x = 0 ∨ K x x = -2)
    (gr : ∀ x, ∑ y, dot K x y = 1 - 4 * K x x)
    {x y : V} (different : K x x ≠ K y y) : dot K x y = 0 := by
  have e := apply_dot h x univ (fun y => K y y)
  have b (z : V) : K x z * (∑ y, K z y * K y y) = -3 * (K x z * K z z) := by
    rw [eigen_diag h gr z]
    ring
  rw [sum_congr rfl (fun z _ => b z), ← mul_sum, eigen_diag h gr x] at e
  have eq : (∑ z, dot K x z * (K z z - K x x)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, e, gr]
    rcases diag x with d | d <;> rw [d] <;> decide
  have off (z : V) : x ≠ z → dot K x z ≤ 0 := h.gram x z
  have zero : dot K x y * (K y y - K x x) = 0 := by
    rcases diag x with d | d
    · have s (z : V) (_ : z ∈ univ) : 0 ≤ dot K x z * (K z z - K x x) := by
        by_cases f : x = z
        · subst z
          simp
        have t := diag z
        exact mul_nonneg_of_nonpos_of_nonpos (off z f) (by omega)
      exact (sum_eq_zero_iff_of_nonneg s).mp eq y (mem_univ y)
    · have s (z : V) (_ : z ∈ univ) : dot K x z * (K z z - K x x) ≤ 0 := by
        by_cases f : x = z
        · subst z
          simp
        have t := diag z
        exact mul_nonpos_of_nonpos_of_nonneg (off z f) (by omega)
      exact (sum_eq_zero_iff_of_nonpos s).mp eq y (mem_univ y)
  exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr different.symm)

omit [DecidableEq V] in
private theorem different_row (h : Frame K) (diag : ∀ x, K x x = 0 ∨ K x x = -2)
    (gr : ∀ x, ∑ y, dot K x y = 1 - 4 * K x x) (x : V) :
    (∑ y ∈ univ.filter (fun z => K x x ≠ K z z), K x y) = 0 := by
  have e (y : V) : K x y * K y y - K x y * K x x =
      (-2 - 2 * K x x) * (if K x x ≠ K y y then K x y else 0) := by
    rcases diag x with a | a <;> rcases diag y with b | b <;>
      rw [a,b] <;> norm_num <;> ring
  have t := sum_congr (s₁ := univ) rfl (fun y _ => e y)
  rw [sum_sub_distrib, eigen_diag h gr, ← sum_mul, ← mul_sum, ← sum_filter] at t
  have r := h.rows x
  unfold row at r
  rw [r] at t
  rcases diag x with a | a <;> rw [a] at t ⊢ <;> omega

/-- The two classes induced by the colour seen from p. -/
def part (c : V → V → Bool) (p q : V) (t : Bool) : Finset V :=
  (outside p q).filter (fun z => c p z = t)

/-- Blue neighbours of a vertex in a specified set of vertices. -/
def neighbours (c : V → V → Bool) (x : V) (U : Finset V) : Finset V :=
  (U.erase x).filter (fun z => c x z = true)

private theorem count_colour (c : V → V → Bool) (x : V) (t : Bool)
    (U : Finset V) (hx : x ∉ U) :
    2 * ((U.filter (fun z => c x z = t)).card : ℤ) =
      (U.card : ℤ) + val t * ∑ z ∈ U, adjusted c x z := by
  have e (z : V) (hz : z ∈ U) :
      (if c x z = t then (2 : ℤ) else 0) = 1 + val t * adjusted c x z := by
    have hxz : x ≠ z := fun he => hx (he ▸ hz)
    rw [off hxz]
    cases t <;> cases c x z <;> decide
  have a := sum_congr rfl e
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← mul_sum] at a
  linear_combination a

private theorem count_neighbours (c : V → V → Bool) (x : V) (U : Finset V)
    (hx : x ∈ U) :
    2 * ((neighbours c x U).card : ℤ) =
      (U.card : ℤ) - 1 + (∑ z ∈ U, adjusted c x z) - adjusted c x x := by
  have e := count_colour c x true (U.erase x) (by simp)
  have s := sum_erase_add _ (adjusted c x) hx
  have u := card_erase_add_one hx
  unfold neighbours
  simp only [val, ↓reduceIte, one_mul] at e
  omega

private theorem class_size {c : V → V → Bool} {n : ℕ}
    (order : Fintype.card V + 2 = 4*n) (hpq : p ≠ q)
    (s : Split (adjusted c) p q) (t : Bool) : (part c p q t).card + 2 = 2*n := by
  have a := count_colour c p t (outside p q) (by simp [mem_outside])
  rw [s.balance, mul_zero] at a
  have u := outside_size hpq
  unfold part
  omega

private theorem internal_sum {c : V → V → Bool} (s : Split (adjusted c) p q)
    (x : V) (hx : x ∈ outside p q) :
    (∑ z ∈ part c p q (c p x), adjusted c x z) = 1 + adjusted c x x := by
  have e (z : V) (hz : z ∈ outside p q) :
      (if c p z = c p x then 2 * adjusted c x z else 0) =
      adjusted c x z + adjusted c p x * (adjusted c x z * adjusted c p z) := by
    rw [off (mem_outside.mp hx).1.symm, off (mem_outside.mp hz).1.symm]
    cases c p z <;> cases c p x <;> simp [val] <;> ring
  have a := sum_congr rfl e
  rw [← sum_filter, ← mul_sum, sum_add_distrib, ← mul_sum, s.rows x hx, s.eigen x hx] at a
  have b : adjusted c p x * adjusted c p x = 1 := by
    rw [off (mem_outside.mp hx).1.symm]
    cases c p x <;> decide
  rw [b] at a
  unfold part
  omega

/-- The vertices whose blue degree differs from that of x. -/
def otherDegree (c : V → V → Bool) (x : V) : Finset V :=
  univ.filter (fun y => (neighbours c x univ).card ≠ (neighbours c y univ).card)

private theorem degree_eq_iff {c : V → V → Bool} (h : Frame (adjusted c)) (x y : V) :
    (neighbours c x univ).card = (neighbours c y univ).card ↔
      adjusted c x x = adjusted c y y := by
  have a := count_neighbours c x univ (mem_univ x)
  have b := count_neighbours c y univ (mem_univ y)
  have u := h.rows x
  have v := h.rows y
  unfold row at u v
  omega

/-- All conclusions hold for the original colouring, even if the loop
colours at p and q were chosen arbitrarily. -/
structure Rigid (c : V → V → Bool) (p q : V) (n : ℕ) : Prop where
  balanced : ∀ t, (part c p q t).card + 2 = 2*n
  degrees : ∀ x, (neighbours c x univ).card + 2 = 2*n ∨
    (neighbours c x univ).card + 1 = 2*n
  regular : ∀ x ∈ outside p q, (neighbours c x (part c p q (c p x))).card + 1 = n
  diag : ∀ x, adjusted c x x = 0 ∨ adjusted c x x = -2
  mixed : ∀ x ∈ outside p q, Tight c n p x ∧ Tight c n q x
  saturated : ∀ x ∈ outside p q, ∀ y ∈ outside p q, x ≠ y → c p x = c p y →
    Tight c n x y
  inner : ∀ x ∈ outside p q, ∀ y ∈ outside p q, x ≠ y → c p x = c p y →
    ∑ z ∈ outside p q, adjusted c x z * adjusted c y z = -2
  eigen : ∀ x, ∑ y, adjusted c x y * adjusted c y y = -3 * adjusted c x x
  across : ∀ x, ∀ y ∈ otherDegree c x, Tight c n x y
  half : ∀ x, 2 * (neighbours c x (otherDegree c x)).card = (otherDegree c x).card

/-- A complementary pair forces two equal parts and fixes both induced blue
degrees. Each spine joining a special vertex to an outside vertex or joining
two outside vertices of the same part has the maximum permitted book size. -/
theorem rigidity {c : V → V → Bool} {n : ℕ}
    (order : Fintype.card V + 2 = 4*n) (symm : ∀ x y, c x y = c y x)
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) (hpq : p ≠ q)
    (opposite : ∀ x, x ≠ p → x ≠ q → c p x ≠ c q x) : Rigid c p q n := by
  have h := get_frame order symm red blue
  have opp (x : V) (hx : x ∈ outside p q) : adjusted c q x = -adjusted c p x := by
    obtain ⟨xp,xq⟩ := mem_outside.mp hx
    rw [off xq.symm, off xp.symm]
    have e := opposite x xp xq
    cases a : c p x <;> cases b : c q x <;> simp [a, b, val] at e ⊢
  have s := split h hpq opp
  obtain ⟨d,g⟩ := core_rigid h hpq opp s
  have diag (x : V) : adjusted c x x = 0 ∨ adjusted c x x = -2 := by
    by_cases xp : x = p
    · rw [xp, s.pdiag]
      rcases h.valid.2 p q hpq with e | e <;> rw [e] <;> decide
    by_cases xq : x = q
    · rw [xq, s.qdiag]
      rcases h.valid.2 p q hpq with e | e <;> rw [e] <;> decide
    exact d x (mem_outside.mpr ⟨xp,xq⟩)
  have same (x : V) (hx : x ∈ outside p q) (y : V) (hy : y ∈ outside p q)
      (hxy : c p x = c p y) : adjusted c p x = adjusted c p y := by
    rw [off (mem_outside.mp hx).1.symm, off (mem_outside.mp hy).1.symm, hxy]
  have gr := gram_rows h hpq opp s diag g
  refine ⟨class_size order hpq s, ?_, ?_, diag, ?_, ?_, ?_, eigen_diag h gr, ?_, ?_⟩
  · intro x
    have e := count_neighbours c x univ (mem_univ x)
    rw [card_univ] at e
    have u := h.rows x
    unfold row at u
    rcases diag x with z | z <;> omega
  · intro x hx
    have e := count_neighbours c x (part c p q (c p x)) (mem_filter.mpr ⟨hx,rfl⟩)
    rw [internal_sum s x hx] at e
    have a := class_size order hpq s (c p x)
    omega
  · intro x hx
    obtain ⟨xp,xq⟩ := mem_outside.mp hx
    exact ⟨tight_of_dot order h xp.symm (s.mixed x hx).1,
      tight_of_dot order h xq.symm (s.mixed x hx).2⟩
  · intro x hx y hy hne he
    exact tight_of_dot order h hne (g x hx y hy hne (same x hx y hy he))
  · intro x hx y hy hne he
    have f := same x hx y hy he
    have e := g x hx y hy hne f
    unfold dot at e
    rw [split_pair hpq, h.valid.1 x p, h.valid.1 x q, h.valid.1 y p, h.valid.1 y q,
      opp x hx, opp y hy, f] at e
    rcases h.valid.2 p y (mem_outside.mp hy).1.symm with z | z <;> rw [z] at e <;> omega

  · intro x y hy
    have dxy := (mem_filter.mp hy).2
    have hne : x ≠ y := by
      intro he
      subst y
      exact dxy rfl
    exact tight_of_dot order h hne (different_dot h diag gr
      (mt (degree_eq_iff h x y).mpr dxy))
  · intro x
    have e : (∑ y ∈ otherDegree c x, adjusted c x y) = 0 := by
      unfold otherDegree
      simp_rw [ne_eq, degree_eq_iff h]
      exact different_row h diag gr x
    have hx : x ∉ otherDegree c x := by simp [otherDegree]
    have t := count_colour c x true (otherDegree c x) hx
    rw [e, mul_zero, add_zero] at t
    unfold neighbours
    rw [erase_eq_of_notMem hx]
    omega

end Book.Complementary

/-! ## ComplementaryBound -/

/-!
# Bounding the number of complementary pairs

Write k for the number of complementary pairs in a (B_{n-1},B_n)-free
colouring on 4n−2 vertices. For n ≥ 3 no two of them share a vertex.
The bounds proved here are

* k² + 4 ≤ 2n + 3k when n is even,
* k² + 2 ≤ 2n + k when n is odd.

When k is odd, stronger bounds are available.

* k² + 1 ≤ 2n + 2k when n is even,
* k² + 1 ≤ 2n when n is odd.

Each pair determines a sign vector. The Gram inequalities make every
odd product of such vectors balanced. Counting a triple of signs modulo
eight then determines all triangle products between the pairs.
-/

namespace Book.Complementary
open Finset

variable {V : Type} {c : V → V → Bool} {p q r : V} {n : ℕ}

/-- The two vertices see each other vertex in opposite colours. -/
def Opposite (c : V → V → Bool) (p q : V) : Prop :=
  p ≠ q ∧ ∀ z, z ≠ p → z ≠ q → c p z ≠ c q z

theorem Opposite.symm (h : Opposite c p q) : Opposite c q p :=
  ⟨h.1.symm, fun z hz ht => (h.2 z ht hz).symm⟩

variable [Fintype V] [DecidableEq V]

/-- Every endpoint of a complementary pair. -/
noncomputable def paired (c : V → V → Bool) : Finset V := by
  classical
  exact univ.filter (fun p => ∃ q, Opposite c p q)

omit [DecidableEq V] in
theorem mem_paired : p ∈ paired c ↔ ∃ q, Opposite c p q := by
  classical
  simp [paired]

/-- The number of unordered complementary pairs once uniqueness is known.
The theorem below proves that the division by two is exact. -/
noncomputable def pairCount (c : V → V → Bool) : ℕ := (paired c).card / 2

namespace Bound

private structure Avoids (c : V → V → Bool) (n : ℕ) : Prop where
  size : Fintype.card V + 2 = 4 * n
  lower : 3 ≤ n
  symm : ∀ x y, c x y = c y x
  red : ¬ Contains c false (n-1)
  blue : ¬ Contains c true n

private theorem Avoids.rigid (h : Avoids c n) (op : Opposite c p q) : Rigid c p q n :=
  rigidity h.size h.symm h.red h.blue op.1 op.2

private theorem Avoids.unique (h : Avoids c n) (u : Opposite c p q) (v : Opposite c p r) :
    q = r := by
  by_contra ne
  have t := ((h.rigid u).mixed r (mem_outside.mpr ⟨v.1.symm, Ne.symm ne⟩)).1
  have e : pages (adjusted c) (val (c p r)) p r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨_, hp, hr, ap, ar⟩ := mem_filter.mp hz
    simp only [adjusted, hp.symm, hr.symm, ↓reduceIte] at ap ar
    have no := v.2 z hp hr
    have eq := ap.trans ar.symm
    cases x : c p z <;> cases y : c r z <;> simp [x,y,val] at no eq
  unfold Tight at t
  rw [e, card_empty] at t
  have lo := h.lower
  split at t <;> omega

omit [Fintype V] [DecidableEq V] in
private noncomputable def mate (c : V → V → Bool) (x : V) : V := by
  classical
  exact if h : ∃ y, Opposite c x y then h.choose else x

omit [DecidableEq V] in
private theorem mate_spec (hx : p ∈ paired c) : Opposite c p (mate c p) := by
  classical
  have e := mem_paired.mp hx
  unfold mate
  rw [dite_eq_left e]
  exact e.choose_spec

omit [DecidableEq V] in
private theorem mate_mem (hx : p ∈ paired c) : mate c p ∈ paired c :=
  mem_paired.mpr ⟨p,(mate_spec hx).symm⟩

private theorem Avoids.mate_inv (h : Avoids c n) (hx : p ∈ paired c) :
    mate c (mate c p) = p :=
  h.unique (mate_spec (mate_mem hx)) (mate_spec hx).symm

private theorem Avoids.valid (h : Avoids c n) : Valid (adjusted c) := by
  constructor
  · intro x y
    by_cases e : x = y
    · subst y
      rfl
    simp [adjusted,e,Ne.symm e,h.symm x y]
  · intro x y e
    simp only [adjusted,e,↓reduceIte]
    cases c x y <;> simp [Sign,val]

private theorem adjusted_rows (c : V → V → Bool) (x : V) :
    row (adjusted c) x = 1 + 2 * adjusted c x x := by
  have e (y : V) :
      adjusted c x y = signed c x y + if y = x then adjusted c x x else 0 := by
    by_cases h : y = x
    · subst y
      simp [signed]
    simp [signed, adjusted, h, Ne.symm h]
  calc
    row (adjusted c) x = row (signed c) x + adjusted c x x := by
      unfold row
      rw [sum_congr rfl (fun y _ => e y)]
      simp [sum_add_distrib]
    _ = _ := by simp [adjusted]; ring

private theorem Avoids.zero (h : Avoids c n) (hne : p ≠ q) (t : Tight c n p q) :
    dot (adjusted c) p q = 0 := by
  have e := four_pages h.valid hne
    (show adjusted c p q = val (c p q) by simp [adjusted,hne])
  rw [adjusted_rows, adjusted_rows] at e
  unfold Tight at t
  have sz := h.size
  cases a : c p q <;> rw [a] at t e <;> simp only [val, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

private theorem Avoids.diag_dot (h : Avoids c n) (x : V) :
    dot (adjusted c) x x = (Fintype.card V : ℤ) - 1 + adjusted c x x ^ 2 := by
  have e (z : V) : adjusted c x z * adjusted c x z =
      1 + if z = x then adjusted c x x ^ 2 - 1 else 0 := by
    by_cases hz : z = x
    · subst z
      simp
      ring
    rcases h.valid.2 x z (Ne.symm hz) with f | f <;> norm_num [hz, f]
  unfold dot
  simp_rw [e]
  simp [sum_add_distrib]
  ring

private theorem Avoids.row_dot (h : Avoids c n) (r : Rigid c p q n) (x : V) :
    ∑ y, dot (adjusted c) x y = 1 - 4 * adjusted c x x := by
  let K := adjusted c
  have step (z : V) : (∑ y, K x z * K y z) = K x z + 2 * (K x z * K z z) := by
    have s : ∑ y, K y z = 1 + 2 * K z z :=
      (sum_congr rfl fun y _ => h.valid.1 y z).trans (adjusted_rows c z)
    rw [← mul_sum, s]
    ring
  change (∑ y, ∑ z, K x z * K y z) = _
  rw [sum_comm]
  simp_rw [step]
  rw [sum_add_distrib, ← mul_sum]
  change row (adjusted c) x + 2 * (∑ z, adjusted c x z * adjusted c z z) = _
  rw [adjusted_rows, r.eigen]
  ring

private def weight (c : V → V → Bool) (x y : V) : ℤ :=
  if x = y then 0 else ((Fintype.card V : ℤ) - 6 - 2 * adjusted c x x) * dot (adjusted c) x y

private theorem Avoids.degree_eq_count (h : Avoids c n) (x : V) :
    2 * ((neighbours c x univ).card : ℤ) = adjusted c x x + Fintype.card V := by
  have v : Valid (signed c) := by
    constructor
    · intro i j
      simp only [signed, h.symm i j, eq_comm (a := i) (b := j)]
    · intro i j h
      simp only [signed,h,↓reduceIte]
      cases c i j <;> simp [Sign,val]
  have e := degree_eq v (fun i => by simp [signed]) x
  have a : (∑ y, if signed c x y = 1 then (1 : ℤ) else 0) =
      ((neighbours c x univ).card : ℤ) := by
    have eq : univ.filter (fun y => signed c x y = 1) = neighbours c x univ := by
      ext y
      rw [mem_filter]
      by_cases hy : y = x
      · subst y
        simp [signed,neighbours]
      cases f : c x y <;> simp [neighbours,signed,hy,Ne.symm hy,f,val]
    rw [← sum_filter,eq]
    simp
  rw [a] at e
  simp only [adjusted,↓reduceIte]
  omega

private theorem Avoids.weight_symm (h : Avoids c n) (r : Rigid c p q n) (x y : V) :
    weight c x y = weight c y x := by
  by_cases e : x = y
  · subst y
    rfl
  have comm : dot (adjusted c) y x = dot (adjusted c) x y :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp only [weight,e,Ne.symm e,↓reduceIte,comm]
  by_cases d : adjusted c x x = adjusted c y y
  · rw [d]
  have diff : y ∈ otherDegree c x := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro sizes
    have a := h.degree_eq_count x
    have b := h.degree_eq_count y
    omega
  rw [h.zero e (r.across x y diff),mul_zero,mul_zero]

private theorem Avoids.weight_sum (h : Avoids c n) (r : Rigid c p q n) (x : V) :
    ∑ y, weight c x y = -((Fintype.card V : ℤ) - 6) * ((Fintype.card V : ℤ) - 2) := by
  have e : (∑ y, weight c x y) =
      ((Fintype.card V : ℤ) - 6 - 2 * adjusted c x x) *
      ((∑ y, dot (adjusted c) x y) - dot (adjusted c) x x) := by
    rw [← sum_erase_eq_sub (mem_univ x)]
    rw [mul_sum]
    rw [← sum_erase_add _ (weight c x) (mem_univ x)]
    have a : weight c x x = 0 := by simp [weight]
    rw [a,add_zero]
    exact sum_congr rfl fun y hy => by simp [weight,(mem_erase.mp hy).1.symm]
  rw [e,h.row_dot r,h.diag_dot]
  rcases r.diag x with d | d <;> rw [d] <;> ring

private theorem Avoids.odd (h : Avoids c n) (r : Rigid c p q n) (u : V → ℤ)
    (flip : ∀ x y, weight c x y ≠ 0 → u y = -u x) : (∑ x, u x) = 0 := by
  have a (x y : V) : weight c x y * u x = -(weight c y x * u y) := by
    rw [h.weight_symm r y x]
    by_cases e : weight c x y = 0
    · simp [e]
    rw [flip x y e]
    ring
  have t : (∑ x, ∑ y, weight c x y * u x) = -(∑ x, ∑ y, weight c x y * u x) := by
    conv_rhs => rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun y _ => a x y)
  have zero : (∑ x, ∑ y, weight c x y * u x) = 0 := by omega
  simp only [← sum_mul, h.weight_sum r, ← mul_sum] at zero
  have sz := h.size
  have hn := h.lower
  exact (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by omega) (by omega))

private noncomputable def label (c : V → V → Bool) (x z : V) : ℤ :=
  if z = x then -1 else if z = mate c x then 1 else val (c x z)

private theorem label_sign (c : V → V → Bool) (x z : V) : Sign (label c x z) := by
  unfold label
  split
  · exact Or.inl rfl
  split
  · exact Or.inr rfl
  cases c x z <;> simp [Sign,val]

private theorem label_self (c : V → V → Bool) (x : V) : label c x x = -1 := by
  simp [label]

private theorem label_mate (hx : p ∈ paired c) : label c p (mate c p) = 1 := by
  simp [label,(mate_spec hx).1.symm]

private theorem label_else (hz : r ∈ outside p (mate c p)) :
    label c p r = val (c p r) := by
  obtain ⟨u,v⟩ := mem_outside.mp hz
  simp [label,u,v]

private theorem Avoids.flips (h : Avoids c n) (hx : p ∈ paired c)
    (x y : V) (e : weight c x y ≠ 0) : label c p y = -label c p x := by
  have op := mate_spec hx
  have r := h.rigid op
  have ne : x ≠ y := by
    intro f
    exact e (by simp [weight,f])
  have d : dot (adjusted c) x y ≠ 0 := by
    intro f
    exact e (by simp [weight,f])
  have d' : dot (adjusted c) y x ≠ 0 := by
    rw [show dot (adjusted c) y x = dot (adjusted c) x y from
      sum_congr rfl fun _ _ => mul_comm _ _]
    exact d
  by_cases xp : x = p
  · subst x
    by_cases ym : y = mate c p
    · rw [ym,label_mate hx,label_self]
      decide
    exact False.elim (d (h.zero ne (r.mixed y (mem_outside.mpr ⟨ne.symm,ym⟩)).1))
  by_cases yp : y = p
  · subst y
    by_cases xm : x = mate c p
    · rw [xm,label_mate hx,label_self]
    exact False.elim (d' (h.zero ne.symm (r.mixed x (mem_outside.mpr ⟨ne,xm⟩)).1))
  by_cases xm : x = mate c p
  · subst x
    exact False.elim (d (h.zero ne (r.mixed y (mem_outside.mpr ⟨yp,ne.symm⟩)).2))
  by_cases ym : y = mate c p
  · subst y
    exact False.elim (d' (h.zero ne.symm (r.mixed x (mem_outside.mpr ⟨xp,ne⟩)).2))
  have a : x ∈ outside p (mate c p) := mem_outside.mpr ⟨xp,xm⟩
  have b : y ∈ outside p (mate c p) := mem_outside.mpr ⟨yp,ym⟩
  have off : c p x ≠ c p y := fun f => d (h.zero ne (r.saturated x a y b ne f))
  rw [label_else a,label_else b]
  cases u : c p x <;> cases v : c p y <;> simp [u,v,val] at off ⊢

private theorem Avoids.balanced (h : Avoids c n) (hx : p ∈ paired c) :
    ∑ z, label c p z = 0 :=
  h.odd (h.rigid (mate_spec hx)) _ (h.flips hx)

private theorem Avoids.reverse (h : Avoids c n) (hx : p ∈ paired c) (z : V) :
    label c (mate c p) z = -label c p z := by
  have op := mate_spec hx
  by_cases hp : z = p
  · subst z
    rw [label_self]
    simp [label,h.mate_inv hx,op.1]
  by_cases hq : z = mate c p
  · subst z
    rw [label_self,label_mate hx]
  have e := op.2 z hp hq
  simp only [label,h.mate_inv hx,hp,hq,↓reduceIte]
  cases a : c p z <;> cases b : c (mate c p) z <;> simp [a,b,val] at e ⊢

/-- The disjointness test only needs to check one endpoint. -/
private def Apart (c : V → V → Bool) (x y : V) : Prop := y ≠ x ∧ y ≠ mate c x

private theorem Avoids.back (h : Avoids c n) (_hx : p ∈ paired c) (hy : q ∈ paired c)
    (e : Apart c p q) : Apart c q p := by
  refine ⟨e.1.symm,?_⟩
  intro he
  exact e.2 (by rw [he,h.mate_inv hy])

private theorem Avoids.anti (h : Avoids c n) (hx : p ∈ paired c) (hy : q ∈ paired c)
    (e : Apart c p q) : label c q (mate c p) = -label c q p := by
  have a := h.back hx hy e
  have t : mate c p ≠ mate c q := by
    intro f
    have eq := congrArg (mate c) f
    rw [h.mate_inv hx, h.mate_inv hy] at eq
    exact e.1 eq.symm
  rw [label_else (mem_outside.mpr ⟨e.2.symm,t⟩), label_else (mem_outside.mpr a),
    h.symm q (mate c p), h.symm q p]
  have v := (mate_spec hx).2 q e.1 e.2
  cases u : c p q <;> cases w : c (mate c p) q <;> simp [u,w,val] at v ⊢

private theorem expand (hx : p ∈ paired c) (f : V → ℤ) :
    (∑ z, adjusted c p z * f z) =
      (∑ z, label c p z * f z) + (adjusted c p p + 1) * f p +
        (adjusted c p (mate c p) - 1) * f (mate c p) := by
  have a (z : V) : adjusted c p z * f z = label c p z * f z +
      (if z = p then (adjusted c p p + 1) * f p else 0) +
      (if z = mate c p then (adjusted c p (mate c p)-1) * f (mate c p) else 0) := by
    by_cases hp : z = p
    · subst z
      rw [label_self]
      simp only [(mate_spec hx).1,↓reduceIte]
      ring
    by_cases hm : z = mate c p
    · subst z
      rw [label_mate hx]
      simp only [hp,↓reduceIte]
      ring
    simp [adjusted,label,hp,Ne.symm hp,hm]
  rw [sum_congr rfl (fun z _ => a z)]
  simp [sum_add_distrib]

private theorem Avoids.expand_anti (h : Avoids c n) (hx : p ∈ paired c)
    (f : V → ℤ) (anti : f (mate c p) = -f p) :
    (∑ z, adjusted c p z * f z) = (∑ z, label c p z * f z) + f p := by
  have e := expand hx (fun _ => 1)
  simp only [mul_one,h.balanced hx] at e
  have u := adjusted_rows c p
  unfold row at u
  have d : adjusted c p p = adjusted c p (mate c p)-1 := by omega
  rw [expand hx, anti, d]
  ring

private theorem Avoids.corr (h : Avoids c n) (hx : p ∈ paired c) (hy : q ∈ paired c)
    (e : Apart c p q) : dot (label c) p q = -2 * val (c p q) := by
  have op := mate_spec hx
  have z := h.zero e.1.symm ((h.rigid op).mixed q (mem_outside.mpr e)).1
  have f : adjusted c q (mate c p) = -adjusted c q p := by
    have v := op.2 q e.1 e.2
    simp only [adjusted,e.1,e.2,↓reduceIte,h.symm q (mate c p),h.symm q p]
    cases a : c p q <;> cases b : c (mate c p) q <;> simp [a,b,val] at v ⊢
  unfold dot at z ⊢
  rw [h.expand_anti hx (adjusted c q) f, sum_congr rfl (fun t _ =>
    mul_comm (label c p t) (adjusted c q t)),
    h.expand_anti hy (label c p) (h.anti hy hx (h.back hx hy e)),
    sum_congr rfl (fun t _ => mul_comm (label c q t) (label c p t)),
    label_else (mem_outside.mpr e), h.valid.1 q p] at z
  rw [show adjusted c p q = val (c p q) by simp [adjusted,e.1.symm]] at z
  omega

private def paritySign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

private theorem parity_sign (n : ℕ) : Sign (paritySign n) := by
  unfold paritySign
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem sign_sq {x : ℤ} (hx : Sign x) : x * x = 1 := by
  rcases hx with h | h <;> rw [h] <;> decide

private theorem sign_val (t : Bool) : Sign (val t) := by
  cases t <;> simp [val,Sign]

private theorem Avoids.triangle (h : Avoids c n)
    (hp : p ∈ paired c) (hq : q ∈ paired c) (hr : r ∈ paired c)
    (pq : Apart c p q) (pr : Apart c p r) (qr : Apart c q r) :
    val (c p q) * val (c p r) * val (c q r) = paritySign n := by
  have tr : ∑ z, label c p z * label c q z * label c r z = 0 := by
    apply h.odd (h.rigid (mate_spec hp))
    intro x y f
    rw [h.flips hp x y f,h.flips hq x y f,h.flips hr x y f]
    ring
  have e (z : V) : (1 : ℤ) + label c p z + label c q z + label c r z +
      label c p z * label c q z + label c p z * label c r z +
      label c q z * label c r z + label c p z * label c q z * label c r z =
      if label c p z = 1 ∧ label c q z = 1 ∧ label c r z = 1 then 8 else 0 := by
    rcases label_sign c p z with a | a <;>
      rcases label_sign c q z with b | b <;>
        rcases label_sign c r z with f | f <;> rw [a,b,f] <;> decide
  have t := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  have u := h.corr hp hq pq
  have v := h.corr hp hr pr
  have w := h.corr hq hr qr
  unfold dot at u v w
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    h.balanced hp,h.balanced hq,h.balanced hr,u,v,w,tr] at t
  rw [← sum_filter, sum_const,nsmul_eq_mul] at t
  have order := h.size
  cases a : c p q <;> cases b : c p r <;> cases f : c q r <;>
    rw [a,b,f] at t <;> simp only [val,Bool.false_eq_true,↓reduceIte] at t ⊢ <;>
    unfold paritySign <;> split <;> omega

private noncomputable def orient (c : V → V → Bool) (n : ℕ) (p x : V) : ℤ :=
  if x = p then paritySign n else
    if x = mate c p then -paritySign n else val (c p x)

private theorem orient_sign (c : V → V → Bool) (n : ℕ) (p x : V) :
    Sign (orient c n p x) := by
  unfold orient
  split
  · exact parity_sign n
  split
  · rcases parity_sign n with a | a <;> rw [a] <;> simp [Sign]
  exact sign_val _

private theorem Avoids.neg_orient (h : Avoids c n) (hp : p ∈ paired c) {x : V}
    (hx : x ∈ paired c) : orient c n p (mate c x) = -orient c n p x := by
  by_cases e : x = p
  · subst x
    simp [orient,(mate_spec hp).1.symm]
  by_cases f : x = mate c p
  · subst x
    simp [orient,h.mate_inv hp,(mate_spec hp).1.symm]
  have a := h.back hp hx ⟨e,f⟩
  have b : mate c x ≠ mate c p := by
    intro he
    have t := congrArg (mate c) he
    rw [h.mate_inv hx,h.mate_inv hp] at t
    exact e t
  simp only [orient,e,f,a.2.symm,b,↓reduceIte]
  have t := h.anti hx hp a
  rw [label_else (mem_outside.mpr ⟨a.2.symm,b⟩),label_else (mem_outside.mpr ⟨e,f⟩)] at t
  exact t

private theorem Avoids.anchor (_h : Avoids c n) (hp : p ∈ paired c)
    {x : V} (a : Apart c p x) :
    orient c n p p * val (c p x) * orient c n p x = paritySign n ∧
    orient c n p (mate c p) * val (c (mate c p) x) * orient c n p x = paritySign n := by
  have t := (mate_spec hp).2 x a.1 a.2
  simp only [orient,a.1,a.2,(mate_spec hp).1.symm,↓reduceIte]
  cases f : c p x <;> cases g : c (mate c p) x <;>
    simp [f,g,val] at t ⊢

private theorem Avoids.oriented (h : Avoids c n) (hp : p ∈ paired c) {x y : V}
    (hx : x ∈ paired c) (hy : y ∈ paired c) (a : Apart c x y) :
    orient c n p x * val (c x y) * orient c n p y = paritySign n := by
  by_cases e : x = p
  · subst x
    exact (h.anchor hp a).1
  by_cases f : x = mate c p
  · subst x
    have b := a.2
    rw [h.mate_inv hp] at b
    exact (h.anchor hp (x := y) ⟨b,a.1⟩).2
  have px : Apart c p x := ⟨e,f⟩
  by_cases g : y = p
  · subst y
    rw [h.symm x p, mul_comm, mul_comm (orient c n p x), ← mul_assoc]
    exact (h.anchor hp px).1
  by_cases j : y = mate c p
  · subst y
    rw [h.symm x (mate c p), mul_comm, mul_comm (orient c n p x), ← mul_assoc]
    exact (h.anchor hp px).2
  simp only [orient,e,f,g,j,↓reduceIte]
  rw [mul_right_comm]
  exact h.triangle hp hx hy px ⟨g,j⟩ a

private noncomputable def vec (c : V → V → Bool) (n : ℕ) (p x z : V) : ℤ :=
  orient c n p x * label c x z

private theorem Avoids.vec_mate (h : Avoids c n) (hp : p ∈ paired c) {x : V}
    (hx : x ∈ paired c) : vec c n p (mate c x) = vec c n p x := by
  funext z
  simp only [vec,h.neg_orient hp hx,h.reverse hx,neg_mul_neg]

private theorem vec_norm (c : V → V → Bool) (n : ℕ) (p x : V) :
    dot (vec c n p) x x = Fintype.card V := by
  have e (z : V) : vec c n p x z * vec c n p x z = 1 := by
    unfold vec
    rw [mul_mul_mul_comm, sign_sq (orient_sign c n p x),sign_sq (label_sign c x z),mul_one]
  unfold dot
  simp_rw [e]
  simp

private theorem Avoids.vec_dot (h : Avoids c n) (hp : p ∈ paired c) {x y : V}
    (hx : x ∈ paired c) (hy : y ∈ paired c) (a : Apart c x y) :
    dot (vec c n p) x y = -2 * paritySign n := by
  have e (z : V) : vec c n p x z * vec c n p y z =
      orient c n p x * orient c n p y * (label c x z * label c y z) := by
    unfold vec
    ring
  unfold dot
  simp_rw [e]
  rw [← mul_sum]
  change _ * dot (label c) x y = _
  rw [h.corr hx hy a,← h.oriented hp hx hy a]
  ring

private theorem sum_two {x : V} (hx : x ∈ paired c) (f : V → ℤ) (u v : ℤ)
    (e₁ : f x = u) (e₂ : f (mate c x) = u)
    (e₃ : ∀ y ∈ paired c, Apart c x y → f y = v) :
    ∑ y ∈ paired c, f y = 2*u + (((paired c).card : ℤ) - 2)*v := by
  have g (y : V) (hy : y ∈ paired c) :
      f y = v + (if y = x then u-v else 0) + if y = mate c x then u-v else 0 := by
    by_cases a : y = x
    · subst y
      simp [e₁,(mate_spec hx).1]
    by_cases b : y = mate c x
    · subst y
      simp [e₂,a]
    simp [e₃ y hy ⟨a,b⟩,a,b]
  rw [sum_congr rfl g]
  simp only [sum_add_distrib,sum_ite_eq',hx,mate_mem hx,↓reduceIte,sum_const,nsmul_eq_mul]
  ring

private theorem Avoids.on_pair (h : Avoids c n) (hp : p ∈ paired c) {x : V}
    (hx : x ∈ paired c) :
    (∑ y ∈ paired c, vec c n p y x)^2 =
      (-2 + (((paired c).card : ℤ) - 2)*paritySign n)^2 := by
  have a : vec c n p x x * orient c n p x = -1 := by
    unfold vec
    rw [label_self,mul_right_comm,sign_sq (orient_sign c n p x),one_mul]
  have b : vec c n p (mate c x) x * orient c n p x = -1 := by
    rw [h.vec_mate hp hx,a]
  have d (y : V) (hy : y ∈ paired c) (e : Apart c x y) :
      vec c n p y x * orient c n p x = paritySign n := by
    unfold vec
    rw [label_else (mem_outside.mpr (h.back hx hy e))]
    exact h.oriented hp hy hx (h.back hx hy e)
  have z := sum_two hx (fun y => vec c n p y x * orient c n p x) (-1) (paritySign n) a b d
  rw [← sum_mul, show (2:ℤ)*(-1) = -2 by decide] at z
  rw [← z, mul_pow, pow_two (orient c n p x), sign_sq (orient_sign c n p x),mul_one]

private theorem Avoids.all_energy (h : Avoids c n) (hp : p ∈ paired c) :
    (∑ z, (∑ x ∈ paired c, vec c n p x z)^2) =
      ((paired c).card : ℤ) * (2 * Fintype.card V +
        (((paired c).card : ℤ) - 2) * (-2 * paritySign n)) := by
  have swap (f : V → V → V → ℤ) :
      (∑ z, ∑ x ∈ paired c, ∑ y ∈ paired c, f x y z) =
      ∑ x ∈ paired c, ∑ y ∈ paired c, ∑ z, f x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have a (x : V) (hx : x ∈ paired c) :
      (∑ y ∈ paired c, dot (vec c n p) x y) =
        2 * Fintype.card V + (((paired c).card : ℤ) - 2) * (-2 * paritySign n) := by
    apply sum_two hx
    · exact vec_norm c n p x
    · unfold dot
      rw [h.vec_mate hp hx]
      exact vec_norm c n p x
    · exact fun _ hy e => h.vec_dot hp hx hy e
  simp only [pow_two,sum_mul_sum]
  rw [swap]
  change (∑ x ∈ paired c, ∑ y ∈ paired c, dot (vec c n p) x y) = _
  rw [sum_congr rfl a, sum_const, nsmul_eq_mul]

private theorem Avoids.estimate (h : Avoids c n) (hp : p ∈ paired c) :
    (-2 + (((paired c).card : ℤ) - 2)*paritySign n)^2 ≤
      2 * Fintype.card V + (((paired c).card : ℤ) - 2) * (-2 * paritySign n) := by
  have e : (∑ z ∈ paired c, (∑ x ∈ paired c, vec c n p x z)^2) ≤
      ∑ z, (∑ x ∈ paired c, vec c n p x z)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [h.all_energy hp, sum_congr rfl (fun x hx => h.on_pair hp hx),
    sum_const, nsmul_eq_mul] at e
  have pos : 0 < ((paired c).card : ℤ) := by
    exact_mod_cast card_pos.mpr (show (paired c).Nonempty from ⟨p,hp⟩)
  exact le_of_mul_le_mul_left e pos

private theorem Avoids.cancel (h : Avoids c n) (f : V → ℤ)
    (anti : ∀ x ∈ paired c, f (mate c x) = -f x) :
    ∑ x ∈ paired c, f x = 0 := by
  have t : (∑ x ∈ paired c, f (mate c x)) =
      ∑ x ∈ paired c, f x := by
    apply sum_bij (fun x _ => mate c x)
    · exact fun _ hx => mate_mem hx
    · intro x hx y hy f
      have a := congrArg (mate c) f
      rw [h.mate_inv hx,h.mate_inv hy] at a
      exact a
    · exact fun y hy => ⟨mate c y,mate_mem hy,h.mate_inv hy⟩
    · exact fun _ _ => rfl
  rw [sum_congr rfl anti, sum_neg_distrib] at t
  omega

private theorem Avoids.even (h : Avoids c n) (hp : p ∈ paired c) :
    (paired c).card = 2 * pairCount c := by
  have t := h.cancel (orient c n p) fun _ hx => h.neg_orient hp hx
  have e (x : V) : (if orient c n p x = 1 then (2 : ℤ) else 0) = 1 + orient c n p x := by
    rcases orient_sign c n p x with a | a <;> rw [a] <;> decide
  have z := sum_congr (s₁ := paired c) rfl (fun x _ => e x)
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at z
  unfold pairCount
  omega

/-- The sum over both endpoints of each pair is twice a sum of k signs. -/
private theorem Avoids.odd_floor (h : Avoids c n) (hp : p ∈ paired c)
    (odd : pairCount c % 2 = 1) (z : V) :
    4 ≤ (∑ x ∈ paired c, vec c n p x z)^2 := by
  have a := h.cancel (orient c n p) fun _ hx => h.neg_orient hp hx
  have b := h.cancel (fun x => label c x z) fun _ hx => h.reverse hx z
  have e (x : V) :
      (if orient c n p x = 1 ∧ label c x z = 1 then (4 : ℤ) else 0) =
      1 + orient c n p x + label c x z + vec c n p x z := by
    unfold vec
    rcases orient_sign c n p x with s | s <;>
      rcases label_sign c x z with t | t <;> rw [s,t] <;> decide
  have t := sum_congr (s₁ := paired c) rfl (fun x _ => e x)
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_const,nsmul_eq_mul,h.even hp,a,b] at t
  have u : (∑ x ∈ paired c, vec c n p x z) ≤ -2 ∨
      2 ≤ ∑ x ∈ paired c, vec c n p x z := by omega
  rcases u with d | d <;> nlinarith only [d]

private theorem Avoids.odd_estimate (h : Avoids c n)
    (odd : pairCount c % 2 = 1) :
    2 * (pairCount c:ℤ) * ((pairCount c:ℤ)-1-paritySign n) ≤ Fintype.card V := by
  obtain ⟨p,hp⟩ : (paired c).Nonempty := by
    rw [← card_pos]
    unfold pairCount at odd
    omega
  by_cases one : pairCount c = 1
  · have sz := h.size
    have lo := h.lower
    rcases parity_sign n with e | e <;> rw [one,e] <;> norm_num
    omega
  let A := (-2 + (((paired c).card : ℤ) - 2)*paritySign n)^2
  have t : (∑ z : V, (4 + if z ∈ paired c then A-4 else 0)) ≤
      ∑ z, (∑ x ∈ paired c, vec c n p x z)^2 := by
    apply sum_le_sum
    intro z _
    by_cases u : z ∈ paired c
    · rw [ite_eq_left u, h.on_pair hp u]
      unfold A
      ring_nf
      exact le_rfl
    rw [ite_eq_right u,add_zero]
    exact h.odd_floor hp odd z
  rw [h.all_energy hp,sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul] at t
  have filter : univ.filter (fun x => x ∈ paired c) = paired c := by ext; simp
  unfold A at t
  rw [filter,h.even hp] at t
  push_cast at t
  apply le_of_mul_le_mul_left _ (show 0 < (4:ℤ)*((pairCount c:ℤ)-1) by omega)
  rcases parity_sign n with e | e <;> rw [e] at t ⊢ <;> linarith only [t]

end Bound
open _root_.Book.Complementary.Bound

/-- The endpoints form a matching, with a different size bound in each parity.
In particular at least one vertex has no complementary partner. -/
structure PairBounds (c : V → V → Bool) (n : ℕ) : Prop where
  unique : ∀ p q r, Opposite c p q → Opposite c p r → q = r
  endpoints : (paired c).card = 2 * pairCount c
  even_bound : n % 2 = 0 → (pairCount c)^2 + 4 ≤ 2*n + 3*pairCount c
  odd_bound : n % 2 = 1 → (pairCount c)^2 + 2 ≤ 2*n + pairCount c
  odd_count_even_n : pairCount c % 2 = 1 → n % 2 = 0 →
    (pairCount c)^2 + 1 ≤ 2*n + 2*pairCount c
  odd_count_odd_n : pairCount c % 2 = 1 → n % 2 = 1 →
    (pairCount c)^2 + 1 ≤ 2*n
  unpaired : ∃ x, ∀ y, ¬ Opposite c x y

/-- An upper bound on all complementary pairs in an arbitrary extremal colouring. -/
theorem pair_bound
    (order : Fintype.card V + 2 = 4*n) (lower : 3 ≤ n)
    (symm : ∀ x y, c x y = c y x)
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) :
    PairBounds c n := by
  let h : Avoids c n := ⟨order,lower,symm,red,blue⟩
  have endpoints : (paired c).card = 2 * pairCount c := by
    by_cases ne : (paired c).Nonempty
    · obtain ⟨x,hx⟩ := ne
      exact h.even hx
    simp [pairCount,not_nonempty_iff_eq_empty.mp ne]
  have est : (-2 + (2 * (pairCount c : ℤ) - 2)*paritySign n)^2 ≤
      2 * Fintype.card V + (2 * (pairCount c : ℤ) - 2) * (-2 * paritySign n) := by
    by_cases ne : (paired c).Nonempty
    · obtain ⟨x,hx⟩ := ne
      have t := h.estimate hx
      rw [endpoints] at t
      push_cast at t
      exact t
    have zero : pairCount c = 0 := by simp [pairCount,not_nonempty_iff_eq_empty.mp ne]
    rw [zero]
    rcases parity_sign n with e | e <;> rw [e] <;> norm_num <;> omega
  have size : (Fintype.card V : ℤ) + 2 = 4*(n:ℤ) := by omega
  have even_b (e : n % 2 = 0) : (pairCount c)^2 + 4 ≤ 2*n + 3*pairCount c := by
    rw [show paritySign n = 1 by simp [paritySign,e]] at est
    have b : (pairCount c:ℤ)^2 + 4 ≤ 2*(n:ℤ) + 3*(pairCount c:ℤ) := by nlinarith
    exact_mod_cast b
  have odd_b (e : n % 2 = 1) : (pairCount c)^2 + 2 ≤ 2*n + pairCount c := by
    rw [show paritySign n = -1 by simp [paritySign,e]] at est
    have b : (pairCount c:ℤ)^2 + 2 ≤ 2*(n:ℤ) + (pairCount c:ℤ) := by nlinarith
    exact_mod_cast b
  refine ⟨fun _ _ _ => h.unique,endpoints,even_b,odd_b,?_,?_,?_⟩
  · intro odd e
    have t := h.odd_estimate odd
    rw [show paritySign n = 1 by simp [paritySign,e]] at t
    have b : (pairCount c:ℤ)^2 + 1 ≤ 2*(n:ℤ) + 2*(pairCount c:ℤ) := by linarith only [t,size]
    exact_mod_cast b
  · intro odd e
    have t := h.odd_estimate odd
    rw [show paritySign n = -1 by simp [paritySign,e]] at t
    have b : (pairCount c:ℤ)^2 + 1 ≤ 2*(n:ℤ) := by linarith only [t,size]
    exact_mod_cast b
  by_contra! ne
  have all : paired c = univ := eq_univ_of_forall fun x => mem_paired.mpr (ne x)
  rw [all,card_univ] at endpoints
  have five : 5 ≤ pairCount c := by omega
  have sq : 5 * pairCount c ≤ (pairCount c)^2 := by nlinarith
  by_cases e : n % 2 = 0
  · have b := even_b e
    omega
  have b := odd_b (by omega)
  omega

omit [DecidableEq V] in
theorem PairBounds.at64 (b : PairBounds c 64) : pairCount c ≤ 12 := by
  have e := b.even_bound (by decide)
  by_contra! gt
  nlinarith

omit [DecidableEq V] in
theorem PairBounds.at65 (b : PairBounds c 65) : pairCount c ≤ 11 := by
  have e := b.odd_bound (by decide)
  by_contra! gt
  nlinarith

omit [DecidableEq V] in
/-- The stronger parity estimate excludes thirteen pairs even at n = 68, 70. -/
theorem PairBounds.up_to_70 (b : PairBounds c n) (small : n ≤ 70) :
    pairCount c ≤ 12 := by
  by_contra! gt
  by_cases e : n % 2 = 0
  · have t := b.even_bound e
    have eq : pairCount c = 13 := by
      by_contra ne
      have g : 14 ≤ pairCount c := by omega
      nlinarith
    have t' := b.odd_count_even_n (by omega) e
    rw [eq] at t'
    omega
  have t := b.odd_bound (by omega)
  nlinarith

end Book.Complementary
