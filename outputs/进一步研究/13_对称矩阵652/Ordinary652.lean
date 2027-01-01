import Symmetric652

/-!
# An ordinary Ramsey number for two complete bipartite graphs

The first argument refers to the red graph, the second to the blue one.
This file imports only the structural certificate for the order 652
symmetric Hadamard matrix and its Mathlib dependencies.
-/

namespace Book
open Finset
variable {V : Type}


def Valid (K : V → V → ℤ) : Prop :=
  (∀ x y, K x y = K y x) ∧ (∀ x y, x ≠ y → Sign (K x y))

variable [Fintype V] [DecidableEq V]

def pages (K : V → V → ℤ) (t : ℤ) (x y : V) : Finset V :=
  univ.filter fun z => z ≠ x ∧ z ≠ y ∧ K x z = t ∧ K y z = t

def row (K : V → V → ℤ) (x : V) : ℤ := ∑ z, K x z

def val (t : Bool) : ℤ := if t then 1 else -1

/-- Twice the number of blue neighbours. -/
theorem degree_eq {K : V → V → ℤ} (hv : Valid K) (hd : ∀ x, K x x = 0) (x : V) :
    2 * (∑ y, if K x y = 1 then (1 : ℤ) else 0) =
      row K x + Fintype.card V - 1 := by
  have hp (y : V) : 2 * (if K x y = 1 then (1 : ℤ) else 0) =
      K x y + 1 - (if x = y then 1 else 0) := by
    by_cases h : x = y
    · subst y
      simp [hd]
    rcases hv.2 x y h with he | he <;> norm_num [he, h]
  rw [Finset.mul_sum]
  simp_rw [hp]
  simp [row, sum_sub_distrib, sum_add_distrib]

theorem square_diag {K : V → V → ℤ} (hv : Valid K)
    (hd : ∀ x, K x x = 0) (x : V) : dot K x x = (Fintype.card V : ℤ) - 1 := by
  have hp (y : V) : K x y * K x y = 1 - (if x = y then 1 else 0) := by
    by_cases h : x = y
    · subst y
      simp [hd]
    rcases hv.2 x y h with he | he <;> norm_num [he, h]
  unfold dot
  simp_rw [hp]
  simp [sum_sub_distrib]

variable (K : V → V → ℤ)

omit [DecidableEq V] in
theorem sum_dot (hs : ∀ x y, K x y = K y x) :
    ∑ x, ∑ y, dot K x y = ∑ x, row K x * row K x := by
  have h (x : V) : ∑ y, dot K x y = ∑ z, K x z * row K z := by
    unfold dot
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← Finset.mul_sum]
    congr 1
    exact sum_congr rfl (fun y _ => hs y z)
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← Finset.sum_mul]
  congr 1
  exact sum_congr rfl (fun x _ => hs x z)

end Book

namespace Book.KTwo

open Finset
variable {V : Type} {n N : ℕ}

/-- No edge-colour condition on x,y. The other side has size k. -/
def Contains (c : V → V → Bool) (t : Bool) (k : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ ∃ f : Fin k ↪ V,
    ∀ i, f i ≠ x ∧ f i ≠ y ∧ c x (f i) = t ∧ c y (f i) = t

theorem Contains.map {W : Type} {c : W → W → Bool} {t : Bool}
    (e : V ↪ W) (h : Contains (fun x y => c (e x) (e y)) t n) : Contains c t n := by
  obtain ⟨x, y, hxy, f, hf⟩ := h
  refine ⟨e x, e y, e.injective.ne hxy, f.trans e, fun i => ?_⟩
  obtain ⟨hx, hy, h₁, h₂⟩ := hf i
  exact ⟨e.injective.ne hx, e.injective.ne hy, h₁, h₂⟩

variable [Fintype V] [DecidableEq V]

/-- Change representation freely on the diagonal. -/
theorem contains_iff {K : V → V → ℤ} {c : V → V → Bool}
    (hc : ∀ x y, x ≠ y → K x y = val (c x y)) (t : Bool) (k : ℕ) :
    Contains c t k ↔ ∃ x y, x ≠ y ∧ k ≤ (pages K (val t) x y).card := by
  have eqv : ∀ x y, x ≠ y → (K x y = val t ↔ c x y = t) := by
    intro x y h
    rw [hc _ _ h]
    cases t <;> cases c x y <;> decide
  constructor
  · rintro ⟨x, y, h, f, hf⟩
    refine ⟨x, y, h, ?_⟩
    have sub : Set.range f ⊆ (pages K (val t) x y : Set V) := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨ha, hb, hu, hv⟩ := hf i
      exact mem_filter.mpr ⟨mem_univ _, ha, hb, (eqv _ _ ha.symm).mpr hu,
        (eqv _ _ hb.symm).mpr hv⟩
    have hle := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin k)))
      (t := pages K (val t) x y) f (fun i _ => sub ⟨i, rfl⟩) f.injective.injOn
    simpa using hle
  · rintro ⟨x, y, h, hk⟩
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin k) (s := pages K (val t) x y) (by simpa)
    refine ⟨x, y, h, f, fun i => ?_⟩
    obtain ⟨_, ha, hb, hu, hv⟩ := mem_filter.mp (hf ⟨i, rfl⟩)
    exact ⟨ha, hb, (eqv _ _ ha.symm).mp hu, (eqv _ _ hb.symm).mp hv⟩

/-- Count common neighbours, without prescribing the colour of the pair itself. -/
theorem four_common {K : V → V → ℤ} (hK : Valid K) {x y : V} (hxy : x ≠ y)
    {t : ℤ} (hs : Sign t) :
    4 * ((pages K t x y).card : ℤ) = (Fintype.card V : ℤ) + dot K x y +
        t * (row K x + row K y) - (1 + t * K x y) * (2 + t * (K x x + K y y)) := by
  have hz (z : V) :
      (if z ≠ x ∧ z ≠ y ∧ K x z = t ∧ K y z = t then (4 : ℤ) else 0) =
      1 + t * K x z + t * K y z + K x z * K y z -
      (if z = x then (1+t*K x y)*(1+t*K x x) else 0) -
      (if z = y then (1+t*K x y)*(1+t*K y y) else 0) := by
    by_cases hx : z = x
    · subst z
      rw [hK.1 y x]
      rcases hs with rfl | rfl <;> simp [hxy] <;> ring
    by_cases hy : z = y
    · subst z
      rcases hs with rfl | rfl <;> simp [hxy.symm] <;> ring
    rcases hs with rfl | rfl <;> rcases hK.2 x z (Ne.symm hx) with h | h <;>
      rcases hK.2 y z (Ne.symm hy) with g | g <;> norm_num [hx, hy, h, g]
  have h := Finset.sum_congr (s₁ := univ) rfl (fun z _ => hz z)
  rw [← Finset.sum_filter] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true] at h
  unfold row dot pages
  linear_combination h

end Book.KTwo

namespace Book.Design
open Finset
variable {I X : Type} [Fintype I] [Fintype X]

structure Frame (v : I → X → ℤ) : Prop where
  sign : ∀ i x, Sign (v i x)
  balanced : ∀ i, (∑ x, v i x) = 0
  ortho : ∀ i j, i ≠ j → (∑ x, v i x * v j x) = 0
  dual : ∀ x y, x ≠ y → (∑ i, v i x * v i y) = -1

variable {v : I → X → ℤ}

private theorem square {z : ℤ} (hz : Sign z) : z*z = 1 := by
  rcases hz with rfl | rfl <;> decide

structure Hadamard (H : X → X → ℤ) : Prop where
  sign : ∀ i j, Sign (H i j)
  ortho : ∀ i j, i ≠ j → dot H i j = 0

variable {H : X → X → ℤ}

open Matrix in
theorem columns (h : Hadamard H) (x y : X) (hne : x ≠ y) :
    (∑ i, H i x * H i y) = 0 := by
  classical
  let N : ℚ := Fintype.card X
  let A : Matrix X X ℚ := Matrix.of fun i j => (H i j : ℚ)
  have hn : N ≠ 0 := by
    unfold N
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)).ne'
  have hA : A * Aᵀ = N • 1 := by
    ext i j
    have row_prod : (A * Aᵀ) i j = (dot H i j : ℚ) := by
      simp [Matrix.mul_apply, A, dot]
    rw [row_prod]
    by_cases e : i = j
    · subst j
      simp [dot, square (h.sign _ _), N]
    · simp [h.ortho _ _ e, e]
  have left_inv : (N⁻¹ • Aᵀ) * A = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hB : Aᵀ * A = N • 1 := by
    rw [← left_inv, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have eq := congrArg (fun M : Matrix X X ℚ => M x y) hB
  simp [Matrix.mul_apply, A, hne, Function.swap] at eq
  exact_mod_cast eq

section Normalize

variable [DecidableEq X]

/-- Normalize each column by the sign in row p and omit that row. -/
def normalize (H : X → X → ℤ) (p : X) (i : (univ : Finset X).erase p) (x : X) : ℤ :=
  H i x * H p x

theorem frame (h : Hadamard H) (p : X) : Frame (normalize H p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    unfold normalize
    rcases h.sign i x with a | a <;> rcases h.sign p x with b | b <;>
      simp [a, b, Sign]
  · intro i
    exact h.ortho i p (mem_erase.mp i.property).1
  · intro i j ne
    have hij : (i : X) ≠ (j : X) := fun e => ne (Subtype.ext e)
    refine Eq.trans ?_ (h.ortho _ _ hij)
    unfold dot
    apply sum_congr rfl
    intro x _
    unfold normalize
    rw [mul_mul_mul_comm, square (h.sign p x), mul_one]
  · intro x y ne
    have aux : (∑ i ∈ univ.erase p, H i x * H i y) + H p x * H p y = 0 :=
      (sum_erase_add _ (fun i => H i x * H i y) (mem_univ p)).trans (columns h x y ne)
    calc
      _ = (∑ i ∈ univ.erase p, H i x * H i y) * (H p x * H p y) := by
        rw [sum_mul, ← sum_attach (univ.erase p) (fun i => H i x * H i y * (H p x * H p y))]
        apply sum_congr rfl
        intro i _
        exact mul_mul_mul_comm _ _ _ _
      _ = -1 := by
        rw [eq_neg_of_add_eq_zero_left aux, neg_mul, mul_mul_mul_comm,
          square (h.sign p x), square (h.sign p y), mul_one]

end Normalize
end Book.Design

/-!
# Two parity classes at the adjacent ordinary Ramsey bound

Every off-diagonal entry is nonpositive. If two signed degrees coincide
modulo four, the corresponding entry is at most -2. The global sum of the
Gram matrix then forces equality in both estimates.
-/

namespace Book.KTwo.Offset
open Finset

variable {V : Type} [Fintype V]

def label (r : ℤ) := if r % 4 = 1 then (1 : ℤ) else -1

theorem parity (r s d e z : ℤ) (hr : r % 2 = 1) (hs : s % 2 = 1)
    (hd : d % 2 = 1) (he : Sign e)
    (red : z + 2*d + 2*e ≤ r+s) (blue : z + r+s ≤ 2*d + 2*e) :
    z + 1 + label r * label s ≤ 0 := by
  unfold label
  rcases he with h|h <;> split_ifs <;> omega

private theorem odd_sq (r : ℤ) (h : r % 2 = 1) : 0 ≤ r*r - 1 := by
  rcases show r ≤ -1 ∨ 1 ≤ r by omega with t|t
  · have u := mul_nonneg_of_nonpos_of_nonpos (show r+1 ≤ 0 by omega)
      (show r-1 ≤ 0 by omega)
    nlinarith
  · have u := mul_nonneg (show 0 ≤ r+1 by omega) (show 0 ≤ r-1 by omega)
    nlinarith

private theorem odd_eq (r : ℤ) (h : r*r-1 = 0) : r = -1 ∨ r = 1 := by
  have e : (r+1)*(r-1)=0 := by linear_combination h
  rcases mul_eq_zero.mp e with e|e <;> omega

variable [DecidableEq V] (K : V → V → ℤ)

private def excess (i j : V) : ℤ :=
  dot K i j + 1 + label (row K i)*label (row K j) -
    if i = j then (Fintype.card V : ℤ) + 1 else 0

private theorem total (hs : ∀ i j, K i j = K j i) :
    (∑ i, ∑ j, excess K i j) =
    (∑ i, (row K i * row K i - 1)) + (∑ i, label (row K i))^2 := by
  unfold excess
  simp only [sum_sub_distrib, sum_add_distrib, sum_dot K hs, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul]
  ring

theorem saturation (hv : Valid K) (hz : ∀ i, K i i = 0)
    (ho : ∀ i, row K i % 2 = 1)
    (b : ∀ i j, i ≠ j → dot K i j + 1 + label (row K i) * label (row K j) ≤ 0) :
    (∀ i, row K i = -1 ∨ row K i = 1) ∧
    (∑ i, label (row K i)) = 0 ∧
    ∀ i j, i ≠ j → dot K i j + 1 + label (row K i) * label (row K j) = 0 := by
  have he (i j : V) : excess K i j ≤ 0 := by
    by_cases h : i = j
    · subst j
      simp only [excess, square_diag hv hz, ite_true, label]
      split <;> omega
    simpa only [excess, h, ite_false, sub_zero] using b i j h
  have hr (i : V) (_ : i ∈ univ) : 0 ≤ row K i * row K i - 1 := odd_sq _ (ho i)
  have ht (i : V) (_ : i ∈ univ) : ∑ j, excess K i j ≤ 0 := sum_nonpos fun j _ => he i j
  have t := total K hv.1
  have s := sum_nonneg hr
  have n := sum_nonpos ht
  have p := sq_nonneg (∑ i, label (row K i))
  have h : (∑ i, (row K i * row K i - 1)) = 0 := by omega
  have m : (∑ i, label (row K i))^2 = 0 := by omega
  have l : (∑ i, ∑ j, excess K i j) = 0 := by omega
  refine ⟨fun i => odd_eq _ ((sum_eq_zero_iff_of_nonneg hr).mp h i (mem_univ _)),
    by simpa using m, fun i j hij => ?_⟩
  have a := (sum_eq_zero_iff_of_nonpos ht).mp l i (mem_univ i)
  have g := (sum_eq_zero_iff_of_nonpos (fun j _ => he i j)).mp a j (mem_univ j)
  simpa only [excess, hij, ite_false, sub_zero] using g

end Book.KTwo.Offset

/-!
# The ordinary two-colour problem with different part sizes

Both colours are tested on each pair, irrespective of the colour of
the edge between them.
-/

namespace Book.KTwo.Offset
open Finset

def Forces (N a b : ℕ) : Prop :=
  ∀ c : Fin N → Fin N → Bool, (∀ i j, c i j = c j i) →
    Contains c false a ∨ Contains c true b

def IsRamsey (a b N : ℕ) : Prop :=
  Forces N a b ∧ ∀ m, m < N → ¬ Forces m a b

variable {V : Type} [Fintype V] [DecidableEq V] {K : V → V → ℤ}

theorem impossible (hv : Valid K) (hz : ∀ i, K i i = 0)
    (sz : 4 ≤ Fintype.card V) (ho : ∀ i, row K i % 2 = 1)
    {d : ℤ} (pos : 1 ≤ d) (odd : d % 2 = 1)
    (red : ∀ i j, i ≠ j → dot K i j + 2*d + 2*K i j ≤ row K i + row K j)
    (blue : ∀ i j, i ≠ j → dot K i j + row K i + row K j ≤ 2*d + 2*K i j) :
    False := by
  obtain ⟨r,s,p⟩ := saturation K hv hz ho fun i j h =>
    parity _ _ _ _ _ (ho i) (ho j) odd (hv.2 _ _ h) (red _ _ h) (blue _ _ h)
  have neg : ∃ i, row K i = -1 := by
    by_contra! h
    have eq (i) : row K i = 1 := (r i).resolve_left (h i)
    simp [eq,label] at s
    omega
  obtain ⟨i,hi⟩ := neg
  have edge : ∃ j, K i j = 1 := by
    by_contra! h
    have e := degree_eq hv hz i
    simp [h,hi] at e
    omega
  obtain ⟨j,hj⟩ := edge
  have ne : i ≠ j := by intro h; subst j; rw [hz] at hj; omega
  have g := p i j ne
  have l := red i j ne
  rcases r j with u|u <;> norm_num [hi,u,label,hj] at g l <;> omega

theorem odd_upper {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (par : (a+b) % 2 = 1) :
    Forces (2*(a+b)-2) a b := by
  intro c hc
  by_contra! fail
  let K := fun i j => if i=j then (0:ℤ) else val (c i j)
  have hz (i) : K i i = 0 := by simp [K]
  have rep (i j) (h : i ≠ j) : K i j = val (c i j) := by simp [K,h]
  have hv : Valid K := by
    constructor
    · intro i j
      simp only [K, hc i j, eq_comm (a := i) (b := j)]
    · intro i j h
      rw [rep i j h]
      cases c i j <;> simp [Sign,val]
  have ho (i) : row K i % 2 = 1 := by
    have h := degree_eq hv hz i
    rw [Fintype.card_fin] at h
    omega
  apply impossible hv hz (by rw [Fintype.card_fin]; omega) ho
    (d := (b:ℤ)-a) (by omega) (by omega)
  · intro i j h
    have hr : (pages K (-1) i j).card < a := by
      by_contra! large
      exact fail.1 ((contains_iff rep false a).mpr ⟨i,j,h,large⟩)
    have er := four_common hv h (t := -1) (Or.inl rfl)
    rw [hz,hz,Fintype.card_fin] at er
    ring_nf at er
    omega
  · intro i j h
    have hb : (pages K 1 i j).card < b := by
      by_contra! large
      exact fail.2 ((contains_iff rep true b).mpr ⟨i,j,h,large⟩)
    have eb := four_common hv h (t := 1) (Or.inr rfl)
    rw [hz,hz,Fintype.card_fin] at eb
    ring_nf at eb
    omega

theorem adjacent_upper {k : ℕ} (hk : 1 ≤ k) : Forces (4*k) k (k+1) := by
  rw [show 4*k = 2*(k+(k+1))-2 by omega]
  exact odd_upper hk (by omega) (by omega)

end Book.KTwo.Offset

/-!
# The Lortz–Mengersen construction for adjacent part sizes

A symmetric Hadamard matrix of order 4k is normalized, one position is
removed, and signs are reversed. The resulting 4k−1 signs in each row
sum to one. These rows have mutual inner products minus one.
-/

namespace Book.KTwo.Offset
open Finset

variable {V : Type} [Fintype V] {K : V → V → ℤ} {k : ℕ}

theorem witness [DecidableEq V] (hK : Valid K)
    (hr : ∀ x y, x ≠ y → (pages K (-1) x y).card < k)
    (hb : ∀ x y, x ≠ y → (pages K 1 x y).card < k+1)
    {N : ℕ} (hn : N ≤ Fintype.card V) : ¬ Forces N k (k+1) := by
  let c : V → V → Bool := fun x y => decide (K x y = 1)
  have h : ∀ x y, x ≠ y → K x y = val (c x y) := by
    intro x y h
    rcases hK.2 _ _ h with he | he <;> norm_num [c, val, he]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin N) (β := V) (by simpa)
  intro hf
  rcases hf (fun x y => c (e x) (e y)) (by intro x y; simp [c, hK.1 (e x) (e y)]) with r | r
  · obtain ⟨x,y,hy,hk⟩ := (contains_iff h false k).mp (Contains.map (c := c) e r)
    exact (hr x y hy).not_ge hk
  · obtain ⟨x,y,hy,hk⟩ := (contains_iff h true (k+1)).mp (Contains.map (c := c) e r)
    exact (hb x y hy).not_ge hk

theorem of_core (h : Barrier.Signed K) (rows : ∀ i, row K i = 1)
    (gram : ∀ i j, i ≠ j → dot K i j = -1)
    (hc : Fintype.card V + 1 = 4*k) : IsRamsey k (k+1) (4*k) := by
  classical
  have hv : Valid K := ⟨h.symm,fun i j _ => h.sign i j⟩
  refine ⟨adjacent_upper (by omega),fun m hm => witness hv ?_ ?_ (by omega)⟩
  · intro i j ne
    have e := four_common hv ne (t := -1) (Or.inl rfl)
    rw [rows,rows,gram _ _ ne] at e
    rcases h.sign i j with a|a <;> rcases h.sign i i with b|b <;>
      rcases h.sign j j with c|c <;> norm_num [a,b,c] at e <;> omega
  · intro i j ne
    have e := four_common hv ne (t := 1) (Or.inr rfl)
    rw [rows,rows,gram _ _ ne] at e
    rcases h.sign i j with a|a <;> rcases h.sign i i with b|b <;>
      rcases h.sign j j with c|c <;> norm_num [a,b,c] at e <;> omega

theorem of_hadamard {H : V → V → ℤ} (h : Barrier.Hadamard H)
    (hc : Fintype.card V = 4*k) (hk : 1 ≤ k) : IsRamsey k (k+1) (4*k) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let X := (univ : Finset V).erase p
  let v := Design.normalize H p
  have a : Design.Frame v := Design.frame ⟨h.sign,h.orth⟩ p
  let A : X → X → ℤ := fun i j => -(v i j * v i p)
  have sy (i j : X) : A i j = A j i := by
    simp only [A,v,Design.normalize,h.symm (i:V) (j:V),h.symm (i:V) p,h.symm (j:V) p]
    ring
  have t : Barrier.Signed A := by
    refine ⟨sy,fun i j => ?_⟩
    unfold A
    rcases a.sign i j with u|u <;> rcases a.sign i p with w|w <;> norm_num [u,w,Sign]
  refine of_core t ?_ ?_ ?_
  · intro i
    unfold row A
    have f : (∑ z : X, v i z) = ∑ z ∈ X, v i z :=
      Finset.sum_attach X (fun x => v i x)
    rw [sum_neg_distrib,← sum_mul,f]
    have z := (sum_erase_add univ (fun x => v i x) (mem_univ p)).trans (a.balanced i)
    change (∑ x ∈ X, v i x) + v i p = 0 at z
    rcases a.sign i p with u|u <;> rw [u] at z ⊢ <;> omega
  · intro i j ne
    refine Eq.trans ?_ (a.dual i j fun e => ne (Subtype.ext e))
    apply sum_congr rfl
    intro z _
    rw [sy i z,sy j z]
    change -(v z i * v z p) * -(v z j * v z p) = _
    rcases a.sign z p with u|u <;> rw [u] <;> ring
  · simp only [X,Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ]
    omega

end Book.KTwo.Offset

/-! # The ordinary asymmetric Ramsey number of K₂,₁₆₃ and K₂,₁₆₄ -/

namespace Book.KTwo.Offset

theorem value_163_164 : IsRamsey 163 164 652 :=
  of_hadamard Symmetric.construction652 Symmetric.size652 (by decide)

end Book.KTwo.Offset

#check Book.KTwo.Contains
#check Book.KTwo.Offset.Forces
#check Book.KTwo.Offset.IsRamsey
#check Book.KTwo.Offset.adjacent_upper
#check Book.KTwo.Offset.of_hadamard
#check Book.KTwo.Offset.value_163_164
#print axioms Book.KTwo.Offset.odd_upper
#print axioms Book.KTwo.Offset.of_hadamard
#print axioms Book.KTwo.Offset.value_163_164
