import BookRamsey
import BookSymmetric652

/-! ## OffsetParity -/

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

/-! ## OffsetUpper -/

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

/-! ## OffsetDesign -/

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

/-! ## Offset652 -/

/-! # The ordinary asymmetric Ramsey number of K₂,₁₆₃ and K₂,₁₆₄ -/

namespace Book.KTwo.Offset

theorem value_163_164 : IsRamsey 163 164 652 :=
  of_hadamard Symmetric.construction652 Symmetric.size652 (by decide)

/-- Two Ramsey problems and a symmetric Hadamard matrix from one certificate. -/
theorem joint_652 :
    (∃ A : Matrix (Fin 652) (Fin 652) ℤ, A.IsSymm ∧ A.IsHadamard) ∧
    IsRamsey 163 164 652 ∧ IsBookRamsey 162 163 651 :=
  ⟨Symmetric.order_652,value_163_164,value_162_163⟩

end Book.KTwo.Offset
