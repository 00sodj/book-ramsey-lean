import BookRamsey

/-! ## SkewPair -/

/-!
# A restriction on the balanced matrix used with a skew core

For H Hadamard of order 4m and C a balanced sign matrix with nonpositive
row correlations, assume H Cᵀ is symmetric. Neither factor is required
to be symmetric. The order 4m cannot be congruent to 12 modulo 16.
-/

namespace Book.SkewPair
open Finset

variable {T : Type} [Fintype T] {H C : T → T → ℤ}

def tr (A : T → T → ℤ) (x y : T) := A y x

def mv (A : T → T → ℤ) (u : T → ℤ) (i : T) := ∑ j, A i j * u j

structure Compatible (H C : T → T → ℤ) : Prop where
  had : Design.Hadamard H
  sign : ∀ i j, Sign (C i j)
  rows : ∀ i, row C i = 0
  cols : ∀ i, row (tr C) i = 0
  mixed : ∀ i j, (∑ k, H i k * C j k) = ∑ k, C i k * H j k
  bound : ∀ i j, i ≠ j → dot C i j ≤ 0

private theorem assoc (A B : T → T → ℤ) (x : T → ℤ) (i : T) :
    mv A (mv (tr B) x) i = ∑ j, (∑ k, A i k * B j k) * x j := by
  simp only [mv, tr, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

private theorem dual (A : T → T → ℤ) (x y : T → ℤ) :
    (∑ i, mv A x i * y i) = ∑ j, x j * mv (tr A) y j := by
  simp only [mv, tr, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem invert (h : Design.Hadamard H) (x : T → ℤ) (i : T) :
    mv (tr H) (mv H x) i = (Fintype.card T : ℤ) * x i := by
  classical
  change mv (tr H) (mv (tr (tr H)) x) i = _
  rw [assoc, sum_eq_single i]
  · have s (j : T) : tr H i j * tr H i j = 1 := by
      unfold tr
      rcases h.sign j i with e|e <;> rw [e] <;> decide
    simp [s]
  · intro j _ e
    rw [show (∑ k, tr H i k * tr H j k) = 0 from Design.columns h i j e.symm, zero_mul]
  · simp

private theorem norm (h : Design.Hadamard H) (x : T → ℤ) :
    (∑ i, (mv H x i)^2) = (Fintype.card T : ℤ) * ∑ i, (x i)^2 := by
  simp only [sq]
  rw [dual, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [invert h]; ring

private theorem kill (h : Compatible H C) (x : T → ℤ) (hx : ∀ i, mv C x i = 0)
    (i : T) : mv (tr C) (mv H x) i = 0 := by
  have hm (j : T) : mv (tr H) (mv C (mv (tr H) (mv H x))) j = 0 := by
    have z (k : T) : mv C (mv (tr H) (mv H x)) k = 0 := by
      unfold mv at hx
      change (∑ l, C k l * mv (tr H) (mv H x) l) = 0
      simp_rw [invert h.had, mul_left_comm (C k _) (Fintype.card T : ℤ), ← mul_sum, hx]
      exact mul_zero _
    change (∑ k, tr H j k * mv C (mv (tr H) (mv H x)) k) = 0
    simp [z]
  have eq : mv H (mv (tr C) (mv H x)) = mv C (mv (tr H) (mv H x)) := by
    funext k
    rw [assoc, assoc]
    exact sum_congr rfl fun j _ => by rw [h.mixed]
  specialize hm i
  rw [← eq, invert h.had] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by
    have : Nonempty T := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero)

private theorem gram_zero (A : T → T → ℤ) (x : T → ℤ)
    (hx : ∀ j, mv (tr A) x j = 0) (i : T) :
    (∑ j, dot A i j * x j) = 0 := by
  rw [show (∑ j, dot A i j * x j) = mv A (mv (tr A) x) i from (assoc A A x i).symm]
  change (∑ j, A i j * mv (tr A) x j) = 0
  simp [hx]

private theorem energy (A : T → T → ℤ) (x : T → ℤ)
    (hx : ∀ j, mv (tr A) x j = 0) (z : ∀ j, row (tr A) j = 0) :
    ∑ i, ∑ j, dot A i j * (x i - x j)^2 = 0 := by
  have s (i : T) : (∑ j, dot A i j) = 0 := by
    simpa using gram_zero A (fun _ => 1) (by simpa [mv, row] using z) i
  have f (i : T) : (∑ j, dot A i j * (x i - x j)^2) =
      ∑ j, dot A i j * (x j)^2 := by
    calc
      _ = ∑ j, (dot A i j * (x i)^2 - 2*x i*(dot A i j * x j) + dot A i j * (x j)^2) :=
        sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, gram_zero A x hx, s]
        ring
  simp_rw [f]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have k (i : T) : dot A i j = dot A j i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [← sum_mul]
  simp_rw [k, s, zero_mul]

/-- Any integer function of a vector in the left kernel is still in that
kernel. This is where the sign condition on the Gram matrix is used. -/
theorem closed (h : Compatible H C) (x : T → ℤ) (hx : ∀ j, mv (tr C) x j = 0)
    (f : ℤ → ℤ) (j : T) : mv (tr C) (fun i => f (x i)) j = 0 := by
  have ne (i l : T) : dot C i l * (x i - x l)^2 ≤ 0 := by
    by_cases e : i = l
    · simp [e]
    exact mul_nonpos_of_nonpos_of_nonneg (h.bound _ _ e) (sq_nonneg _)
  have agree (i l : T) : dot C i l = 0 ∨ x i = x l := by
    have u := (sum_eq_zero_iff_of_nonpos (fun a _ => sum_nonpos (fun b _ => ne a b))).mp
      (energy C x hx h.cols) i (mem_univ i)
    have v := (sum_eq_zero_iff_of_nonpos (fun b _ => ne i b)).mp u l (mem_univ l)
    simpa [sub_eq_zero] using v
  let y : T → ℤ := fun i => f (x i)
  have gram (i : T) : mv C (mv (tr C) y) i = 0 := by
    rw [assoc]
    have eq (l : T) : dot C i l * y l = dot C i l * y i := by
      rcases agree i l with z|e
      · rw [z,zero_mul,zero_mul]
      · simp [y,e]
    have s := gram_zero C (fun _ => 1) (by simpa [mv,row] using h.cols) i
    change (∑ l, dot C i l * y l) = 0
    simp_rw [eq]
    rw [← sum_mul, show (∑ l, dot C i l) = 0 by simpa using s, zero_mul]
  have k := dual C (mv (tr C) y) y
  simp only [gram,zero_mul,sum_const_zero] at k
  have := (sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (mv (tr C) y l))).mp
    k.symm j (mem_univ j)
  exact mul_self_eq_zero.mp this

variable {m : ℕ}

private theorem product_mod (a b : T → ℤ) (p : ∀ j, Sign (a j)) (q : ∀ j, Sign (b j)) :
    (∑ i, a i * b i) % 4 = ((∑ i, a i) + (∑ i, b i) - Fintype.card T) % 4 := by
  have e (i : T) : (a i * b i) % 4 = (a i + b i - 1) % 4 := by
    rcases p i with ha|ha <;> rcases q i with hb|hb <;> rw [ha,hb] <;> decide
  simpa [sum_sub_distrib,sum_add_distrib] using Barrier.mod_sum 4 _ _ e

private theorem size_sq (h : Design.Hadamard H) (x : T → ℤ) (hx : ∀ i, Sign (x i)) :
    (∑ i, (mv H x i)^2) = (Fintype.card T : ℤ)^2 := by
  have q (i : T) : x i ^ 2 = 1 := by rcases hx i with e|e <;> rw [e] <;> decide
  rw [norm h]
  simp [q,sq (Fintype.card T : ℤ)]

private theorem residue (h : Design.Hadamard H) (size : Fintype.card T = 4*m)
    (k : T) (i : T) : row H i % 4 = row H k % 4 := by
  by_cases hi : i = k
  · rw [hi]
  have r : row H k % 2 = 0 := by
    have q (j : T) : H k j % 2 = 1 % 2 := by
      rcases h.sign k j with e|e <;> rw [e]
      decide
    unfold row
    rw [Barrier.mod_sum 2 _ _ q]
    simp [size]
    omega
  have e := product_mod _ _ (h.sign i) (h.sign k)
  change dot H i k % 4 = (row H i + row H k - Fintype.card T) % 4 at e
  rw [h.ortho i k hi] at e
  omega

private theorem square_parity (x : ℤ) : (x ^ 2) % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with e|e <;> rw [e] <;> decide

private theorem case_zero (h : Compatible H C) (size : Fintype.card T = 4*m)
    (k : T) (r : row H k % 4 = 0) : m % 2 = 0 := by
  let y := mv H (C k)
  have div (i : T) : y i % 4 = 0 := by
    have e := product_mod _ _ (h.had.sign i) (h.sign k)
    change y i % 4 = (row H i + row C k - Fintype.card T) % 4 at e
    rw [h.rows k] at e
    have := residue h.had size k i
    omega
  have bal : (∑ i, y i) = 0 := by
    change (∑ i, ∑ j, H i j * C k j) = 0
    simp_rw [h.mixed]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul, show (∑ i, C i j) = 0 from h.cols j, zero_mul]
  let z (i : T) := y i / 4
  have p (i : T) : y i = 4 * z i := by specialize div i; unfold z; omega
  have even := Barrier.mod_sum 2 _ _ (fun i => square_parity (z i))
  have sm : (∑ i, z i) = 0 := by
    simp_rw [p, ← mul_sum] at bal
    omega
  have id : (∑ i, y i ^ 2) = (Fintype.card T : ℤ)^2 := size_sq h.had _ (h.sign k)
  rw [size] at id
  push_cast at id
  simp_rw [p, mul_pow, ← mul_sum] at id
  have sqid : (∑ i, z i ^ 2) = (m : ℤ) ^ 2 := by linarith
  rw [sqid,sm,square_parity] at even
  omega

private theorem mod32 (x : ℤ) (e : x % 4 = 2) : (x ^ 2 - 4) % 32 = 0 := by
  have q : x % 32 = 2 ∨ x % 32 = 6 ∨ x % 32 = 10 ∨ x % 32 = 14 ∨
      x % 32 = 18 ∨ x % 32 = 22 ∨ x % 32 = 26 ∨ x % 32 = 30 := by omega
  rw [sq,Int.sub_emod,Int.mul_emod]
  rcases q with t|t|t|t|t|t|t|t <;> rw [t] <;> decide

private theorem case_two (h : Compatible H C) (size : Fintype.card T = 4*m)
    (k : T) (r : row H k % 4 = 2) : m % 4 ≠ 3 := by
  let y := mv H (fun _ => 1)
  have ker (i : T) : mv (tr C) y i = 0 := kill h (fun _ => 1) (by
    simpa [mv,row] using h.rows) i
  let f (x : ℤ) := (x^2 - 4) / 32
  have w := closed h y ker f k
  have p (i : T) : (tr C k i * f (y i)) % 2 = f (y i) % 2 := by
    unfold tr
    rcases h.sign i k with e|e <;> rw [e] <;> simp
  have z := Barrier.mod_sum 2 _ _ p
  rw [show (∑ i, tr C k i * f (y i)) = 0 from w] at z
  have q (i : T) : (y i)^2 - 4 = 32 * f (y i) := by
    have hm : y i = row H i := by simp [y,mv,row]
    have := mod32 (y i) (by rw [hm, residue h.had size k i,r])
    unfold f
    omega
  have su := sum_congr (s₁ := (univ : Finset T)) rfl (fun i _ => q i)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    show (∑ i, (y i)^2) = (Fintype.card T : ℤ)^2 from
      size_sq h.had _ (fun _ => Or.inr rfl),size] at su
  push_cast at su
  have a : (m : ℤ)^2 - m = 2 * ∑ i, f (y i) := by linarith
  have b : ((m : ℤ)^2 - m) % 4 = 0 := by omega
  intro e
  have g : (m : ℤ) % 4 = 3 := by omega
  rw [sq,Int.sub_emod,Int.mul_emod,g] at b
  contradiction

/-- A balanced compatible pair of order 4m forces m ≢ 3 (mod 4). -/
theorem restriction (h : Compatible H C) (size : Fintype.card T = 4*m) :
    m % 4 ≠ 3 := by
  intro e
  have hp : 0 < Fintype.card T := by omega
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp hp
  have r : row H k % 2 = 0 := by
    have q (j : T) : H k j % 2 = 1 % 2 := by
      rcases h.had.sign k j with a|a <;> rw [a]
      decide
    unfold row
    rw [Barrier.mod_sum 2 _ _ q]
    simp [size]
    omega
  by_cases z : row H k % 4 = 0
  · have := case_zero h size k z
    omega
  exact case_two h size k (by omega) e

end Book.SkewPair

/-! ## SkewBlocks -/

/-!
# A nonexistence theorem for doubly transitive tournament blocks

No choice of the inner sign matrices is assumed in advance. Orthogonality
and the mixed-product identity follow from the two-colour avoidance
conditions when the outer factor is sufficiently large.
-/

namespace Book.SkewPair
open Finset

variable {T V : Type} [Fintype T] [Fintype V] [DecidableEq V]
    {D : V → V → ℤ} {H C : T → T → ℤ}

/-- An independent sign can be chosen for each inner ordered pair on
each of the diagonal and the two orientation classes. Here the two
off-diagonal orientations start with opposite signs. -/
def block (D : V → V → ℤ) (H C : T → T → ℤ) (u v : V × T) : ℤ :=
  D u.1 v.1 * H u.2 v.2 + if u.1 = v.1 then C u.2 v.2 else 0

private theorem rows (h : BipSkew.Core D) (x : V) (i : T) :
    row (block D H C) (x,i) = row C i := by
  have e : ∑ z, D x z = 0 := h.rows x
  unfold row
  rw [Fintype.sum_prod_type,sum_comm]
  simp [block,sum_add_distrib,← sum_mul,e]

private theorem products (x y : V) (i j : T) :
    dot (block D H C) (x,i) (y,j) = dot D x y * dot H i j +
      D x y * (∑ k, H i k * C j k) + D y x * (∑ k, C i k * H j k) +
      (if x=y then dot C i j else 0) := by
  have each (k : T) :
      (∑ z, block D H C (x,i) (z,k) * block D H C (y,j) (z,k)) =
        dot D x y * (H i k * H j k) +
        D x y * (H i k * C j k) + D y x * (C i k * H j k) +
        (if x=y then C i k * C j k else 0) := by
    have e : (∑ z, (D x z * H i k) * (D y z * H j k)) =
        dot D x y * (H i k * H j k) := by
      unfold dot
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    simp only [block, add_mul, mul_add, sum_add_distrib, e]
    by_cases n : x=y
    · subst y
      simp [mul_ite,ite_mul]
      ring
    · simp [mul_ite,ite_mul,n]
      ring
  unfold dot
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [each, sum_add_distrib, ← mul_sum]
  by_cases e : x=y <;> simp [e,dot]

private theorem self (h : BipSkew.Core D) (x : V) :
    dot D x x = (Fintype.card V : ℤ) - 1 := by
  have p (y : V) : D x y * D x y = 1 - if x=y then 1 else 0 := by
    by_cases e : x=y
    · subst y; simp [h.diag]
    rcases h.sign x y e with a|a <;> simp [e,a]
  simp [dot,p,sum_sub_distrib]

private theorem gram_bound (c : Bip.Full C) (i j : T) :
    - (Fintype.card T : ℤ) ≤ dot C i j := by
  have q (k : T) : -1 ≤ C i k * C j k := by
    rcases c i k with a|a <;> rcases c j k with b|b <;> rw [a,b] <;> decide
  simpa [dot] using
    (sum_le_sum (s := (univ : Finset T)) (fun k _ => q k))

private theorem gram_parity (c : Bip.Full C) (i j : T) :
    dot C i j % 2 = (Fintype.card T : ℤ) % 2 := by
  have r (k : T) : (C i k * C j k) % 2 = 1 % 2 := by
    rcases c i k with a|a <;> rcases c j k with b|b <;> rw [a,b] <;> decide
  simpa [dot] using Barrier.mod_sum 2 _ _ r

private theorem vanish (h : BipSkew.Core D) {x y : V} (e : x ≠ y)
    (b : Bip.Good (block D H C)) (i j : T) :
    |(∑ k, H i k * C j k) - (∑ k, C i k * H j k)| ≤ dot H i j := by
  have p := b.off (x,i) (y,j) (fun a => e (congrArg Prod.fst a))
  have q := b.off (y,i) (x,j) (fun a => e.symm (congrArg Prod.fst a))
  rw [products, h.corr x y e, ite_eq_right e, h.skew y x] at p
  rw [products, h.corr y x e.symm, ite_eq_right e.symm, h.skew y x] at q
  rcases h.sign x y e with t|t <;> rw [t] at p q <;> rw [abs_le] <;> constructor <;> linarith

theorem forced {m : ℕ} (size : Fintype.card T = 4*m)
    (big : 2*m+2 ≤ Fintype.card V) (h : BipSkew.Core D)
    (full : Bip.Full (block D H C)) (b : Bip.Good (block D H C))
    (bt : Bip.Good (Bip.tr (block D H C))) : Compatible H C := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,e⟩ := exists_pair_ne V
  have hs : Bip.Full H := by
    intro i j
    have s := full (x,i) (y,j)
    rcases h.sign x y e with a|a <;> simp [block,e,a,Sign] at s ⊢ <;> omega
  have cs : Bip.Full C := by
    intro i j
    simpa [block,h.diag] using full (x,i) (x,j)
  have inner (i j : T) (ne : i ≠ j) : dot H i j = 0 ∧ dot C i j ≤ 0 := by
    have n := le_trans (abs_nonneg _) (vanish h e b i j)
    have a := gram_bound cs i j
    have p := b.off (x,i) (x,j) (fun q => ne (congrArg Prod.snd q))
    rw [products, self h, h.diag, zero_mul, zero_mul, ite_eq_left rfl] at p
    have g := gram_parity hs i j
    have u : dot H i j = 0 := by
      by_contra o
      have r : 2 ≤ dot H i j := by omega
      have s : 0 ≤ (Fintype.card V : ℤ) - 1 := by omega
      have c : (Fintype.card T : ℤ) < 2 * ((Fintype.card V : ℤ) - 1) := by omega
      linarith [mul_le_mul_of_nonneg_left r s]
    refine ⟨u,?_⟩
    rwa [u,mul_zero,add_zero,add_zero,zero_add] at p
  refine ⟨⟨hs,fun i j n => (inner i j n).1⟩,cs,?_,?_,?_,fun i j n => (inner i j n).2⟩
  · intro i
    rw [← rows (H := H) h x, b.rows]
  · intro i
    have t : Bip.tr (block D H C) = block (Bip.tr D) (tr H) (tr C) := by
      funext u v
      simp only [Bip.tr,tr,block,eq_comm (a := v.1) (b := u.1)]
    rw [t] at bt
    rw [← rows (H := tr H) h.transpose x, bt.rows]
  · intro i j
    by_cases u : i = j
    · subst j
      exact sum_congr rfl fun _ _ => mul_comm _ _
    have a := vanish h e b i j
    rw [(inner i j u).1] at a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

/-- A Ramsey colouring of this block form is impossible when m ≡ 3 mod 4. -/
theorem impossible {m n : ℕ} (size : Fintype.card T = 4*m)
    (big : 2*m+2 ≤ Fintype.card V) (r : m % 4 = 3) (h : BipSkew.Core D)
    (full : Bip.Full (block D H C)) (card : Fintype.card V * m + 1 = n)
    (p : Bip.AvoidRows (block D H C) n) (q : Bip.AvoidRows (Bip.tr (block D H C)) n) :
    False := by
  have hv : 3 ≤ n := by
    have a : 3 ≤ m := by omega
    have t : 1 ≤ Fintype.card V := by omega
    nlinarith
  have z : Fintype.card (V × T) + 4 = 4*n := by
    rw [Fintype.card_prod,size,← card]; ring
  obtain ⟨a,b⟩ := Bip.rigidity hv z full p q
  exact restriction (forced size big h full a b) size r

end Book.SkewPair

/-! ## Rectangle -/

/-!
# Rectangles with few exceptions and Paley-invariant colourings
-/

namespace Book.Bip
open Finset
variable {R S W : Type} [Fintype R] [Fintype S] [Fintype W] {A : W → W → ℤ}

/-- Sum of a selected family of rows in one colour orientation. -/
def excess (A : W → W → ℤ) (f : R → W) (t : ℤ) (w : W) := ∑ i, t * A (f i) w

private theorem norm_excess (c : Full A) (g : Good A) (f : R ↪ W)
    {t : ℤ} (s : Sign t) :
    ∑ w, (excess A f t w)^2 ≤ (Fintype.card R : ℤ) * Fintype.card W := by
  classical
  have e (i j : R) :
      (∑ w, t * A (f i) w * (t * A (f j) w)) = dot A (f i) (f j) := by
    apply sum_congr rfl
    intro w _
    rcases s with a|a <;> rw [a] <;> ring
  have b (i : R) : (∑ j, dot A (f i) (f j)) ≤ (Fintype.card W : ℤ) := by
    have h := sum_le_sum (s := (univ : Finset R))
      (f := fun j => dot A (f i) (f j))
      (g := fun j => if i = j then (Fintype.card W : ℤ) else 0)
      (fun j _ => by
        by_cases a : i = j
        · simp [a,c.diag]
        rw [ite_eq_right a]
        exact g.off _ _ (f.injective.ne a))
    simpa using h
  calc
    _ = ∑ i, ∑ j, dot A (f i) (f j) := by
      simp only [excess, sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [e]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _i : R, (Fintype.card W : ℤ) := sum_le_sum fun i _ => b i
    _ = _ := by simp

/-- If each of s selected columns has colour excess at least d on r rows,
then s·d(d+1) ≤ r·N. No symmetry or group structure is used. -/
theorem rectangle_bound (c : Full A) (g : Good A) (f : R ↪ W) (u : S ↪ W)
    {t d : ℤ} (s : Sign t) (p : 0 ≤ d)
    (b : ∀ j, d ≤ excess A f t (u j)) :
    (Fintype.card S : ℤ) * (d * (d+1)) ≤ (Fintype.card R : ℤ) * Fintype.card W := by
  classical
  let h := excess A f t
  let F (w : W) := h w ^ 2 + h w
  have pos (w : W) : 0 ≤ F w := by
    unfold F
    rcases show 0 ≤ h w ∨ h w ≤ -1 by omega with e|e
    · exact add_nonneg (sq_nonneg _) e
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show h w ≤ 0 by omega)
      (show h w + 1 ≤ 0 by omega)]
  have zero : ∑ w, h w = 0 := by
    unfold h excess
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum, show (∑ w, A (f i) w) = 0 from g.rows _, mul_zero]
  calc
    _ = ∑ _ : S, d * (d+1) := by simp
    _ ≤ ∑ j, F (u j) := by
      apply sum_le_sum
      intro j _
      have r : d ≤ h (u j) := b j
      unfold F
      nlinarith
    _ = ∑ w ∈ univ.map u, F w := (sum_map _ _ _).symm
    _ ≤ ∑ w, F w := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => pos w)
    _ ≤ _ := by
      unfold F
      rw [sum_add_distrib,zero,add_zero]
      exact norm_excess c g f s

/-- With r≥2 rows and r columns, allowing one exception per column still
forces r(r−3) + 2 ≤ N. -/
theorem nearly_constant (c : Full A) (g : Good A) (f u : R ↪ W)
    (n : 2 ≤ Fintype.card R) {t : ℤ} (s : Sign t)
    (off : ∀ i j, i ≠ j → A (f i) (u j) = t) :
    (Fintype.card R : ℤ) * (Fintype.card R - 3 : ℤ) + 2 ≤ Fintype.card W := by
  classical
  have b (j : R) : (Fintype.card R : ℤ) - 2 ≤ excess A f t (u j) := by
    have r (i : R) : 1 - (if i = j then (2 : ℤ) else 0) ≤ t * A (f i) (u j) := by
      by_cases e : i = j
      · rw [ite_eq_left e]
        rcases s with a|a <;> rcases c (f i) (u j) with k|k <;> rw [a,k] <;> decide
      rw [ite_eq_right e,off i j e]
      rcases s with a|a <;> rw [a] <;> decide
    simpa [sum_sub_distrib,excess] using sum_le_sum (s := univ) (fun i _ => r i)
  have q := rectangle_bound c g f u s (by omega) b
  have p : (0 : ℤ) < Fintype.card R := by omega
  apply le_of_mul_le_mul_left _ p
  linarith

end Book.Bip

/-! ## Invariant -/

/-!
# Obstruction for colourings invariant under a tournament
-/

namespace Book.SkewPair
open Finset

variable {V T : Type} [Fintype V] [Fintype T] {D : V → V → ℤ}
    {A : V × T → V × T → ℤ}

/-- Each ordered pair of layers may use three arbitrary colours, one on
the diagonal and one on each orientation of the tournament. -/
def Invariant (D : V → V → ℤ) (A : V × T → V × T → ℤ) : Prop :=
  ∀ x y u v, D x y = D u v → ∀ i j, A (x,i) (y,j) = A (u,i) (v,j)

private def layer (i : T) : V ↪ V × T where
  toFun x := (x,i)
  inj' _ _ h := congrArg Prod.fst h

private theorem opposite (h : BipSkew.Core D) (a : Invariant D A)
    (c : Bip.Full A) (g : Bip.Good A) (big : Fintype.card T + 3 ≤ Fintype.card V)
    {x y : V} (ne : x ≠ y) (i j : T) :
    A (x,i) (y,j) = -A (y,i) (x,j) := by
  have k : A (x,i) (y,j) ≠ A (y,i) (x,j) := by
    intro e
    have r (u v : V) (t : u ≠ v) : A (layer i u) (layer j v) = A (x,i) (y,j) := by
      change A (u,i) (v,j) = _
      have o : D u v = D x y ∨ D u v = D y x := by
        rw [h.skew y x]
        rcases h.sign u v t with d|d <;> rcases h.sign x y ne with f|f <;> omega
      rcases o with q|q
      · exact a u v x y q i j
      exact (a u v y x q i j).trans e.symm
    have z := Bip.nearly_constant c g (layer i) (layer j) (by omega) (c _ _) r
    rw [Fintype.card_prod] at z
    push_cast at z
    have s : (Fintype.card T : ℤ) ≤ Fintype.card V - 3 := by omega
    linarith [mul_le_mul_of_nonneg_left s (Int.natCast_nonneg (Fintype.card V))]
  rcases c (x,i) (y,j) with p|p <;> rcases c (y,i) (x,j) with q|q <;> omega

/-- For each layer pair the two orientations must be opposite when the
tournament is at least three vertices larger than the number of layers. -/
theorem normal_form [DecidableEq V] (h : BipSkew.Core D) (a : Invariant D A)
    (c : Bip.Full A) (g : Bip.Good A) (big : Fintype.card T + 3 ≤ Fintype.card V) :
    ∃ H C, A = block D H C := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,e⟩ := exists_pair_ne V
  refine ⟨fun i j => D x y * A (x,i) (y,j), fun i j => A (x,i) (x,j),?_⟩
  funext ⟨u,i⟩ ⟨v,j⟩
  by_cases z : u = v
  · subst v
    simpa [block,h.diag] using a u u x x (by rw [h.diag,h.diag]) i j
  change _ = D u v * (D x y * A (x,i) (y,j)) + (if u = v then _ else 0)
  rw [ite_eq_right z,add_zero,← mul_assoc]
  have t : D x y * D x y = 1 := by
    rcases h.sign x y e with b|b <;> rw [b] <;> decide
  have v' : D u v = D x y ∨ D u v = D y x := by
    rw [h.skew y x]
    rcases h.sign u v z with d|d <;> rcases h.sign x y e with f|f <;> omega
  rcases v' with q|q
  · rw [q,t,one_mul]
    exact a u v x y q i j
  rw [q,h.skew y x,neg_mul,t,neg_one_mul,opposite h a c g big e i j,neg_neg]
  exact a u v y x q i j

/-- At n = m·q+1, no colouring constant on the three classes of a q-point
skew conference core can give a lower witness when m ≡ 3 mod 4 and
q ≥ 4m+3. This is an exclusion of a family of witnesses, not a Ramsey
upper bound. -/
theorem no_invariant {m n : ℕ} (size : Fintype.card T = 4*m)
    (big : 4*m+3 ≤ Fintype.card V) (r : m % 4 = 3) (h : BipSkew.Core D)
    (a : Invariant D A) (c : Bip.Full A) (card : Fintype.card V * m + 1 = n) :
    ¬(Bip.AvoidRows A n ∧ Bip.AvoidRows (Bip.tr A) n) := by
  classical
  rintro ⟨p,q⟩
  have hv : 3 ≤ n := by
    have u : 3 ≤ m := by omega
    have t : 1 ≤ Fintype.card V := by omega
    nlinarith
  have z : Fintype.card (V × T) + 4 = 4*n := by
    rw [Fintype.card_prod,size,← card]; ring
  obtain ⟨H,C,rfl⟩ := normal_form h a c (Bip.rigidity hv z c p q).1 (by omega)
  exact impossible size (by omega) r h c card p q

theorem no_238 (hv : Fintype.card V = 79) (ht : Fintype.card T = 12)
    (h : BipSkew.Core D) (a : Invariant D A) (c : Bip.Full A) :
    ¬(Bip.AvoidRows A 238 ∧ Bip.AvoidRows (Bip.tr A) 238) :=
  no_invariant (m := 3) ht (by omega) (by decide) h a c (by omega)

theorem no_218 (hv : Fintype.card V = 31) (ht : Fintype.card T = 28)
    (h : BipSkew.Core D) (a : Invariant D A) (c : Bip.Full A) :
    ¬(Bip.AvoidRows A 218 ∧ Bip.AvoidRows (Bip.tr A) 218) :=
  no_invariant (m := 7) ht (by omega) (by decide) h a c (by omega)

end Book.SkewPair
