import BookRamsey
import Mathlib.Data.Matrix.Mul
import BookComplementary
import BookSaturation

/-! ## SplitProjection -/

/-!
# An integral projection onto the row space

Orthogonal projection in a form requiring no denominators or choice of
basis. The same positive scaling works for every right hand side.
-/

namespace Book.SplitNorm
open Matrix Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem definite {w : Y → ℤ} (h : w ⬝ᵥ w ≤ 0) : w = 0 := by
  funext i
  have a : w i * w i ≤ w ⬝ᵥ w :=
    single_le_sum (f := fun j => w j * w j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (a.trans h) (mul_self_nonneg _))

private def Perp (B : Matrix X Y ℤ) (s : Finset X) (z : Y → ℤ) :=
  ∀ i ∈ s, B i ⬝ᵥ z = 0

private theorem project_aux (B : Matrix X Y ℤ) (s : Finset X) :
    ∃ t : ℤ, 0 < t ∧ ∀ y : Y → ℤ, ∃ (x : X → ℤ) (z : Y → ℤ),
      t • y = Bᵀ *ᵥ x + z ∧ Perp B s z ∧
      ∀ v, Perp B s v → z ⬝ᵥ v = t * (y ⬝ᵥ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,fun y => ⟨0,y,by simp,by simp [Perp],by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨t,ht,approx⟩ := ih
    obtain ⟨l,w,hw,ow,cw⟩ := approx (B i)
    have grow (v : Y → ℤ) : Perp B (insert i s) v ↔ B i ⬝ᵥ v = 0 ∧ Perp B s v := by
      simp [Perp]
    by_cases pos : 0 < w ⬝ᵥ w
    · let a := w ⬝ᵥ w
      refine ⟨a*t, mul_pos pos ht, fun y => ?_⟩
      obtain ⟨x,z,hz,oz,cz⟩ := approx y
      let b := w ⬝ᵥ z
      refine ⟨a • x - b • l + (b*t) • Pi.single i 1, a • z - b • w, ?_, ?_, ?_⟩
      · rw [mul_smul,hz,mulVec_add,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,
          mulVec_single_one]
        have hcol : Bᵀ.col i = B i := rfl
        rw [hcol, mul_smul b,hw,smul_add,smul_add]
        abel
      · rw [grow]
        constructor
        · apply mul_left_cancel₀ ht.ne'
          rw [mul_zero,← cw _ (show Perp B s (a • z - b • w) from by
            intro j hj
            rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,oz j hj,ow j hj]
            simp)]
          rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
          exact sub_eq_zero.mpr (mul_comm a b)
        · intro j hj
          rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,oz j hj,ow j hj]
          simp
      · intro v ov
        obtain ⟨iv,sv⟩ := (grow v).mp ov
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, cw _ sv, iv, cz _ sv]
        simp [mul_assoc]
    · have eq := definite (le_of_not_gt pos)
      refine ⟨t, ht, fun y => ?_⟩
      obtain ⟨x,z,hz,oz,cz⟩ := approx y
      refine ⟨x,z,hz, (grow z).mpr ⟨?_,oz⟩, fun v ov => cz v ((grow v).mp ov).2⟩
      apply mul_left_cancel₀ ht.ne'
      rw [mul_zero,← cw z oz,eq,zero_dotProduct]

theorem project (B : Matrix X Y ℤ) :
    ∃ t : ℤ, 0 < t ∧ ∀ y : Y → ℤ, ∃ (x : X → ℤ) (z : Y → ℤ),
      t • y = Bᵀ *ᵥ x + z ∧ B *ᵥ z = 0 := by
  obtain ⟨t,ht,h⟩ := project_aux B univ
  refine ⟨t,ht, fun y => ?_⟩
  obtain ⟨x,z,hz,oz,_⟩ := h y
  exact ⟨x,z,hz,funext (fun i => oz i (mem_univ i))⟩

end Book.SplitNorm

/-! ## SplitRows -/

/-!
# Filling in the missing inner products

The two diagonal blocks of the square of a symmetric integer matrix
are both d times the identity. We construct an integer matrix of the
same size with *all* rows orthogonal, up to one common scale. There
is no condition on the off-diagonal blocks of the original square.
-/

namespace Book.SplitNorm
open Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
  {A : Matrix X X ℤ} {B : Matrix X Y ℤ} {C : Matrix Y Y ℤ} {d : ℤ}

structure Pair (A : Matrix X X ℤ) (B : Matrix X Y ℤ) (C : Matrix Y Y ℤ) (d : ℤ) : Prop where
  left : Aᵀ = A
  right : Cᵀ = C
  top : ∀ v : X → ℤ, A *ᵥ A *ᵥ v + B *ᵥ Bᵀ *ᵥ v = d • v
  bottom : ∀ v : Y → ℤ, C *ᵥ C *ᵥ v + Bᵀ *ᵥ B *ᵥ v = d • v

namespace Pair

private theorem adjoint (B : Matrix X Y ℤ) (x : X → ℤ) (y : Y → ℤ) :
    (Bᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ B *ᵥ y := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec]

private theorem symmetric (h : Aᵀ = A) (x y : X → ℤ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  simpa only [h] using adjoint A x y

private theorem commute (p : Pair A B C d) (x : X → ℤ) :
    A *ᵥ B *ᵥ Bᵀ *ᵥ x = B *ᵥ Bᵀ *ᵥ A *ᵥ x := by
  apply add_left_cancel (a := A *ᵥ A *ᵥ A *ᵥ x)
  rw [← mulVec_add, p.top, mulVec_smul, p.top]

private theorem preserves (p : Pair A B C d) {z : Y → ℤ} (k : B *ᵥ z = 0) :
    B *ᵥ C *ᵥ z = 0 := by
  have r := p.bottom z
  rw [k,mulVec_zero,add_zero] at r
  have e : Bᵀ *ᵥ B *ᵥ C *ᵥ z = 0 := by
    have u := p.bottom (C *ᵥ z)
    rw [r, mulVec_smul] at u
    exact add_left_cancel (u.trans (add_zero _).symm)
  apply definite
  rw [← adjoint B,e,zero_dotProduct]

private theorem cross (p : Pair A B C d) (v x : X → ℤ) :
    (A *ᵥ v) ⬝ᵥ B *ᵥ Bᵀ *ᵥ x = (Bᵀ *ᵥ v) ⬝ᵥ Bᵀ *ᵥ A *ᵥ x := by
  rw [symmetric p.left,p.commute,adjoint]

private def upper (A : Matrix X X ℤ) (B : Matrix X Y ℤ) (v : X → ℤ) : X ⊕ Y → ℤ :=
  Sum.elim (A *ᵥ v) (Bᵀ *ᵥ v)

private def lower (A : Matrix X X ℤ) (B : Matrix X Y ℤ) (C : Matrix Y Y ℤ)
    (x : X → ℤ) (z : Y → ℤ) : X ⊕ Y → ℤ :=
  Sum.elim (B *ᵥ Bᵀ *ᵥ x) (C *ᵥ z - Bᵀ *ᵥ A *ᵥ x)

private theorem upper_dot (p : Pair A B C d) (v w : X → ℤ) :
    upper A B v ⬝ᵥ upper A B w = d * (v ⬝ᵥ w) := by
  unfold upper
  rw [sumElim_dotProduct_sumElim, symmetric p.left, adjoint, ← dotProduct_add, p.top,
    dotProduct_smul, smul_eq_mul]

private theorem mixed_dot (p : Pair A B C d) (v x : X → ℤ)
    {z : Y → ℤ} (k : B *ᵥ z = 0) :
    upper A B v ⬝ᵥ lower A B C x z = 0 := by
  unfold upper lower
  rw [sumElim_dotProduct_sumElim, dotProduct_sub, p.cross, adjoint B v (C *ᵥ z),
    p.preserves k, dotProduct_zero, zero_sub, add_neg_cancel]

private theorem lower_dot (p : Pair A B C d) (x y : X → ℤ)
    {z w : Y → ℤ} (k : B *ᵥ z = 0) (l : B *ᵥ w = 0) :
    lower A B C x z ⬝ᵥ lower A B C y w =
      d * ((Bᵀ *ᵥ x + z) ⬝ᵥ (Bᵀ *ᵥ y + w)) := by
  have e : (C *ᵥ z) ⬝ᵥ C *ᵥ w = d * (z ⬝ᵥ w) := by
    have r := p.bottom w
    rw [l, mulVec_zero, add_zero] at r
    rw [symmetric p.right, r, dotProduct_smul, smul_eq_mul]
  have f : (B *ᵥ Bᵀ *ᵥ x) ⬝ᵥ (B *ᵥ Bᵀ *ᵥ y) +
      (Bᵀ *ᵥ A *ᵥ x) ⬝ᵥ Bᵀ *ᵥ A *ᵥ y = d * ((Bᵀ *ᵥ x) ⬝ᵥ Bᵀ *ᵥ y) := by
    rw [← p.cross, add_comm, ← add_dotProduct, p.top, smul_dotProduct, smul_eq_mul,adjoint]
  unfold lower
  rw [sumElim_dotProduct_sumElim, sub_dotProduct, dotProduct_sub, dotProduct_sub, e,
    dotProduct_transpose_mulVec, p.preserves k, dotProduct_zero, adjoint B (A *ᵥ x) (C *ᵥ w),
    p.preserves l, dotProduct_zero, add_dotProduct, dotProduct_add, dotProduct_add,
    adjoint B x w, l, dotProduct_zero, dotProduct_transpose_mulVec B z y, k,dotProduct_zero]
  linear_combination f

private theorem atom {I : Type} [Fintype I] [DecidableEq I] (t d : ℤ) (i j : I) :
    d * ((t • Pi.single i (1:ℤ)) ⬝ᵥ (t • Pi.single j 1)) =
      if i = j then d * t^2 else 0 := by
  by_cases e : i = j
  · subst j
    rw [smul_dotProduct,dotProduct_smul,single_dotProduct]
    simp [pow_two]
  rw [smul_dotProduct,dotProduct_smul,single_dotProduct]
  simp [e]

theorem complete [DecidableEq X] [DecidableEq Y] (p : Pair A B C d) :
    ∃ (t : ℤ) (P : X ⊕ Y → X ⊕ Y → ℤ), 0 < t ∧ Orthogonal.Orth P (d*t^2) := by
  obtain ⟨t,ht,proj⟩ := project B
  let x (j : Y) := (proj (Pi.single j 1)).choose
  let z (j : Y) := (proj (Pi.single j 1)).choose_spec.choose
  have h (j : Y) : t • Pi.single j 1 = Bᵀ *ᵥ (x j) + z j ∧ B *ᵥ (z j) = 0 :=
    (proj (Pi.single j 1)).choose_spec.choose_spec
  let L (i : X) := upper A B (t • Pi.single i 1)
  let R (j : Y) := lower A B C (x j) (z j)
  refine ⟨t,Sum.elim L R,ht,?_⟩
  intro i j
  change (Sum.elim L R i) ⬝ᵥ (Sum.elim L R j) = _
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, Sum.inl.injEq]
      exact (p.upper_dot (t • Pi.single i 1) (t • Pi.single j 1)).trans (atom t d i j)
    | inr j =>
      rw [ite_eq_right (by simp)]
      exact p.mixed_dot (t • Pi.single i 1) (x j) (h j).2
  | inr i =>
    cases j with
    | inl j =>
      rw [dotProduct_comm]
      rw [ite_eq_right (by simp)]
      exact p.mixed_dot (t • Pi.single j 1) (x i) (h i).2
    | inr j =>
      have e := p.lower_dot (x i) (x j) (h i).2 (h j).2
      rw [← (h i).1, ← (h j).1, atom] at e
      simp only [Sum.elim_inr, Sum.inr.injEq]
      exact e

theorem two_squares (d : ℕ) (p : Pair A B C d) (size : (Fintype.card X + Fintype.card Y) % 4 = 2) :
    ∃ a b : ℕ, d = a^2+b^2 := by
  classical
  obtain ⟨t,P,ht,h⟩ := p.complete
  have nt : (t.toNat:ℤ) = t := by omega
  have u : Orthogonal.Orth P ((d*t.toNat^2 : ℕ):ℤ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,nt] using h
  obtain ⟨a,b,e⟩ := Orthogonal.two_squares _ u (by simpa only [Fintype.card_sum] using size)
  refine Circle.nat_result d t a b ht ?_
  have r := congrArg (fun n : ℕ => (n:ℤ)) e.symm
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,nt] using r

end Pair
end Book.SplitNorm

/-! ## SplitNorm -/

/-!
# Two orthogonal classes in a symmetric matrix

In order 2 modulo 4, a common integral squared length for two classes of
pairwise orthogonal rows must be representable by two integral squares.
-/

namespace Book.SplitNorm
open Matrix Finset

private theorem block {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {A : Matrix X X ℤ} {B : Matrix X Y ℤ} {d : ℤ}
    (s : Aᵀ = A)
    (gram : ∀ i j, (A i ⬝ᵥ A j) + (B i ⬝ᵥ B j) = if i=j then d else 0)
    (v : X → ℤ) : A *ᵥ A *ᵥ v + B *ᵥ Bᵀ *ᵥ v = d • v := by
  have g : A*Aᵀ + B*Bᵀ = diagonal (fun _ => d) := by
    ext i j
    rw [diagonal_apply]
    exact gram i j
  rw [s] at g
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, g, diagonal_const_mulVec]

theorem two_squares {V : Type} [Fintype V] (K : V → V → ℤ) (d : ℕ)
    (size : Fintype.card V % 4 = 2) (sym : ∀ i j, K i j = K j i)
    (diag : ∀ i, dot K i i = d)
    (label : V → Bool) (orth : ∀ i j, i ≠ j → label i = label j → dot K i j = 0) :
    ∃ a b : ℕ, d = a^2+b^2 := by
  classical
  let X := {i // label i = true}
  let Y := {i // ¬ label i = true}
  let e : X ⊕ Y ≃ V := Equiv.sumCompl (fun i => label i = true)
  have full (i j : V) : dot K i j =
      (∑ x : X, K i x.val * K j x.val) + (∑ y : Y, K i y.val * K j y.val) := by
    unfold dot
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  let A : Matrix X X ℤ := Matrix.of (fun i j => K i.val j.val)
  let B : Matrix X Y ℤ := Matrix.of (fun i j => K i.val j.val)
  let C : Matrix Y Y ℤ := Matrix.of (fun i j => K i.val j.val)
  have a : Aᵀ = A := by ext i j; exact sym j.val i.val
  have c : Cᵀ = C := by ext i j; exact sym j.val i.val
  have size' := Fintype.card_congr e
  rw [Fintype.card_sum] at size'
  refine Pair.two_squares d (A := A) (B := B) (C := C) ⟨a,c,block a ?_, ?_⟩ (by omega)
  · intro i j
    change (∑ x : X, K i.val x.val * K j.val x.val) +
      (∑ y : Y, K i.val y.val * K j.val y.val) = _
    rw [← full]
    split
    · subst j
      exact diag _
    next h => exact orth _ _ (fun f => h (Subtype.ext f)) (i.property.trans j.property.symm)
  · have bt (i : Y) : Bᵀ i = (fun x : X => K i.val x.val) := by
      funext x
      exact sym _ _
    have gr (i j : Y) : (C i ⬝ᵥ C j) + (Bᵀ i ⬝ᵥ Bᵀ j) =
        if i=j then (d:ℤ) else 0 := by
      rw [bt,bt,add_comm]
      change (∑ x : X, K i.val x.val * K j.val x.val) +
        (∑ y : Y, K i.val y.val * K j.val y.val) = _
      rw [← full]
      split
      · subst j
        exact diag _
      next h =>
        have u := i.property
        have v := j.property
        exact orth _ _ (fun f => h (Subtype.ext f)) (by simp_all only [Bool.not_eq_true])
    simpa only [transpose_transpose] using block c gr

end Book.SplitNorm

/-! ## SplitDeficit -/

/-!
# An arithmetic obstruction to bipartite deficits

The vertices are labelled in two arbitrary classes. If all edges inside
each class have their maximum page count, an integer attached to the
common absolute deviation of the blue degrees must be a sum of two
squares. A complementary pair produces just such a labelling.
-/

namespace Book
open Finset

namespace Saturation
variable {V : Type} [Fintype V] {K : V → V → ℤ} {n : ℕ}

theorem Regular.split (r : Regular K n) (s : V → Bool)
    (h : ∀ i j, i ≠ j → s i = s j → dot K i j = 0) :
    ∃ a b : ℕ, 4*n-3 = a^2+b^2 := by
  classical
  have sz := r.size
  refine SplitNorm.two_squares K _ (by omega) r.valid.1 (fun i => ?_) s h
  rw [square_diag r.valid r.diag]
  omega

/-- The graph of unsaturated edges in any regular witness in this
progression cannot be bipartite. -/
theorem Regular.deficit [DecidableEq V] {k : ℕ} (r : Regular K (121*k+64))
    (s : V → Bool) :
    ∃ i j, i ≠ j ∧ s i = s j ∧
      (pages K (K i j) i j).card + (if K i j = 1 then 1 else 2) < 121*k+64 := by
  by_contra! e
  apply KTwo.not_two_squares (d := 4*(121*k+64)-3) (p := 11)
    (by decide) (by decide) (by omega) (by norm_num; omega)
  apply r.split s
  intro i j ne ij
  have le := r.off i j ne
  have v := r.page_equation i j ne
  have g := e i j ne ij
  by_cases w : K i j = 1 <;> simp only [w,↓reduceIte] at v g <;> omega

end Saturation

namespace Complementary
variable {V : Type} [Fintype V] [DecidableEq V] {n d : ℕ} {c : V → V → Bool} {p q : V}

/-- This condition is weaker than regularity. Opposite deviations are allowed. -/
def Deviation (c : V → V → Bool) (n d : ℕ) : Prop :=
  ∀ x, (neighbours c x univ).card + 1 + d = 2*n ∨
       (neighbours c x univ).card + 1 = 2*n+d

private theorem matrix (sym : ∀ i j, c i j = c j i) : Valid (adjusted c) := by
  constructor
  · intro i j
    by_cases e : i=j
    · subst j; rfl
    simp [adjusted,e,Ne.symm e,sym i j]
  · intro i j e
    simp only [adjusted,e,↓reduceIte]
    cases c i j <;> simp [Sign,val]

private theorem adj_row (c : V → V → Bool) (i : V) :
    row (adjusted c) i = 1 + 2 * adjusted c i i := by
  have e (j : V) :
      adjusted c i j = signed c i j + if j = i then adjusted c i i else 0 := by
    by_cases h : j = i
    · subst j; simp [signed]
    simp [signed, adjusted, h, Ne.symm h]
  unfold row
  rw [sum_congr rfl (fun j _ => e j)]
  simp [sum_add_distrib,adjusted,row]
  ring

private theorem adjdegree (sym : ∀ i j, c i j = c j i) (x : V) :
    2 * ((neighbours c x univ).card : ℤ) = adjusted c x x + Fintype.card V := by
  have v : Valid (signed c) := by
    constructor
    · intro i j
      simp only [signed, sym i j, eq_comm (a := i) (b := j)]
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

private theorem norm (size : Fintype.card V + 2 = 4*n) (sym : ∀ i j, c i j = c j i)
    (dev : Deviation c n d) (x : V) :
    dot (adjusted c) x x = ((4*n-3+4*d^2:ℕ):ℤ) := by
  have dv : adjusted c x x = -2*(d:ℤ) ∨ adjusted c x x = 2*(d:ℤ) := by
    have a := dev x
    have b := adjdegree sym x
    omega
  have e (z : V) : adjusted c x z * adjusted c x z =
      1 + if z = x then adjusted c x x ^ 2 - 1 else 0 := by
    by_cases hz : z = x
    · subst z
      simp
      ring
    rcases (matrix sym).2 x z (Ne.symm hz) with f | f <;> norm_num [hz, f]
  unfold dot
  simp_rw [e]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq',
    mem_univ, ↓reduceIte]
  have sz : (Fintype.card V : ℤ) = ((4*n-3:ℕ):ℤ)+1 := by omega
  rw [sz,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  rcases dv with f|f <;> rw [f] <;> push_cast <;> ring

private theorem saturated_dot (size : Fintype.card V + 2 = 4*n)
    (sym : ∀ i j, c i j = c j i) (ne : p ≠ q) (t : Tight c n p q) :
    dot (adjusted c) p q = 0 := by
  have e := four_pages (matrix sym) ne
    (show adjusted c p q = val (c p q) by simp [adjusted,ne])
  rw [adj_row, adj_row] at e
  unfold Tight at t
  cases a : c p q <;> rw [a] at t e <;> simp only [val, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

theorem split_deviation (size : Fintype.card V + 2 = 4*n)
    (sym : ∀ i j, c i j = c j i) (dev : Deviation c n d)
    (s : V → Bool) (hs : ∀ i j, i ≠ j → s i = s j → Tight c n i j) :
    ∃ a b : ℕ, 4*n-3+4*d^2 = a^2+b^2 :=
  SplitNorm.two_squares (adjusted c) _ (by omega) (matrix sym).1 (norm size sym dev) s
    (fun i j ne h => saturated_dot size sym ne (hs i j ne h))

theorem Opposite.two_squares (op : Opposite c p q) (size : Fintype.card V + 2 = 4*n)
    (sym : ∀ i j, c i j = c j i) (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n)
    (dev : Deviation c n d) : ∃ a b : ℕ, 4*n-3+4*d^2 = a^2+b^2 := by
  have r := rigidity size sym red blue op.1 op.2
  let s (x : V) := if x=p then true else if x=q then false else c p x
  have ok (x : V) (h : x ∈ outside p q) : s x = c p x := by
    simp [s,(mem_outside.mp h).1,(mem_outside.mp h).2]
  have a (i j : V) (ne : i ≠ j) (h : s i = s j) (h' : i = p ∨ i = q) :
      dot (adjusted c) i j = 0 := by
    have hj : j ∈ outside p q := by
      rw [mem_outside]
      have f : s p ≠ s q := by simp [s,op.1.symm]
      rcases h' with rfl|rfl
      · exact ⟨ne.symm,fun u => f (h.trans (congrArg s u))⟩
      · exact ⟨fun u => f (h.trans (congrArg s u)).symm,ne.symm⟩
    rcases h' with rfl|rfl
    · exact saturated_dot size sym ne (r.mixed j hj).1
    · exact saturated_dot size sym ne (r.mixed j hj).2
  refine SplitNorm.two_squares (adjusted c) _ (by omega) (matrix sym).1 (norm size sym dev) s ?_
  intro i j ne h
  by_cases e : i=p ∨ i=q
  · exact a i j ne h e
  by_cases f : j=p ∨ j=q
  · exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (a j i ne.symm h.symm f)
  have hi := mem_outside.mpr (not_or.mp e)
  have hj := mem_outside.mpr (not_or.mp f)
  rw [ok i hi,ok j hj] at h
  exact saturated_dot size sym ne (r.saturated i hi j hj ne h)

theorem no_pair_64 (size : Fintype.card V = 254) (sym : ∀ i j, c i j = c j i)
    (red : ¬ Contains c false 63) (blue : ¬ Contains c true 64)
    (degree : ∀ i, (neighbours c i univ).card = 127) : ¬ Opposite c p q := by
  intro op
  have h := op.two_squares (n:=64) (d:=0) (by omega) sym red blue
    (fun i => Or.inl (by rw [degree]))
  exact KTwo.not_two_squares (d := 253) (p := 11) (by decide) (by decide)
    (by decide) (by decide) h

end Complementary
end Book
