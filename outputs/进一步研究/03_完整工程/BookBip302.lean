import BookRamsey
import BookBip302Gram
import BookBipRange377

/-! ## Bip302 -/

/-!
# Fourteen groups of size 32 and twenty-one groups of size 36

The upper left part is the certified core. Every other block is an
outer product of two balanced sign vectors. Distinct groups have
orthogonal rows. Within one group the two parts of the row Gram
matrix combine to give nonpositive off-diagonal entries. This argument
works for each direction of the core and so also covers the transpose.
-/
namespace Book.Bip302
open Finset
set_option maxHeartbeats 2000000

abbrev Vertex := (I × X) ⊕ (J × Y)

def board (r : Bool) : Vertex → Vertex → ℤ
  | .inl a, .inl b => core r a.1 a.2 b.1 b.2
  | .inl a, .inr b => D b.1 a.2 * U a.1 b.2
  | .inr b, .inl a => U a.1 b.2 * D b.1 a.2
  | .inr a, .inr b => V b.1 a.2 * V a.1 b.2

theorem reverse : Bip.tr (board false) = board true := by
  funext a b
  rcases a with ⟨i,x⟩ | ⟨j,y⟩ <;> rcases b with ⟨k,t⟩ | ⟨l,z⟩
  · exact swapped k t i x
  all_goals exact mul_comm _ _

private theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> unfold Sign <;> decide

theorem full (r : Bool) : Bip.Full (board r) := by
  intro a b
  rcases a with ⟨i,x⟩ | ⟨j,y⟩ <;> rcases b with ⟨k,t⟩ | ⟨l,z⟩
  · exact signs _ _
  all_goals exact sign_mul (signs _ _) (signs _ _)

theorem balanced (r : Bool) (a : Vertex) : row (board r) a = 0 := by
  unfold row
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rcases a with ⟨i,x⟩ | ⟨j,y⟩
  · simp only [board,core,balK,← mul_sum,balU,mul_zero,sum_const_zero,add_zero]
  · simp only [board,← mul_sum,balD,balV,mul_zero,sum_const_zero,add_zero]

private theorem factor {A : Type} [Fintype A] (f g : A → ℤ) (a b : ℤ) :
    (∑ z, a*f z * (b*g z)) = a*b * (∑ z, f z*g z) := by
  rw [mul_sum]
  exact sum_congr rfl fun z _ => mul_mul_mul_comm a (f z) b (g z)

private theorem symmetry (r : Bool) (a b : Vertex) :
    dot (board r) a b = dot (board r) b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem small (r : Bool) (i k : I) (x y : X)
    (le : i.val ≤ k.val) (ne : ((i,x) : I × X) ≠ (k,y)) :
    dot (board r) (.inl (i,x)) (.inl (k,y)) ≤ 0 := by
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have gram (j : J) :
      (∑ z, D j x * U i z * (D j y * U k z)) =
      D j x * D j y * (if i=k then 36 else 0) := by
    rw [factor (U i) (U k), gramU]
  simp only [board,core,gramK,gram,← sum_mul]
  rw [lab,lab,score _ _ (label_range r i x) (label_range r k y)]
  have h := measured r i k le x y
  dsimp only at h
  by_cases e : i=k
  · subst k
    have xy : x ≠ y := fun t => ne (by rw [t])
    simp only [↓reduceIte] at h ⊢
    have t := small_bound x y xy
    omega
  · simp only [ite_eq_right e,mul_zero,add_zero] at h ⊢
    omega

private theorem large (r : Bool) (j l : J) (x y : Y)
    (ne : ((j,x) : J × Y) ≠ (l,y)) :
    dot (board r) (.inr (j,x)) (.inr (l,y)) ≤ 0 := by
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have left (i : I) :
      (∑ z, U i x * D j z * (U i y * D l z)) =
      U i x * U i y * (if j=l then 32 else 0) := by
    rw [factor (D j) (D l),gramD]
  have right (k : J) :
      (∑ z, V k x * V j z * (V k y * V l z)) =
      V k x * V k y * (if j=l then 36 else 0) := by
    rw [factor (V j) (V l),gramV]
  simp only [board,left,right,← sum_mul]
  by_cases e : j=l
  · subst l
    have xy : x ≠ y := fun t => ne (by rw [t])
    simp only [↓reduceIte]
    have t := large_bound x y xy
    omega
  · simp [e]

private theorem mixed (r : Bool) (i : I) (x : X) (j : J) (y : Y) :
    dot (board r) (.inl (i,x)) (.inr (j,y)) = 0 := by
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have left (k : I) :
      (∑ z, K (lab r i x k) z * (U k y * D j z)) = 0 := by
    have t := factor (K (lab r i x k)) (D j) 1 (U k y)
    simpa only [one_mul,gramKD,mul_zero] using t
  have right (l : J) :
      (∑ z, D l x * U i z * (V l y * V j z)) = 0 := by
    rw [factor (U i) (V j),gramUV,mul_zero]
  simp only [board,core,left,right,sum_const_zero,add_zero]

theorem good (r : Bool) : Bip.Good (board r) := by
  refine ⟨balanced r,?_⟩
  rintro (⟨i,x⟩ | ⟨j,y⟩) (⟨k,t⟩ | ⟨l,z⟩) h
  · rcases le_total i.val k.val with le|le
    · exact small r i k x t le (fun e => h (congrArg Sum.inl e))
    rw [symmetry]
    exact small r k i t x le (fun e => h (congrArg Sum.inl e.symm))
  · exact le_of_eq (mixed r i x l z)
  · rw [symmetry]
    exact le_of_eq (mixed r k t j y)
  · exact large r j l y z (fun e => h (congrArg Sum.inr e))

end Book.Bip302

namespace Book.Bip
open Bip302

theorem value_302 : IsRamsey 302 1205 := by
  refine exact_of_good (n := 302) (full false) (good false) ?_ (by decide) ?_
  · rw [Bip302.reverse]
    exact good true
  · simp [Vertex,I,J,X,Y]

end Book.Bip

/-! ## BipComplete377 -/

/-!
# Exact bipartite Ramsey numbers with no exceptions through 377
-/
namespace Book.Bip

theorem through_377 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 377) : IsRamsey n (4*n-3) := by
  by_cases h : n=302
  · subst n
    exact value_302
  exact through_377_except_302 n lo hi h

end Book.Bip
