import BookRamsey

/-! ## WeightGram -/

/-!
# A local bound on a critical book colouring

At order N=2(a+b), shift the diagonal to the signed degree minus
k=b-a. The new row sums are 2Aii + k. Off the diagonal, the Gram
entries are nonpositive multiples of four, including for irregular
colourings. Negating A exchanges the two colours.
-/
namespace Book.Degree
open Finset

variable {X : Type} [Fintype X] {A : X → X → ℤ} {k : ℤ}

structure Window (A : X → X → ℤ) (k : ℤ) : Prop where
  valid : Valid A
  total : ∀ i, row A i = 2*A i i+k
  step : ∀ i j, i ≠ j → dot A i j = 0 ∨ dot A i j ≤ -4

theorem Window.reverse (w : Window A k) : Window (fun i j => -A i j) (-k) := by
  refine ⟨⟨fun i j => congrArg Neg.neg (w.valid.1 i j),?_⟩,?_,?_⟩
  · intro i j ne
    change Sign (-A i j)
    unfold Sign
    rcases w.valid.2 i j ne with e|e <;> rw [e] <;> decide
  · intro i
    simp only [row,sum_neg_distrib]
    have z := w.total i
    unfold row at z
    linarith
  · intro i j ne
    simpa only [dot,neg_mul_neg] using w.step i j ne

variable [DecidableEq X] {c : X → X → Bool} {a b : ℕ}

def offset (c : X → X → Bool) (k : ℤ) (i j : X) : ℤ :=
  if i=j then (∑ y, if i=y then (0 : ℤ) else val (c i y))-k else val (c i j)

theorem tint (c : X → X → Bool) (k : ℤ) (i j : X) (ne : i ≠ j) :
    offset c k i j = val (c i j) := ite_eq_right ne

theorem totals (c : X → X → Bool) (k : ℤ) (i : X) :
    row (offset c k) i = 2*offset c k i i + k := by
  have split (j : X) : offset c k i j = (if i=j then offset c k i i else 0) +
      (if i=j then 0 else val (c i j)) := by
    by_cases e : i=j
    · simp [e]
    simp [tint _ _ _ _ e,e]
  have eq : row (offset c k) i =
      offset c k i i + ∑ y, if i=y then (0 : ℤ) else val (c i y) := by
    unfold row
    rw [sum_congr rfl (fun j _ => split j)]
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [eq,show offset c k i i = _ from ite_eq_left rfl]
  ring

theorem of_avoid (hs : ∀ i j, c i j=c j i)
    (sz : Fintype.card X=2*(a+b)) (r : ¬ Contains c false a) (u : ¬ Contains c true b) :
    Window (offset c (b-a:ℤ)) (b-a:ℤ) := by
  let B := offset c (b-a:ℤ)
  have v : Valid B := by
    constructor
    · intro i j
      by_cases e : i=j
      · rw [e]
      simp [B,e,Ne.symm e,offset,hs i j]
    · intro i j e
      rw [show B i j=val (c i j) from tint _ _ _ _ e]
      cases c i j <;> simp [val,Sign]
  refine ⟨v,totals _ _,?_⟩
  intro i j ne
  have rowB (i : X) : row B i = 2*B i i+(b-a:ℤ) := totals _ _ _
  have off (x y : X) (h : x ≠ y) : B x y = val (c x y) := tint _ _ _ _ h
  change dot B i j = 0 ∨ dot B i j ≤ -4
  rcases v.2 i j ne with e|e
  · have lt : (pages B (-1) i j).card < a := by
      by_contra! h
      exact r ((contains_iff off _ _).mpr ⟨i,j,ne,e,h⟩)
    have p := four_pages v ne e
    rw [rowB,rowB] at p
    omega
  · have lt : (pages B 1 i j).card < b := by
      by_contra! h
      exact u ((contains_iff off _ _).mpr ⟨i,j,ne,e,h⟩)
    have p := four_pages v ne e
    rw [rowB,rowB] at p
    omega

/-- K counts blue neighbours by reading each entry away from the diagonal. -/
def blue (c : X → X → Bool) (i : X) : ℕ :=
  (univ.filter fun j => i ≠ j ∧ c i j=true).card

theorem diagonal (c : X → X → Bool) (k : ℤ) (i : X) :
    offset c k i i = 2*(blue c i:ℤ)-(Fintype.card X:ℤ)+1-k := by
  have point (j : X) :
      (if i=j then (0:ℤ) else val (c i j)) =
        2*(if i ≠ j ∧ c i j=true then 1 else 0) - 1 + if i=j then 1 else 0 := by
    by_cases e : i=j
    · simp [e]
    cases c i j <;> simp [e,val]
  have s := sum_congr (s₁ := univ) rfl (fun j _ => point j)
  simp only [offset,ite_true,blue,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [s,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one,sum_ite_eq,mem_univ,ite_true]

end Book.Degree

/-! ## WeightLocal -/

/-!
# Upper bound for a weighted sum of rows

We give weight 2 to the positive neighbours of x and 0 to all
other vertices except x. The coefficient of x itself can be
chosen separately. We retain all cross terms incident to x.
-/
namespace Book.Degree
open Finset
variable {X : Type} [Fintype X] {A : X → X → ℤ} {k : ℤ}
variable (w : Window A k)
include w

theorem norm_diag (x : X) : dot A x x = (Fintype.card X:ℤ)-1+(A x x)^2 := by
  classical
  have claim (i : X) :
      A x i * A x i = 1 + if i=x then (A x x)^2-1 else 0 := by
    by_cases e : i=x
    · subst i
      rw [ite_eq_left rfl]
      ring
    rw [ite_eq_right e]
    rcases w.valid.2 x i (Ne.symm e) with a|a <;> rw [a] <;> decide
  unfold dot
  simp only [claim,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,
    sum_ite_eq',mem_univ,ite_true]
  ring

def mv (A : X → X → ℤ) (f : X → ℤ) (i : X) := ∑ j, A i j*f j

theorem upper (f : X → ℤ) (pos : ∀ i, 0 ≤ f i) :
    (∑ i, (mv A f i)^2) ≤ ∑ j, (f j)^2 * ((Fintype.card X:ℤ)-1+(A j j)^2) := by
  classical
  have eq : (∑ i, (mv A f i)^2) = ∑ j, ∑ l, f j*f l * dot A j l := by
    simp only [mv,dot,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro i _
    rw [w.valid.1 i j,w.valid.1 i l]
    ring
  rw [eq]
  apply sum_le_sum
  intro j _
  have b (l : X) (_ : l ∈ univ) :
      f j*f l * dot A j l ≤ if j=l then (f j)^2 * ((Fintype.card X:ℤ)-1+(A j j)^2) else 0 := by
    by_cases e : j=l
    · subst l
      rw [ite_eq_left rfl,norm_diag w,pow_two (f j)]
    rw [ite_eq_right e]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pos j) (pos l)) (by
      have a := w.step j l e;omega)
  simpa only [sum_ite_eq,mem_univ,ite_true] using sum_le_sum b

theorem upper_shift (f : X → ℤ) (pos : ∀ i, 0 ≤ f i) (x : X) (m : ℤ) :
    (∑ i, (mv A f i + m*A i x)^2) ≤
      (Fintype.card X-1:ℤ)*(∑ i, (f i)^2) +
      m^2*((Fintype.card X:ℤ)-1+(A x x)^2) +
      ∑ i, ((f i)^2 * (A i i)^2+2*m*f i*dot A i x) := by
  have expand (i : X) : (mv A f i + m*A i x)^2 =
      (mv A f i)^2 + 2*m * (mv A f i * A i x) + m^2 * (A x i*A x i) := by
    rw [w.valid.1 i x]; ring
  have cross : (∑ i, mv A f i * A i x) = ∑ i, f i * dot A i x := by
    simp only [mv,dot,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [w.valid.1 i j,w.valid.1 i x]; ring
  have u := upper w f pos
  simp only [mul_add,sum_add_distrib,← sum_mul] at u
  have d : ∑ i, A x i*A x i = (Fintype.card X:ℤ)-1+(A x x)^2 := norm_diag w x
  rw [sum_congr rfl (fun i _ => expand i),sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,cross,d,sum_add_distrib]
  simp only [mul_assoc (2*m),← mul_sum]
  linarith only [u]

variable [DecidableEq X]
def mask (A : X → X → ℤ) (x i : X) := if i=x then 0 else 1 + A x i

theorem nonnegative (x i : X) : 0 ≤ mask A x i := by
  by_cases e : i=x
  · simp [mask,e]
  rw [mask,ite_eq_right e]
  have a := w.valid.2 x i (Ne.symm e)
  unfold Sign at a
  omega

theorem mass (x : X) :
    (∑ i, (mask A x i)^2) = 2*((Fintype.card X:ℤ)-1+A x x+k) := by
  have term (i : X) : (mask A x i)^2 = 2*(1+A x i) - if i=x then 2*(1+A x x) else 0 := by
    by_cases e : i=x
    · simp [mask,e]
    simp only [mask,ite_eq_right e]
    rcases w.valid.2 x i (Ne.symm e) with r|r <;> rw [r] <;> decide
  have rowx : ∑ i, A x i=2*A x x+k := w.total x
  simp only [term,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,mul_one,rowx,sum_ite_eq',mem_univ,ite_true]
  ring

theorem at_point (x i : X) :
    mv A (mask A x) i + (A x x + 1-k)*A i x =
      2*A i i+k+dot A i x-k*A i x := by
  have e (j : X) :
      A i j * mask A x j = A i j + A i j*A x j - if j=x then A i x*(1+A x x) else 0 := by
    by_cases u : j=x
    · subst j
      simp only [mask,ite_true];ring
    rw [mask,ite_eq_right u,ite_eq_right u];ring
  have r : ∑ j, A i j = 2*A i i+k := w.total i
  simp only [mv,e,sum_sub_distrib,sum_add_distrib,r,sum_ite_eq',mem_univ,ite_true,dot]
  ring

end Book.Degree

/-! ## WeightDegree -/

/-!
# A cubic inequality for the largest diagonal entry

For each positive neighbour i of a maximum x we retain the square of
2Aii + dot A i x. The step of four in the dot products ensures that
the cost charged to the edge ix is never greater than the cross term
reserved on the other side. All diagonal squares away from x cancel.
-/
namespace Book.Degree
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {A : X → X → ℤ} {k : ℤ}

private theorem square_ineq {u m g : ℤ} (lim : u ≤ m+1) (gap : g=0 ∨ g ≤ -4) :
    2^2*u^2+2*m*2*g ≤ (2*u+g)^2 := by
  rcases gap with h|h
  · rw [h]
    exact le_of_eq (by ring)
  have z := mul_nonneg (show 0 ≤ -g by omega) (show 0 ≤ 4*m-4*u-g by omega)
  linarith only [z]

variable (w : Window A k)
include w

theorem lower (x : X) (top : ∀ i, A i i ≤ A x x) (small : k ≤ 2) :
    let m := A x x+1-k
    ((Fintype.card X:ℤ)-1+A x x+k+m*A x x)^2 +
      (∑ i, ((mask A x i)^2 * (A i i)^2+2*m*mask A x i*dot A i x)) ≤
        ∑ i, (mv A (mask A x) i + m*A i x)^2 := by
  intro m
  let E := ((Fintype.card X:ℤ)-1+A x x+k+m*A x x)^2
  have b (i : X) (_ : i ∈ univ) :
      (if i=x then E else 0) + ((mask A x i)^2*(A i i)^2+2*m*mask A x i*dot A i x) ≤
        (mv A (mask A x) i + m*A i x)^2 := by
    change _ ≤ (mv A (mask A x) i + (A x x+1-k)*A i x)^2
    rw [at_point w]
    by_cases e : i=x
    · subst i
      simp only [E,m,mask,ite_true,norm_diag w]
      exact le_of_eq (by ring)
    rw [mask,ite_eq_right e,ite_eq_right e,zero_add]
    rcases w.valid.2 x i (Ne.symm e) with h|h
    · have q := sq_nonneg (2*A i i+k+dot A i x-k*A i x)
      rw [h,add_neg_cancel,show (0:ℤ)^2=0 by decide,zero_mul,mul_zero,zero_mul,zero_add]
      exact q
    · rw [h,w.valid.1 i x,h,show (1:ℤ)+1=2 from rfl,
        show 2*A i i+k+dot A i x-k*1=2*A i i+dot A i x by ring]
      exact square_ineq (by unfold m; have := top i; omega) (w.step i x e)
  have c := sum_le_sum b
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at c
  exact c

def cubic (n k d : ℤ) : Prop :=
  2*d^3+(n+2)*d^2+2*k*(2-k)*d+k^2 ≤ (n-1)*(n-1+(k-1)^2)

theorem longest (x : X) (top : ∀ i, A i i ≤ A x x) (small : k ≤ 2) :
    cubic (Fintype.card X) k (A x x) := by
  have a := (lower w x top small).trans
    (upper_shift w (mask A x) (nonnegative w x) x (A x x+1-k))
  rw [mass w] at a
  unfold cubic
  linarith only [a]

theorem shortest (x : X) (bot : ∀ i, A x x ≤ A i i) (small : -2 ≤ k) :
    cubic (Fintype.card X) (-k) (-A x x) :=
  longest w.reverse x (fun i => neg_le_neg (bot i)) (by omega)

end Book.Degree

/-! ## WeightBound -/

/-!
# Uniform degree interval

For a vertex of blue degree bᵢ define dᵢ=2bᵢ-N+1-k, k=b-a.
If dᵢ is positive then (dᵢ+1)² ≤ N+(k−1)², up to the trivial
case dᵢ=1. The opposite inequality follows by exchanging colours.
-/
namespace Book.Degree
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {A : X → X → ℤ} {k : ℤ}

theorem cubic_bound {N k d : ℤ} (sz : 4 ≤ N) (kl : -2 ≤ k) (pos : 0 ≤ d)
    (h : cubic N k d) : (d+1)^2 ≤ N+(k-1)^2 := by
  by_cases u : d ≤ 1
  · nlinarith [sq_nonneg (k-1)]
  by_contra! bad
  have hi : 0 ≤ d^2+2*d-N-(k-1)^2 := by
    have e : N+(k-1)^2+1 ≤ (d+1)^2 := by omega
    linarith only [e]
  have low := mul_nonneg hi (show 0 ≤ N+2*d-2 by omega)
  unfold cubic at h
  linarith only [low,h,kl,u]

variable (w : Window A k)
include w

theorem above (sz : 4 ≤ Fintype.card X) (kl : -2 ≤ k) (ku : k ≤ 2)
    (i : X) (pos : 0 ≤ A i i) :
    (A i i+1)^2 ≤ (Fintype.card X:ℤ)+(k-1)^2 := by
  obtain ⟨x,_,h⟩ := univ.exists_max_image (fun j => A j j) ⟨i,mem_univ i⟩
  have top (j : X) : A j j ≤ A x x := h j (mem_univ j)
  have up := cubic_bound (by omega) kl (pos.trans (top i)) (longest w x top ku)
  have lo := top i
  nlinarith

theorem below (sz : 4 ≤ Fintype.card X) (kl : -2 ≤ k) (ku : k ≤ 2)
    (i : X) (neg : A i i ≤ 0) :
    (1-A i i)^2 ≤ (Fintype.card X:ℤ)+(k+1)^2 := by
  have h : (-A i i+1)^2 ≤ (Fintype.card X:ℤ)+(-k-1)^2 :=
    above w.reverse sz (by omega) (by omega) i (by simpa)
  linarith only [h]

theorem band (sz : 4 ≤ Fintype.card X) (kl : -2 ≤ k) (ku : k ≤ 2) {u v : ℤ}
    (lo : 0 ≤ u) (hi : 0 ≤ v)
    (redlim : (Fintype.card X:ℤ)+(k+1)^2 < (u+2)^2)
    (bluelim : (Fintype.card X:ℤ)+(k-1)^2 < (v+2)^2) (i : X) :
    -u ≤ A i i ∧ A i i ≤ v := by
  constructor
  · by_contra! b
    have h := below w sz kl ku i (by omega)
    have p : u+2 ≤ 1-A i i := by omega
    nlinarith
  · by_contra! b
    have h := above w sz kl ku i (by omega)
    have p : v+2 ≤ A i i+1 := by omega
    nlinarith

omit w in
theorem degrees {a b : ℕ} {c : X → X → Bool} (hs : ∀ i j, c i j=c j i)
    (sz : Fintype.card X=2*(a+b)) (r : ¬ Contains c false a) (z : ¬ Contains c true b)
    (big : 4 ≤ 2*(a+b)) (k1 : a ≤ b+2) (k2 : b ≤ a+2) (i : X) :
    let d := 2*(blue c i:ℤ)-2*((a:ℤ)+b)+1-((b:ℤ)-a)
    (0 ≤ d → (d+1)^2 ≤ 2*((a:ℤ)+b)+(b-a-1:ℤ)^2) ∧
    (d ≤ 0 → (1-d)^2 ≤ 2*((a:ℤ)+b)+(b-a+1:ℤ)^2) := by
  intro d
  have h := of_avoid hs sz r z
  have e : offset c (b-a:ℤ) i i=d := by rw [diagonal];unfold d;omega
  have v : (Fintype.card X:ℤ)=2*((a:ℤ)+b) := by omega
  constructor
  · intro p
    have t := above h (by omega) (by omega) (by omega) i (by omega)
    rw [e,v] at t
    linarith only [t]
  · intro p
    have t := below h (by omega) (by omega) (by omega) i (by omega)
    rwa [e,v] at t

end Book.Degree

/-! ## WeightCases -/

/-!
# Degree bounds without symmetry assumptions

Here the full graph has order 2(a+b). Bounds are given on the blue
degree at every individual vertex. The vertex colours on the diagonal
of the input are ignored.
-/
namespace Book.Degree
variable {X : Type} [Fintype X] [DecidableEq X] {c : X → X → Bool}

theorem bounds_254 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=254)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) (i : X) :
    120 ≤ blue c i ∧ blue c i ≤ 134 := by
  have w : Window (offset c 1) 1 := of_avoid (a := 63) (b := 64) sym (by omega) r b
  have t := band w (by omega) (by decide) (by decide) (u := 15) (v := 14)
    (by decide) (by decide) (by rw [sz];decide) (by rw [sz];decide) i
  rw [diagonal] at t
  omega

theorem abs_254 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=254)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) (i : X) :
    -14 ≤ offset c 1 i i ∧ offset c 1 i i ≤ 14 := by
  rw [diagonal]
  have h := bounds_254 sym sz r b i
  omega

theorem bounds_284 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=284)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) (i : X) :
    135 ≤ blue c i ∧ blue c i ≤ 150 := by
  have w : Window (offset c 2) 2 := of_avoid (a := 70) (b := 72) sym (by omega) r b
  have t := band w (by omega) (by decide) (by decide) (u := 16) (v := 15)
    (by decide) (by decide) (by rw [sz];decide) (by rw [sz];decide) i
  rw [diagonal] at t
  omega

theorem abs_284 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=284)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) (i : X) :
    -15 ≤ offset c 2 i i ∧ offset c 2 i i ≤ 15 := by
  rw [diagonal]
  have h := bounds_284 sym sz r b i
  omega

theorem bounds_308 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=308)
    (r : ¬ Contains c false 76) (b : ¬ Contains c true 78) (i : X) :
    147 ≤ blue c i ∧ blue c i ≤ 162 := by
  have w : Window (offset c 2) 2 := of_avoid (a := 76) (b := 78) sym (by omega) r b
  have t := band w (by omega) (by decide) (by decide) (u := 16) (v := 16)
    (by decide) (by decide) (by rw [sz];decide) (by rw [sz];decide) i
  rw [diagonal] at t
  omega

theorem abs_308 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=308)
    (r : ¬ Contains c false 76) (b : ¬ Contains c true 78) (i : X) :
    -15 ≤ offset c 2 i i ∧ offset c 2 i i ≤ 15 := by
  rw [diagonal]
  have h := bounds_308 sym sz r b i
  omega

end Book.Degree
