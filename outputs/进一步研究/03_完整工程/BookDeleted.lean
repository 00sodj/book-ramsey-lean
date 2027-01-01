import BookRamsey
import BookCorner

/-! ## CornerEnergy -/

/-!
# Gram matrix of deleted coordinates

Rows on the deleted coordinates form sign vectors. Extending a boundary
vector by zero and applying the conference matrix controls both the norm
of a Gram row and the distance between any two such rows.
-/

namespace Book.Corner
open Finset RowDefect
variable {T U : Type} [Fintype T] [Fintype U] {C : T ⊕ U → T ⊕ U → ℤ}

def gram (C : T ⊕ U → T ⊕ U → ℤ) (i j : T) := ∑ a, edge C i a * edge C j a

def radius (T U : Type) [Fintype T] [Fintype U] : ℤ :=
  Fintype.card T + Fintype.card U - 2

omit [Fintype T] in
theorem gram_symm (C : T ⊕ U → T ⊕ U → ℤ) (i j : T) :
    gram C i j = gram C j i := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_diag (h : SymmetricConference C) (i : T) :
    gram C i i = Fintype.card U := by
  have w (a : U) : edge C i a * edge C i a = 1 := by
    rcases edge_sign h i a with x|x <;> rw [x] <;> decide
  simp [gram,w]

theorem gram_dist (h : SymmetricConference C) (i j : T) :
    ∑ a, |edge C i a - edge C j a| = (Fintype.card U:ℤ) - gram C i j := by
  have w (a : U) : |edge C i a - edge C j a| = 1 - edge C i a * edge C j a := by
    rcases edge_sign h i a with x|x <;> rcases edge_sign h j a with y|y <;>
      rw [x,y] <;> norm_num
  simp [w,sum_sub_distrib,gram]

theorem gram_lt (h : SymmetricConference C) {i j : T} (ne : edge C j ≠ edge C i) :
    gram C i j < Fintype.card U := by
  obtain ⟨a,d⟩ : ∃ a, edge C j a ≠ edge C i a := by
    by_contra! b
    exact ne (funext b)
  have z := (abs_pos.mpr (sub_ne_zero.mpr d.symm)).trans_le
    (single_le_sum (s := univ) (f := fun b => |edge C i b - edge C j b|)
      (fun b _ => abs_nonneg _) (mem_univ a))
  rw [gram_dist h] at z
  omega

theorem gram_le (h : SymmetricConference C) (i j : T) :
    gram C i j ≤ Fintype.card U := by
  rw [← sub_nonneg,← gram_dist h]
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem gram_spread (h : SymmetricConference C) (i j l : T) :
    |gram C i l - gram C j l| ≤ (Fintype.card U:ℤ) - gram C i j := by
  rw [← gram_dist h]
  unfold gram
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun a _ => by
    rw [← sub_mul,abs_mul]
    rcases edge_sign h l a with x|x <;> simp [x]

private theorem extend_energy (h : SymmetricConference C) (f : U → ℤ) {r : ℤ}
    (up : ∀ a : U, |∑ b, C (.inr a) (.inr b) * f b| ≤ r) :
    (radius T U + 1) * (∑ b, f b ^ 2) ≤
      (∑ l, (∑ b, edge C l b * f b)^2) + (Fintype.card U:ℤ)*r^2 := by
  let g : T ⊕ U → ℤ := Sum.elim (fun _ => 0) f
  have norm := h.norm g
  have q : radius T U + 1 = (Fintype.card (T ⊕ U):ℤ)-1 := by
    rw [Fintype.card_sum,Nat.cast_add,radius]
    ring
  have z : ∑ b, g b ^ 2 = ∑ b, f b ^ 2 := by simp [g,Fintype.sum_sum_type]
  rw [q,← z,← norm,Fintype.sum_sum_type]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun l _ => by simp [act,Fintype.sum_sum_type,g,edge])
  calc
    _ ≤ ∑ _ : U, r^2 := by
      refine sum_le_sum fun a _ => ?_
      have b : |act C g (.inr a)| ≤ r := by
        simpa [act,g,Fintype.sum_sum_type] using up a
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) b _
    _ = _ := by simp

theorem norm_floor (h : SymmetricConference C) (i : T) :
    (Fintype.card U:ℤ) * radius T U - (Fintype.card U:ℤ)^2 * ((Fintype.card U:ℤ)-2) ≤
      ∑ l, gram C i l ^ 2 := by
  classical
  have up (a : U) :
      |∑ b, C (.inr a) (.inr b) * edge C i b| ≤ (Fintype.card U:ℤ)-1 := by
    have v (b : U) : |C (.inr a) (.inr b) * edge C i b| =
        1 - (if a=b then 1 else 0) := by
      by_cases ne : a = b
      · subst b
        simp [h.diag]
      rcases h.valid.2 (.inr a) (.inr b) (by simp [ne]) with x|x <;>
        rcases edge_sign h i b with y|y <;> norm_num [ne,x,y]
    exact (abs_sum_le_sum_abs _ _).trans (by simp [v,sum_sub_distrib])
  have z := extend_energy h (edge C i) up
  have sq (b : U) : edge C i b ^ 2 = 1 := by
    rcases edge_sign h i b with x|x <;> rw [x] <;> decide
  have e (l : T) : ∑ b, edge C l b * edge C i b = gram C i l := gram_symm C l i
  simp only [sq,e,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
  linarith only [z]

theorem distance_floor (h : SymmetricConference C) (i j : T) :
    let s := (Fintype.card U:ℤ) - gram C i j
    2*s*(radius T U+1) - (Fintype.card U:ℤ)*s^2 ≤
      ∑ l, (gram C i l - gram C j l)^2 := by
  let f (a : U) := edge C i a - edge C j a
  have up (a : U) :
      |∑ b, C (.inr a) (.inr b)*f b| ≤ (Fintype.card U:ℤ)-gram C i j := by
    rw [← gram_dist h]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b _
    by_cases ne : a=b
    · subst b
      simp [h.diag]
    rcases h.valid.2 (.inr a) (.inr b) (by simp [ne]) with x|x <;> rw [abs_mul,x] <;> simp [f]
  have sq (b : U) : f b ^ 2 = 2*(1-edge C i b * edge C j b) := by
    unfold f
    rcases edge_sign h i b with x|x <;> rcases edge_sign h j b with y|y <;>
      rw [x,y] <;> decide
  have e (l : T) : (∑ b, edge C l b*f b) = gram C i l - gram C j l := by
    rw [gram_symm C i,gram_symm C j]
    simp [gram,f,mul_sub,sum_sub_distrib]
  have z := extend_energy h f up
  simp only [sq,e,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
  change (radius T U+1)*(2*((Fintype.card U:ℤ)-gram C i j)) ≤ _ at z
  dsimp only
  linarith only [z]

end Book.Corner

/-! ## CornerOverlap -/

/-!
# An upper bound on the size of a regular deletion

Two distinct boundary rows of largest positive inner product a must
satisfy two different energy estimates. They are useful in different
ranges of a. No enumeration of rows or subsets is involved.
-/

namespace Book.Corner
open Finset RowDefect

private def loss (s x y : ℤ) := s*(x+y) - (x-y)^2

private theorem first_half {k a x y : ℤ} (ak : a ≤ k)
    (lo : 0 ≤ y) (hi : x ≤ k) (xy : y ≤ x) (dx : x-y ≤ k-a) :
    (k-a)*(x^2+y^2) ≤ (k-a)^2*(x+y)+a*loss (k-a) x y := by
  have p := mul_nonneg (mul_nonneg (show 0 ≤ k by omega) (sub_nonneg.mpr xy))
    (sub_nonneg.mpr dx)
  have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr ak) lo) (sub_nonneg.mpr hi)
  unfold loss
  linarith only [p,q]

private theorem first {k a x y : ℤ} (ak : a ≤ k)
    (lx : 0 ≤ x) (ly : 0 ≤ y) (hx : x ≤ k) (hy : y ≤ k)
    (dx : |x-y| ≤ k-a) :
    (k-a)*(x^2+y^2) ≤ (k-a)^2*(x+y)+a*loss (k-a) x y := by
  rcases le_total y x with u|u
  · exact first_half ak ly hx u ((le_abs_self _).trans dx)
  have d := first_half ak lx hy u (le_trans (le_abs_self _) (by rwa [abs_sub_comm]))
  unfold loss at d ⊢
  linarith only [d]

private theorem second {k a x y : ℤ} (ak : a ≤ k) (pa : 0 ≤ a)
    (lx : 0 ≤ x) (ly : 0 ≤ y) (dx : |x-y| ≤ k-a)
    (cases : (x ≤ a ∧ y ≤ a) ∨ (x = k ∧ y = a) ∨ (x = a ∧ y = k)) :
    2*a*(x^2+y^2) ≤ 2*a^2*(x+y)+k*loss (k-a) x y := by
  unfold loss
  rcases cases with ⟨u,v⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have m : |x-y| ≤ x+y := abs_le.mpr (by constructor <;> omega)
    have w := mul_le_mul m dx (abs_nonneg _) (by omega)
    rw [← sq,sq_abs] at w
    have e := mul_le_mul_of_nonneg_left w (show 0 ≤ k by omega)
    have b := mul_nonneg (mul_nonneg pa lx) (sub_nonneg.mpr u)
    have c := mul_nonneg (mul_nonneg pa ly) (sub_nonneg.mpr v)
    linarith only [b,c,e]
  · exact le_of_eq (by ring)
  exact le_of_eq (by ring)

variable {T U : Type} [Fintype T] [Fintype U] {C : T ⊕ U → T ⊕ U → ℤ}

theorem gram_row (h : SymmetricConference C) (rows : ∀ i, row (core C) i = 1) (i : T) :
    ∑ j, gram C i j = radius T U := by
  classical
  have p (j : T) : gram C i j = (if i=j then radius T U + 1 else 0) -
      dot (core C) i j := by
    by_cases e : i=j
    · subst j
      rw [gram_diag h,ite_eq_left rfl,square_diag (valid h) (fun _ => h.diag _)]
      unfold radius
      ring
    have z := products h e
    rw [ite_eq_right e]
    unfold gram
    omega
  simp_rw [p]
  have a : act (core C) (dev (core C)) i = 0 := by simp [act,dev,rows]
  rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _),gram_sum (valid h),rows,a]
  ring

theorem gram_grid (h : SymmetricConference C) {n : ℕ}
    (sz : Fintype.card T + 2 = 4*n) (tight : Tight (core C))
    (rows : ∀ i, row (core C) i = 1) {i j : T} (ne : edge C j ≠ edge C i) :
    0 ≤ gram C i j ∧ gram C i j % 4 = 0 := by
  classical
  have neq : i ≠ j := fun u => ne (congrArg (edge C) u.symm)
  have b := tight i j neq
  simp only [dev,rows,sub_self,add_zero,mul_zero] at b
  have p : dot (core C) i j + gram C i j = 0 := products h neq
  have k := four_pages (valid h) neq (rfl : core C i j = core C i j)
  rw [rows,rows,show core C i i = 0 from h.diag _,show core C j j = 0 from h.diag _] at k
  rcases (valid h).2 i j neq with s|s <;> rw [s] at k <;> omega

private theorem split_type (h : SymmetricConference C) {i j : T}
    (mx : ∀ x y, edge C y ≠ edge C x → gram C x y ≤ gram C i j) (l : T) :
    (gram C i l ≤ gram C i j ∧ gram C j l ≤ gram C i j) ∨
    (gram C i l = Fintype.card U ∧ gram C j l = gram C i j) ∨
    (gram C i l = gram C i j ∧ gram C j l = Fintype.card U) := by
  by_cases a : edge C l = edge C i
  · right; left
    rw [show gram C i l = gram C i i by simp only [gram,a],gram_diag h,
      show gram C j l = gram C j i by simp only [gram,a],gram_symm C j i]
    exact ⟨rfl,rfl⟩
  by_cases b : edge C l = edge C j
  · right; right
    rw [show gram C j l = gram C j j by simp only [gram,b],gram_diag h,
      show gram C i l = gram C i j by simp only [gram,b]]
    exact ⟨rfl,rfl⟩
  exact Or.inl ⟨mx i l a,mx j l b⟩

private theorem combine {S R k a Z : ℤ} (pa : 0 < a) (ak : a < k)
    (lb : 2*(k*R - k^2*(k-2)) ≤ S) (ub : Z ≤ k*(k-a)^2 - 2*(k-a))
    (one : (k-a)*S ≤ (k-a)^2*(R+R)+a*Z)
    (two : 2*a*S ≤ 2*a^2*(R+R)+k*Z) :
    2*a*R ≤ 2*k^2*(k-2)+a*(k*(k-a)-2) ∧
    4*a*(k-a)*R ≤ 4*a*k^2*(k-2)+k*(k-a)*(k*(k-a)-2) := by
  have p := mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr ak.le)
  have q := mul_le_mul_of_nonneg_left ub pa.le
  have v := mul_le_mul_of_nonneg_left lb pa.le
  have w := mul_le_mul_of_nonneg_left ub (show 0 ≤ k by omega)
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr ak)
    linarith only [p,q,one]
  linarith only [v,w,two]

theorem constraints (h : SymmetricConference C) (rows : ∀ i, row (core C) i = 1)
    (pos : ∀ i j, 0 ≤ gram C i j) {i j : T} (pd : 0 < gram C i j)
    (ne : edge C j ≠ edge C i)
    (mx : ∀ x y, edge C y ≠ edge C x → gram C x y ≤ gram C i j) :
    let a := gram C i j
    let k : ℤ := Fintype.card U
    let R := radius T U
    2*a*R ≤ 2*k^2*(k-2)+a*(k*(k-a)-2) ∧
    4*a*(k-a)*R ≤ 4*a*k^2*(k-2)+k*(k-a)*(k*(k-a)-2) := by
  let a := gram C i j
  let k : ℤ := Fintype.card U
  let s := k-a
  let F (l : T) := gram C i l ^ 2 + gram C j l ^ 2
  let Z (l : T) := loss s (gram C i l) (gram C j l)
  have ak : a < k := gram_lt h ne
  have x (l : T) : s*F l ≤ s^2*(gram C i l+gram C j l)+a*Z l :=
    first ak.le (pos _ _) (pos _ _) (gram_le h _ _) (gram_le h _ _) (gram_spread h i j l)
  have y (l : T) : 2*a*F l ≤ 2*a^2*(gram C i l+gram C j l)+k*Z l :=
    second ak.le pd.le (pos _ _) (pos _ _) (gram_spread h i j l) (split_type h mx l)
  have p := sum_le_sum (s := univ) fun l _ => x l
  have q := sum_le_sum (s := univ) fun l _ => y l
  simp only [sum_add_distrib,← mul_sum,gram_row h rows] at p q
  refine combine (S := ∑ l, F l) (Z := ∑ l, Z l) pd ak ?_ ?_ p q
  · simp only [F,sum_add_distrib]
    rw [two_mul]
    exact add_le_add (norm_floor h i) (norm_floor h j)
  simp only [Z,loss,sum_sub_distrib,← mul_sum,sum_add_distrib,gram_row h rows]
  have z := distance_floor h i j
  dsimp only [s,a,k] at *
  linarith only [z]

end Book.Corner

/-! ## CornerThreshold -/

/-!
# A criterion for arbitrary deletion size

When a positive overlap cannot satisfy the two necessary inequalities,
all nonidentical boundary rows must be orthogonal. Counting fibres then
forces the row sum of the boundary Gram matrix to divide k(k−2).
-/

namespace Book.Corner
open Finset RowDefect

def Excluded (k R : ℤ) : Prop :=
  ∀ a : ℤ, 0 < a → a < k → a%4 = 0 →
    2*a*R ≤ 2*k^2*(k-2)+a*(k*(k-a)-2) →
    4*a*(k-a)*R ≤ 4*a*k^2*(k-2)+k*(k-a)*(k*(k-a)-2) → False

structure Threshold (k R : ℤ) : Prop where
  four : 4 ≤ k
  large : k*(k-2) < R
  rows : ∃ t : ℤ, 0 ≤ t ∧ 2*(t^2+R+1) < t*(R-k^2)
  excluded : Excluded k R

variable {T U : Type} [Fintype T] [Fintype U] {C : T ⊕ U → T ⊕ U → ℤ} {n : ℕ}

theorem separated (h : SymmetricConference C) (sz : Fintype.card T + 2 = 4*n)
    (tight : Tight (core C)) (rows : ∀ i, row (core C) i = 1)
    (cut : Excluded (Fintype.card U) (radius T U)) :
    ∀ i j, edge C j ≠ edge C i → gram C i j = 0 := by
  classical
  have pos (i j : T) : 0 ≤ gram C i j := by
    by_cases e : edge C j = edge C i
    · rw [show gram C i j = gram C i i by simp only [gram,e],gram_diag h]
      omega
    exact (gram_grid h sz tight rows e).1
  let S := univ.filter (fun xy : T × T => edge C xy.2 ≠ edge C xy.1)
  let val (xy : T × T) := gram C xy.1 xy.2
  intro i j ne
  by_contra d
  have w : (i,j) ∈ S := mem_filter.mpr ⟨mem_univ _,ne⟩
  obtain ⟨⟨x,y⟩,m,q⟩ := exists_max_image S val ⟨(i,j),w⟩
  have mx (l r : T) (g : edge C r ≠ edge C l) : gram C l r ≤ gram C x y :=
    q (l,r) (mem_filter.mpr ⟨mem_univ _,g⟩)
  have diff : edge C y ≠ edge C x := (mem_filter.mp m).2
  have p : 0 < gram C x y := lt_of_lt_of_le (lt_of_le_of_ne (pos i j) (Ne.symm d)) (mx _ _ ne)
  have c := constraints h rows pos p diff mx
  exact cut _ p (gram_lt h diff) (gram_grid h sz tight rows diff).2 c.1 c.2

theorem size_divides (h : SymmetricConference C) (rows : ∀ i, row (core C) i = 1)
    (sep : ∀ i j, edge C j ≠ edge C i → gram C i j = 0) :
    radius T U ∣ (Fintype.card U:ℤ) * ((Fintype.card U:ℤ) - 2) := by
  classical
  have cnt (i : T) :
      (Fintype.card U:ℤ) * (univ.filter (fun j => edge C j = edge C i)).card =
        radius T U := by
    have e (j : T) : gram C i j =
        if edge C j = edge C i then (Fintype.card U:ℤ) else 0 := by
      by_cases g : edge C j = edge C i
      · rw [ite_eq_left g,show gram C i j = gram C i i by simp only [gram,g],gram_diag h]
      rw [ite_eq_right g,sep _ _ g]
    have a := gram_row h rows i
    simp_rw [e] at a
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at a
    exact a
  have total : radius T U ∣ (Fintype.card U:ℤ) * (Fintype.card T:ℤ) := by
    rw [← card_univ (α := T),card_eq_sum_card_image (edge C),Nat.cast_sum,mul_sum]
    apply dvd_sum
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [cnt]
  have id : (Fintype.card U:ℤ) * ((Fintype.card U:ℤ)-2) =
      (Fintype.card U:ℤ)*radius T U - (Fintype.card U:ℤ)*(Fintype.card T:ℤ) := by
    unfold radius
    ring
  rw [id]
  exact dvd_sub (dvd_mul_left _ _) total

theorem impossible (h : SymmetricConference C) (sz : Fintype.card T + 2 = 4*n)
    (cut : Threshold (Fintype.card U) (radius T U)) : ¬Tight (core C) := by
  intro tight
  obtain ⟨hk,big,⟨t,ht,hs⟩,ex⟩ := cut
  have lo : 2 ≤ Fintype.card T := by
    unfold radius at big
    have e : (Fintype.card U:ℤ)*2 ≤ (Fintype.card U:ℤ)*((Fintype.card U:ℤ)-2) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have rows := regular (valid h) (fun _ => h.diag _) sz lo tight (triangle h)
    (energy h (dev (core C))) ht (by unfold radius at hs; linarith only [hs])
  have d := size_divides h rows (separated h sz tight rows ex)
  have b := Int.le_of_dvd (mul_pos (show (0:ℤ) < Fintype.card U by omega)
    (show 0 < (Fintype.card U:ℤ) - 2 by omega)) d
  exact big.not_ge b

end Book.Corner

/-! ## CornerSizes -/

/-!
# Uniform and small-parameter bounds for deleting positions

Here R = 4n + k - 4, where k is the number deleted from the
conference matrix. The bounds are sufficient, and need not be sharp.
-/

namespace Book.Corner
variable {k R : ℤ}

theorem Threshold.cubic (hk : 8 ≤ k) (hr : k^3 ≤ 4*R) : Threshold k R := by
  have a : 8*k^2 ≤ k^3 := by
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg k)]
  have p : 8*k ≤ k^2 := by
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega)]
  have d : k^2 ≥ 0 := sq_nonneg _
  refine ⟨by omega,by linarith only [hk,hr,a,d],⟨k+2,by omega,?_⟩,?_⟩
  · have v := mul_le_mul_of_nonneg_right hk (show 0 ≤ R by omega)
    linarith only [v,hk,p,a,hr]
  intro b hb lt four bad _
  have b4 : 4 ≤ b := by omega
  have u := mul_le_mul_of_nonneg_left hr hb.le
  have v := mul_nonneg (sub_nonneg.mpr b4) (show 0 ≤ k^3-2*k^2 by omega)
  have w := mul_nonneg (show 0 ≤ k by omega) (sq_nonneg b)
  linarith only [u,v,w,bad,hb]

theorem Threshold.k4 (hr : 43 ≤ R) : Threshold 4 R := by
  refine ⟨by decide,by linarith,⟨7,by decide,by linarith⟩,?_⟩
  intro a pa lt four x y
  omega

theorem Threshold.k8 (hr : 112 ≤ R) : Threshold 8 R := by
  refine ⟨by decide,by linarith,⟨10,by decide,by linarith⟩,?_⟩
  intro a pa lt four x y
  have u : a = 4 := by omega
  subst a
  linarith

theorem Threshold.k12 (hr : 251 ≤ R) : Threshold 12 R := by
  refine ⟨by decide,by linarith,⟨16,by decide,by linarith⟩,?_⟩
  intro a pa lt four x y
  have u : a = 4 ∨ a = 8 := by omega
  rcases u with rfl|rfl <;> linarith

theorem Threshold.k16 (hr : 512 ≤ R) : Threshold 16 R := by
  refine ⟨by decide,by linarith,⟨22,by decide,by linarith⟩,?_⟩
  intro a pa lt four x y
  have u : a = 4 ∨ a = 8 ∨ a = 12 := by omega
  rcases u with rfl|rfl|rfl <;> linarith

theorem Threshold.k20 (hr : 848 ≤ R) : Threshold 20 R := by
  refine ⟨by decide,by linarith,⟨29,by decide,by linarith⟩,?_⟩
  intro a pa lt four x y
  have u : a = 4 ∨ a = 8 ∨ a = 12 ∨ a = 16 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> linarith

theorem Threshold.k24 (hr : 1351 ≤ R) : Threshold 24 R := by
  refine ⟨by decide,by linarith,⟨37,by decide,by linarith⟩,?_⟩
  intro a pa lt four x y
  have u : a = 4 ∨ a = 8 ∨ a = 12 ∨ a = 16 ∨ a = 20 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl <;> linarith

end Book.Corner

/-! ## CornerDeletion -/

/-!
# Arbitrary deletions followed by switching

If the matrix has k more indices than a prospective witness, then
k³ ≤ 4(4n+k-4) suffices for k ≥ 8. Additional explicit bounds handle
shorter ranges. A conference graph on the same vertex set minus one
point gives the same obstruction by bordering.
-/

namespace Book.Corner
open RowDefect
variable {T X : Type} [Fintype T] [Fintype X] {n k : ℕ}
    {A : X → X → ℤ}

def Range (k n : ℕ) : Prop :=
  (8 ≤ k ∧ k^3 ≤ 4*(4*n+k-4)) ∨ (k=4 ∧ 11 ≤ n) ∨ (k=8 ∧ 27 ≤ n) ∨
  (k=12 ∧ 61 ≤ n) ∨ (k=16 ∧ 125 ≤ n) ∨ (k=20 ∧ 208 ≤ n) ∨ (k=24 ∧ 333 ≤ n)

theorem Range.threshold {N : ℕ} (size : N+2 = 4*n) (h : Range k n) :
    Threshold k ((N:ℤ) + k - 2) := by
  rcases h with ⟨lo,d⟩|⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩
  · apply Threshold.cubic (by omega)
    have z : (k:ℤ)^3 = ((k^3:ℕ):ℤ) := by norm_cast
    omega
  · apply Threshold.k4
    omega
  · apply Threshold.k8
    omega
  · apply Threshold.k12
    omega
  · apply Threshold.k16
    omega
  · apply Threshold.k20
    omega
  apply Threshold.k24
  omega

theorem delete_matrix (h : SymmetricConference A) (f : T ↪ X)
    (size : Fintype.card X = Fintype.card T + k) (kept : Fintype.card T+2 = 4*n)
    (rangeOK : Range k n) {d : T → ℤ} (sd : ∀ i, Sign (d i)) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n := by
  classical
  let p (x : X) := x ∈ Set.range f
  let V := {x // ¬p x}
  let e : T ⊕ V ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl V)).trans (Equiv.sumCompl p)
  have count : Fintype.card V = k := by
    have a := Fintype.card_congr e
    rw [Fintype.card_sum] at a
    omega
  let s : T ⊕ V → ℤ := Sum.elim d (fun _ => 1)
  have sg : ∀ i, Sign (s i) := by
    rintro (i|a)
    · exact sd i
    exact Or.inr rfl
  have z := h.transport_sign e sg
  by_contra! bad
  apply impossible z kept
  · rw [radius,count]
    exact Range.threshold kept rangeOK
  exact of_avoid (valid z) (fun i => z.diag _) kept col bad.1 bad.2

theorem delete_graph (h : Conference A) (f : T ↪ X)
    (size : Fintype.card X + 1 = Fintype.card T + k) (kept : Fintype.card T+2 = 4*n)
    (rangeOK : Range k n) {d : T → ℤ} (sd : ∀ i, Sign (d i)) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n :=
  delete_matrix (bordered h) (f.trans ⟨some,fun _ _ a => Option.some.inj a⟩)
    (by rw [Fintype.card_option]; exact size) kept rangeOK sd col

theorem cubic_graph (h : Conference A) (f : T ↪ X)
    (size : Fintype.card X + 1 = Fintype.card T + k) (kept : Fintype.card T+2 = 4*n)
    (lo : 8 ≤ k) (bound : k^3 ≤ 4*(4*n+k-4))
    {d : T → ℤ} (sd : ∀ i, Sign (d i)) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n :=
  delete_graph h f size kept (Or.inl ⟨lo,bound⟩) sd col

private theorem known64 {v : ℕ} (sz : v=258 ∨ v=262 ∨ v=266) :
    ∃ k, v = Fintype.card (Fin 254) + k ∧ Range k 64 := by
  rcases sz with rfl|rfl|rfl
  · exact ⟨4,by rw [Fintype.card_fin],Or.inr (Or.inl ⟨rfl,by decide⟩)⟩
  · exact ⟨8,by rw [Fintype.card_fin],Or.inr (Or.inr (Or.inl ⟨rfl,by decide⟩))⟩
  exact ⟨12,by rw [Fintype.card_fin],Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by decide⟩)))⟩

theorem matrices_64 (h : SymmetricConference A) (f : Fin 254 ↪ X)
    (sz : Fintype.card X = 258 ∨ Fintype.card X = 262 ∨ Fintype.card X = 266)
    {d : Fin 254 → ℤ} (sd : ∀ i, Sign (d i)) {c : Fin 254 → Fin 254 → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false 63 ∨ Contains c true 64 := by
  obtain ⟨k,e,u⟩ := known64 sz
  exact delete_matrix h f e (by rw [Fintype.card_fin]) u sd col

theorem graphs_64 (h : Conference A) (f : Fin 254 ↪ X)
    (sz : Fintype.card X = 257 ∨ Fintype.card X = 261 ∨ Fintype.card X = 265)
    {d : Fin 254 → ℤ} (sd : ∀ i, Sign (d i)) {c : Fin 254 → Fin 254 → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false 63 ∨ Contains c true 64 := by
  obtain ⟨k,e,u⟩ := known64 (v := Fintype.card X + 1) (by omega)
  exact delete_graph h f e (by rw [Fintype.card_fin]) u sd col

end Book.Corner
