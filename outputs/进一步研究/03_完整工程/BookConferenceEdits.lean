import BookRamsey
import BookPreserveBlue

/-! ## EvenEditBase -/

/-!
# Arbitrary edits to a conference graph

Consider the old graph on 4n−3 vertices. The colouring on its one-point
extension may differ from it on old edges of either colour. The edits
are counted without orientation. A blue edge of the old graph which
becomes red is a loss. A red one which becomes blue is a gain.
-/

namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ}

def gain (C : X → X → ℤ) (c : Option X → Option X → Bool) (x y : X) : ℤ :=
  if C x y = -1 ∧ c (some x) (some y) = true then 1 else 0

def loss (C : X → X → ℤ) (c : Option X → Option X → Bool) (x y : X) : ℤ :=
  if C x y = 1 ∧ c (some x) (some y) = false then 1 else 0

def gains (C : X → X → ℤ) (c : Option X → Option X → Bool) (x : X) := ∑ y, gain C c x y
def losses (C : X → X → ℤ) (c : Option X → Option X → Bool) (x : X) := ∑ y, loss C c x y

/-- Number of old unordered edges whose colours change. -/
noncomputable def edits (C : X → X → ℤ) (c : Option X → Option X → Bool) : ℤ :=
  let o := Fintype.equivFin X
  ∑ x, ∑ y, if o x < o y then gain C c x y + loss C c x y else 0

structure Avoid (C : X → X → ℤ) (c : Option X → Option X → Bool) (n : ℕ) : Prop where
  conf : Conference C
  size : Fintype.card X + 3 = 4*n
  symm : ∀ x y, c x y = c y x
  red : ¬ Contains c false (n-1)
  blue : ¬ Contains c true n

theorem gains_nonneg (x : X) : 0 ≤ gains C c x :=
  sum_nonneg fun _ _ => by unfold gain; split <;> decide
theorem losses_nonneg (x : X) : 0 ≤ losses C c x :=
  sum_nonneg fun _ _ => by unfold loss; split <;> decide

namespace Avoid
variable (a : Avoid C c n)
include a

theorem total : (∑ x, gains C c x) + ∑ x, losses C c x = 2 * edits C c := by
  let o := Fintype.equivFin X
  let f (x y : X) := if o x < o y then gain C c x y + loss C c x y else 0
  have form (x y : X) : gain C c x y + loss C c x y = f x y + f y x := by
    by_cases e : x=y
    · subst y
      simp [f,gain,loss,a.conf.diag]
    rcases lt_or_gt_of_ne (o.injective.ne e) with h|h <;>
      simp [f,h,not_lt_of_ge h.le,gain,loss,a.conf.valid.1 y x,a.symm (some y) (some x)]
  simp only [gains,losses,← sum_add_distrib,form]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => f y x),← two_mul]
  rfl

theorem loss_twice (x : X) : 2 * losses C c x ≤ ∑ y, losses C c y := by
  classical
  have sym (y : X) : loss C c y x = loss C c x y := by
    simp [loss,a.conf.valid.1 y x,a.symm (some y) (some x)]
  have diag : loss C c x x = 0 := by simp [loss,a.conf.diag]
  have lo (y : X) (_ : y ∈ univ.erase x) : loss C c x y ≤ losses C c y := by
    rw [← sym]
    exact single_le_sum (f := loss C c y) (fun i _ => by unfold loss; split <;> decide) (mem_univ x)
  have k := sum_le_sum lo
  rw [sum_erase_eq_sub (mem_univ x),sum_erase_eq_sub (mem_univ x),diag] at k
  change (losses C c x) - 0 ≤ _ at k
  omega

theorem loss_exists (m : n%4 = 0) : 2 ≤ ∑ x, losses C c x := by
  by_contra! h
  have keep (x y : X) (e : C x y = 1) : c (some x) (some y) = true := by
    by_contra! k
    have z : loss C c x y ≤ losses C c x :=
      single_le_sum (f := loss C c x) (fun i _ => by unfold loss; split <;> decide) (mem_univ y)
    simp only [loss,e,k,and_self,↓reduceIte] at z
    have := a.loss_twice x
    omega
  exact (preserve_blue a.conf a.size m a.symm keep).elim a.red a.blue

variable [DecidableEq X]

def signed (c : Option X → Option X → Bool) (x y : Option X) : ℤ :=
  if x=y then 0 else val (c x y)

theorem tight : RowDefect.Tight (signed c) := by
  have valid : Valid (signed c) := by
    constructor
    · intro x y
      simp only [signed,a.symm x y,eq_comm (a:=x) (b:=y)]
    · intro x y ne
      simp only [signed,ite_eq_right ne]
      cases c x y <;> unfold Sign <;> decide
  refine RowDefect.of_avoid valid (fun x => by simp [signed]) ?_
    (fun i j ne => by simp [signed,ne]) a.red a.blue
  rw [Fintype.card_option]
  have := a.size
  omega

theorem signed_old (x y : X) :
    signed c (some x) (some y) = C x y + 2 * gain C c x y - 2 * loss C c x y := by
  by_cases e : x=y
  · subst y
    simp [signed,a.conf.diag,gain,loss]
  rcases a.conf.valid.2 x y e with h|h <;> cases k : c (some x) (some y) <;>
    simp [signed,gain,loss,k,e,h,val]

theorem quiet_clique {x y : X} (hx : x ∈ redSide c) (hy : y ∈ redSide c)
    (qx : gains C c x = 0) (qy : gains C c y = 0) (ne : x ≠ y) : C x y = 1 := by
  have le {i : X} (z : gains C c i = 0) (j : X) : signed c (some i) (some j) ≤ C i j := by
    have w : gain C c i j ≤ gains C c i :=
      single_le_sum (f := gain C c i) (fun k _ => by unfold gain; split <;> decide) (mem_univ j)
    rw [a.signed_old]
    unfold loss
    split <;> omega
  have lim (i j : X) : C i j ≤ 1 := by
    by_cases eq : i=j
    · subst j
      rw [a.conf.diag]
      decide
    rcases a.conf.valid.2 i j eq with h|h <;> omega
  rcases a.conf.valid.2 x y ne with e|e
  · have edge : signed c (some x) (some y) = -1 := by
      have t := le qx y
      cases h : c (some x) (some y) <;> simp [signed,ne,e,h,val] at t ⊢
    let K (i j : X) := signed c (some i) (some j)
    have prod (i : X) (_ : i ∈ univ) :
        C x i * C y i - C x i - C y i ≤ K x i * K y i - K x i - K y i := by
      have u : 1 - C x i ≤ 1 - K x i := sub_le_sub_left (le qx i) _
      have v : 1 - C y i ≤ 1 - K y i := sub_le_sub_left (le qy i) _
      have z := mul_le_mul u v (sub_nonneg.mpr (lim y i)) ((sub_nonneg.mpr (lim x i)).trans u)
      linarith
    have k := sum_le_sum prod
    have p : ∑ i, C x i * C y i = -1 := a.conf.corr x y ne
    have r (i : X) : ∑ j, C i j = 0 := a.conf.balanced i
    simp only [sum_sub_distrib,p,r] at k
    have t := a.tight (some x) (some y) (by simpa using ne)
    have sx : signed c (some x) none = -1 := by
      simp [signed,a.symm (some x) none,mem_redSide.mp hx,val]
    have sy : signed c (some y) none = -1 := by
      simp [signed,a.symm (some y) none,mem_redSide.mp hy,val]
    simp only [RowDefect.dev,dot,row,Fintype.sum_option,edge,sx,sy] at t
    unfold K at k
    omega
  exact e

end Avoid
end Book.EvenEdits

/-! ## EvenEditSlice -/

/-!
# Elementary spectral identities used for the edit bounds

All sums use integers. For any vertex subset B of a conference graph
put z = C 1_B. Then Cz = q 1_B − |B| and ||z||² = |B|(q−|B|).
-/
namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}

omit [DecidableEq X] in
theorem mean_zero (h : Conference C) (B : Finset X) :
    ∑ x, slice C B x = 0 := by
  have col (y : X) : ∑ x, C x y = 0 := by
    simp_rw [h.valid.1 _ y]
    exact h.balanced y
  unfold slice
  rw [sum_comm]
  simp [col]

theorem action (h : Conference C) (B : Finset X) (i : X) :
    (∑ j, C i j * slice C B j) = (if i ∈ B then (Fintype.card X:ℤ) else 0) - B.card := by
  have eq (k : X) : (∑ j, C i j * C j k) =
      (if i=k then (Fintype.card X : ℤ) else 0) - 1 := by
    simp_rw [h.valid.1 _ k]
    change dot C i k = _
    by_cases e : i=k
    · subst k
      rw [square_diag h.valid h.diag,ite_eq_left rfl]
    rw [h.corr i k e,ite_eq_right e]
    rfl
  simp only [slice,mul_sum]
  rw [sum_comm]
  simp [eq,sum_sub_distrib]

theorem energy (h : Conference C) (B : Finset X) :
    ∑ x, (slice C B x)^2 = B.card * ((Fintype.card X : ℤ) - B.card) := by
  calc
    _ = ∑ i ∈ B, ∑ j, C i j * slice C B j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul]
      simp only [h.valid.1 _ j,sq]
      rfl
    _ = _ := by
      have z (i : X) (m : i ∈ B) : (∑ j, C i j * slice C B j) =
          (Fintype.card X:ℤ) - B.card := by rw [action h,ite_eq_left m]
      simp [sum_congr rfl z,mul_sub]

theorem clique_sq (h : Conference C) (U : Finset X)
    (pair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → C i j = 1) :
    (U.card : ℤ) ^ 2 ≤ Fintype.card X := by
  have on (i : X) (hi : i ∈ U) : slice C U i + 1 = U.card := by
    have w (j : X) (hj : j ∈ U) : C i j = 1 - if i=j then 1 else 0 := by
      by_cases e : i=j
      · subst j
        simp [h.diag]
      simp [e,pair i hi j hj e]
    unfold slice
    rw [sum_congr rfl w]
    simp [sum_sub_distrib,hi]
  have lo : ∑ i ∈ U, (slice C U i + 1)^2 ≤ ∑ i, (slice C U i + 1)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have left : ∑ i ∈ U, (slice C U i + 1)^2 = (U.card:ℤ)*U.card^2 := by
    rw [sum_congr rfl fun i hi => congrArg (fun t : ℤ => t^2) (on i hi)]
    simp
  have right : ∑ i, (slice C U i + 1)^2 =
      U.card * ((Fintype.card X:ℤ)-U.card) + Fintype.card X := by
    simp only [add_sq,sum_add_distrib,energy h,sum_const,card_univ,
      nsmul_eq_mul,mul_one,one_pow,← mul_sum,mean_zero h]
    ring
  rw [left,right] at lo
  by_contra! bad
  have t := mul_pos (show (0:ℤ) < U.card + 1 by omega) (sub_pos.mpr bad)
  linarith

/-- Integer form of the discrepancy estimate for the cut induced by B. -/
theorem cut_sq (h : Conference C) (B : Finset X) (a b : ℤ)
    (ha : a = (Fintype.card X:ℤ)-B.card) (hb : b=B.card)
    (pa : 0 < a) (pb : 0 < b) :
    (Fintype.card X:ℤ) * (∑ i ∈ B, slice C B i)^2 ≤ (a*b)^2 := by
  let x := ∑ i ∈ B, slice C B i
  let w (i : X) : ℤ := if i ∈ B then a else -b
  have q : (Fintype.card X:ℤ) = a+b := by omega
  have w2 : ∑ i, (w i)^2 = a*b*(a+b) := by
    have z (i : X) : (w i)^2 = b^2 + if i ∈ B then a^2-b^2 else 0 := by
      unfold w
      split <;> ring
    simp only [z,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter,q,← hb]
    ring
  have cross : ∑ i, w i * slice C B i = (a+b)*x := by
    have z (i : X) : w i * slice C B i =
        (if i ∈ B then (a+b)*slice C B i else 0) - b*slice C B i := by
      unfold w
      split <;> ring
    simp only [z,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,
      mean_zero h,mul_zero,sub_zero,x]
  have nonneg : 0 ≤ ∑ i, (a*b*slice C B i - x*w i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have eq (i : X) : (a*b*slice C B i - x*w i)^2 =
      (a*b)^2*(slice C B i)^2 + x^2*(w i)^2 - 2*a*b*x*(w i*slice C B i) := by ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum,energy h,w2,cross,q,← hb] at nonneg
  rw [q]
  change (a+b)*x^2 ≤ _
  by_contra! bad
  have t := mul_pos (mul_pos pa pb) (sub_pos.mpr bad)
  linarith

end Book.EvenEdits

/-! ## EvenEditFloor -/

/-!
# Separating the nonnegative slack from the edit counts

Write B for the old vertices joined in red to the new vertex. Let
h = 2n−2−|B|. The old signed degrees into B are at least h off B,
and at least 1−h on B, up to twice the number of helpful changes.
-/
namespace Book.EvenEdits
open Finset EvenConference

variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ}

def quiet (C : X → X → ℤ) (c : Option X → Option X → Bool) :=
  (redSide c).filter fun i => gains C c i = 0

def spare (C : X → X → ℤ) (c : Option X → Option X → Bool) (i : X) : ℤ :=
  if i ∈ redSide c then 1 - gains C c i else -losses C c i

def height (c : Option X → Option X → Bool) (n : ℕ) : ℤ :=
  2 * (n:ℤ) - 2 - (redSide c).card

def excess (C : X → X → ℤ) (B : Finset X) (h : ℤ) (i : X) :=
  slice C B i - floorAt B h i

def slack (C : X → X → ℤ) (c : Option X → Option X → Bool) (h : ℤ) (i : X) :=
  excess C (redSide c) h i - 2 * spare C c i

namespace Avoid
variable (a : Avoid C c n)
include a

theorem quiet_bound : ((quiet C c).card:ℤ)^2 ≤ Fintype.card X := by
  apply clique_sq a.conf
  intro x hx y hy ne
  obtain ⟨xb,xq⟩ := mem_filter.mp hx
  obtain ⟨yb,yq⟩ := mem_filter.mp hy
  exact a.quiet_clique xb yb xq yq ne

theorem slack_nonneg (i : X) {h : ℤ} (hh : h = height c n) : 0 ≤ slack C c h i := by
  let s (j : X) := signed c none (some j)
  let K (j : X) := signed c (some i) (some j)
  have defn (j : X) : s j = 1 - (if j ∈ redSide c then 2 else 0) := by
    cases k : c none (some j) <;> simp [s,signed,k,val]
  have si : signed c (some i) none = s i := by
    simp [signed,s,a.symm (some i) none]
  have d : RowDefect.dev (signed c) none = 2*h := by
    have p : (∑ j, s j) = (Fintype.card X:ℤ) - (redSide c).card * 2 := by
      simp only [defn,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [RowDefect.dev,row,Fintype.sum_option,show signed c none none = 0 by simp [signed]]
    change 0 + (∑ j, s j) - 1 = _
    unfold height at hh
    have := a.size
    omega
  have dotc : ∑ j, s j * C i j = -2 * slice C (redSide c) i := by
    have bal : ∑ j, C i j = 0 := a.conf.balanced i
    simp [defn,sub_mul,sum_sub_distrib,bal,ite_mul,← sum_filter,← mul_sum,slice,redSide]
  have v (j : X) (_ : j ∈ univ) : s j * C i j + s i * C i j -
      4 * (if i ∈ redSide c then gain C c i j else loss C c i j) ≤
      s j * K j + s i * K j := by
    unfold K
    rw [a.signed_old,defn,defn]
    by_cases xi : i ∈ redSide c <;> by_cases xj : j ∈ redSide c <;>
      simp only [xi,xj,↓reduceIte] <;>
      unfold gain loss <;> split_ifs <;> omega
  have w := sum_le_sum v
  have bal : ∑ j, C i j = 0 := a.conf.balanced i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,bal,dotc,mul_zero,add_zero] at w
  have key := a.tight none (some i) (by simp)
  rw [d,dot,Fintype.sum_option,show signed c none none = 0 by simp [signed],
    zero_mul,zero_add,RowDefect.dev,row,Fintype.sum_option,si] at key
  change (∑ j, s j * K j) + s i * (2*h + (s i + (∑ j, K j) - 1)) ≤ 0 at key
  unfold slack excess spare floorAt
  by_cases b : i ∈ redSide c
  · rw [show s i = -1 by simp [defn,b]] at key w
    simp only [ite_eq_left b] at w ⊢
    unfold gains
    omega
  · rw [show s i = 1 by simp [defn,b]] at key w
    simp only [ite_eq_right b] at w ⊢
    unfold losses
    omega

end Avoid

theorem mass (C : X → X → ℤ) (B : Finset X) (h : ℤ) (hc : Conference C) :
    ∑ i, excess C B h i = B.card*(2*h+1) - Fintype.card X*h := by
  have one (i : X) : floorAt B h i = h - if i ∈ B then 2*h+1 else 0 := by
    unfold floorAt
    split <;> ring
  simp only [excess,one,sum_sub_distrib,mean_zero hc,sum_const,card_univ,
    nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  ring

theorem mass_sq (C : X → X → ℤ) (B : Finset X) (h s : ℤ)
    (hc : Conference C) (card : (Fintype.card X:ℤ) = 2*B.card+2*h+1)
    (hs : s = B.card*(2*h+1) - Fintype.card X*h) :
    ∑ i, ((excess C B h i)^2 + 2 * floorAt B h i * excess C B h i) =
      s^2 + 2*h*(h+1)*s := by
  have one (i : X) : (excess C B h i)^2 + 2 * floorAt B h i * excess C B h i =
      (slice C B i)^2 - h^2 - if i ∈ B then 2*h+1 else 0 := by
    unfold excess floorAt
    split <;> ring
  simp only [one,sum_sub_distrib,energy hc,sum_const,card_univ,nsmul_eq_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,hs,card]
  ring

end Book.EvenEdits

/-! ## EvenEditBudget -/

/-!
# The edit budget

Each red-side vertex outside the untouched clique accounts for at
least one gain. After paying for these vertices, the remaining
directed edits control the whole negative part of the excess.
-/
namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ} {M U h s e G : ℤ}

def mark (B : Finset X) (i : X) : ℤ := if i ∈ B then 1 else 0

theorem sum_mark (B : Finset X) : ∑ i, mark B i = (B.card:ℤ) := by
  simp [mark]

def rest (C : X → X → ℤ) (c : Option X → Option X → Bool) (i : X) :=
  gains C c i - mark (redSide c) i + mark (quiet C c) i

def debt (C : X → X → ℤ) (c : Option X → Option X → Bool) (i : X) :=
  mark (quiet C c) i - spare C c i

theorem parts (i : X) : 0 ≤ rest C c i ∧ 0 ≤ debt C c i ∧
    debt C c i ≤ rest C c i + losses C c i ∧
    mark (redSide c) i - gains C c i - losses C c i ≤ spare C c i := by
  have := gains_nonneg (C:=C) (c:=c) i
  have := losses_nonneg (C:=C) (c:=c) i
  by_cases b : i ∈ redSide c <;> by_cases d : gains C c i = 0 <;>
    simp only [rest,debt,mark,quiet,mem_filter,spare,b,d,↓reduceIte,and_true,and_false] <;> omega

theorem Avoid.basic (a : Avoid C c n) :
    (n:ℤ) - 1 + (height c n)^2 ≤ 2 * edits C c := by
  let z := height c n
  have funsum := sum_le_sum (s := univ) fun i _ => (parts (C:=C) (c:=c) i).2.2.2
  simp only [sum_sub_distrib,sum_mark] at funsum
  have nonneg : 0 ≤ ∑ i, slack C c z i :=
    sum_nonneg fun i _ => a.slack_nonneg i rfl
  simp only [slack,sum_sub_distrib,← mul_sum,mass C _ _ a.conf] at nonneg
  have sz : (Fintype.card X:ℤ) = 4*n-3 := by have := a.size; omega
  have b : ((redSide c).card:ℤ) = 2*n-2-z := by unfold z height; ring
  rw [sz,b] at nonneg
  rw [b] at funsum
  change (n:ℤ) - 1 + z^2 ≤ _
  linarith [a.total]

/-- M bounds the number of directed edits and U bounds the size
of the untouched clique. The last four parameters are derived. -/
structure Budget (C : X → X → ℤ) (c : Option X → Option X → Bool)
    (n : ℕ) (M U h s e G : ℤ) : Prop where
  avoid : Avoid C c n
  enough : 2 * edits C c ≤ M
  upper : ((quiet C c).card:ℤ) ≤ U
  lost : 2 ≤ ∑ i, losses C c i
  hh : h = height c n
  hs : s = (redSide c).card*(2*h+1) - Fintype.card X*h
  he : e = M - (redSide c).card + U
  hg : G = s + 2*(M - (redSide c).card)

namespace Budget
variable (b : Budget C c n M U h s e G)
include b

theorem residual : (∑ i, rest C c i) + ∑ i, losses C c i ≤ e := by
  simp only [rest,sum_add_distrib,sum_sub_distrib,sum_mark]
  have := b.upper
  have := b.enough
  have := b.he
  have := b.avoid.total
  omega

theorem debt_total : ∑ i, debt C c i ≤ e := by
  have k := sum_le_sum (s := univ) fun i _ => (parts (C:=C) (c:=c) i).2.2.1
  rw [sum_add_distrib] at k
  exact k.trans b.residual

theorem loss_cap : ∑ i, losses C c i ≤ e := by
  have z : 0 ≤ ∑ i, rest C c i := sum_nonneg fun i _ => (parts i).1
  exact le_trans (le_add_of_nonneg_left z) b.residual

theorem debt_cap (large : 4 ≤ e) (i : X) : debt C c i ≤ e-2 := by
  by_cases h : i ∈ redSide c
  · have z : debt C c i = rest C c i := by
      simp only [debt,spare,rest,mark,h,↓reduceIte]
      ring
    have d : rest C c i ≤ ∑ j, rest C c j :=
      single_le_sum (fun j _ => (parts j).1) (mem_univ i)
    have := b.lost
    have := b.residual
    omega
  · have z : debt C c i = losses C c i := by simp [debt,spare,mark,quiet,h]
    have := b.avoid.loss_twice i
    have := b.loss_cap
    omega

theorem gpos (i : X) : 0 ≤ slack C c h i := b.avoid.slack_nonneg i b.hh

theorem gsum : ∑ i, slack C c h i ≤ G := by
  have k := sum_le_sum (s := univ) fun i _ => (parts (C:=C) (c:=c) i).2.2.2
  simp only [sum_sub_distrib,sum_mark] at k
  simp only [slack,sum_sub_distrib,← mul_sum,mass C _ _ b.avoid.conf]
  have := b.avoid.total
  have := b.enough
  have := b.hs
  have := b.hg
  omega

theorem gmax : 0 ≤ G :=
  (sum_nonneg (s:=univ) fun i _ => b.gpos i).trans b.gsum

theorem gcap (i : X) : slack C c h i ≤ G :=
  (single_le_sum (fun j _ => b.gpos j) (mem_univ i)).trans b.gsum

theorem total_energy :
    ∑ i, ((excess C (redSide c) h i)^2 +
      2 * floorAt (redSide c) h i * excess C (redSide c) h i) =
      s^2 + 2*h*(h+1)*s := by
  refine mass_sq _ _ _ _ b.avoid.conf ?_ b.hs
  have := b.avoid.size
  have z := b.hh
  unfold height at z
  omega

theorem in_red :
    2*((redSide c).card:ℤ)-2*(M-2) ≤ ∑ i ∈ redSide c, excess C (redSide c) h i := by
  have le (i : X) (hi : i ∈ redSide c) :
      2 - 2*gains C c i ≤ excess C (redSide c) h i := by
    have d := b.gpos i
    simp only [slack,spare,hi,↓reduceIte] at d
    omega
  have k := sum_le_sum le
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at k
  have bound : ∑ i ∈ redSide c, gains C c i ≤ ∑ i, gains C c i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => gains_nonneg _
  have := b.avoid.total
  have := b.enough
  have := b.lost
  omega

end Budget
end Book.EvenEdits
