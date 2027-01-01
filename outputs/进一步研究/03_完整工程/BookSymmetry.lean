import BookRamsey
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement

/-! ## Bifold -/

/-!
# A square-window condition for consecutive books

Consider a two-colouring of two equal parts. Assume the signed internal
degree a and the signed external degree b are constant across *both*
parts. Assume also that every edge between parts has an even number of
pages of its colour. No condition on the individual internal page
parities is required.

At order 4n−2, avoiding the books forces the odd part size q = 2n−1
to lie between r²−r+1 and r², where r is a or 1−a depending on the
parity of n. This gives an obstruction even when the degrees are not
balanced. The parity hypothesis holds in every abelian Cayley colouring.
-/

namespace Book.Bifold
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {K : Bool × X → Bool × X → ℤ} {a b : ℤ} {n : ℕ}

structure Uniform (K : Bool × X → Bool × X → ℤ) (a b : ℤ) : Prop where
  valid : Valid K
  diag : ∀ i, K i i = 0
  parts : ∀ i x j, (∑ y, K (i,x) (j,y)) = if i=j then a else b

def EvenCross (K : Bool × X → Bool × X → ℤ) : Prop :=
  ∀ x y, (pages K (K (false,x) (true,y)) (false,x) (true,y)).card % 2 = 0

def Avoid (K : Bool × X → Bool × X → ℤ) (n : ℕ) : Prop :=
  ∀ i j, i ≠ j → (pages K (K i j) i j).card +
    (if K i j = 1 then 1 else 2) ≤ n

omit [DecidableEq X] in
theorem Uniform.rows (h : Uniform K a b) (i : Bool × X) : row K i = a+b := by
  rcases i with ⟨i,x⟩
  unfold row
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h.parts,h.parts]
  cases i <;> simp [add_comm]

/-- The entries measure four times the excess over the allowed page count. -/
private def entry (K : Bool × X → Bool × X → ℤ) (s : ℤ) (i j : Bool × X) :=
  dot K i j + 2*(s-1)*K i j

omit [DecidableEq X] in
private theorem part_total (h : Uniform K a b) (x : X) (j : Bool) :
    (∑ y, entry K (a+b) (false,x) (j,y)) =
      (if j then 2*a*b else a^2+b^2) + 2*(a+b-1)*(if j then b else a) := by
  have e (i : Bool) (z : X) : (∑ y, K (j,y) (i,z)) = if i=j then a else b := by
    simp_rw [h.valid.1 (j,_) (i,z)]
    exact h.parts i z j
  have d : (∑ y, dot K (false,x) (j,y)) = if j then 2*a*b else a^2+b^2 := by
    unfold dot
    rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [← mul_sum,e,← sum_mul,h.parts]
    cases j <;> simp <;> ring
  unfold entry
  rw [sum_add_distrib,← mul_sum,h.parts,d]
  cases j <;> simp

private theorem count (h : Uniform K a b) (sz : Fintype.card X + 1 = 2*n)
    (i j : Bool × X) (ne : i ≠ j) :
    entry K (a+b) i j =
      4 * ((pages K (K i j) i j).card + (if K i j = 1 then (1:ℤ) else 2) - n) := by
  have t := four_pages h.valid ne (rfl : K i j = K i j)
  rw [h.rows,h.rows,h.diag,h.diag,Fintype.card_prod,Fintype.card_bool] at t
  unfold entry
  rcases h.valid.2 i j ne with l|l <;> rw [l] at t ⊢ <;> norm_num at t ⊢ <;> omega

private theorem inside (h : Uniform K a b) (sz : Fintype.card X + 1 = 2*n)
    (avoid : Avoid K n) (x : X) :
    2*a*(a-1)+(a+b)^2 ≤ 2*(Fintype.card X : ℤ)-1 := by
  have w (y : X) (_ : y ∈ univ) : entry K (a+b) (false,x) (false,y) ≤
      if x=y then 2*(Fintype.card X : ℤ)-1 else 0 := by
    by_cases z : x=y
    · subst y
      simp [entry,h.diag,square_diag h.valid h.diag,Fintype.card_prod]
    have ne : (false,x) ≠ (false,y) := by simp [z]
    rw [ite_eq_right z,count h sz _ _ ne]
    have t := avoid _ _ ne
    split <;> split at t <;> omega
  have q := sum_le_sum w
  rw [part_total h] at q
  simp at q
  linarith

private theorem outside (h : Uniform K a b) (sz : Fintype.card X + 1 = 2*n)
    (avoid : Avoid K n) (par : EvenCross K) (x : X) :
    2*b*(2*a+b-1) ≤ -2*(Fintype.card X : ℤ) +
      (if n%2=0 then -2 else 2)*b := by
  have w (y : X) (_ : y ∈ univ) : entry K (a+b) (false,x) (true,y) ≤
      -2 + (if n%2=0 then -2 else 2)*K (false,x) (true,y) := by
    have ne : (false,x) ≠ (true,y) := by simp
    rw [count h sz _ _ ne]
    have q := par x y
    have t := avoid _ _ ne
    rcases h.valid.2 _ _ ne with k|k <;> rw [k] at q t ⊢ <;>
      norm_num at t ⊢ <;> split <;> omega
  have z := sum_le_sum w
  rw [part_total h,sum_add_distrib,← mul_sum,h.parts] at z
  simp only [sum_const,card_univ,nsmul_eq_mul,↓reduceIte,
    Bool.false_eq_true] at z
  linarith

/-- r is the signed internal degree for even n and its reflection for odd n. -/
def scale (n : ℕ) (a : ℤ) := if n%2=0 then a else 1-a

theorem window (h : Uniform K a b) (sz : Fintype.card X + 1 = 2*n)
    (avoid : Avoid K n) (par : EvenCross K) :
    let r := scale n a
    0 < r ∧ r^2-r < Fintype.card X ∧ (Fintype.card X : ℤ) ≤ r^2 := by
  have hx : 0 < Fintype.card X := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hx
  have c := inside h sz avoid x
  have d := outside h sz avoid par x
  have eq : (scale n a)^2 - scale n a = a*(a-1) := by
    unfold scale
    split <;> ring
  have hi : (scale n a)^2 - scale n a < Fintype.card X := by
    rw [eq]
    nlinarith [sq_nonneg (a+b)]
  have lo : (Fintype.card X : ℤ) ≤ (scale n a)^2 := by
    unfold scale
    split <;> rename_i g
    · rw [ite_eq_left g] at d
      nlinarith [sq_nonneg (a+b)]
    · rw [ite_eq_right g] at d
      nlinarith [sq_nonneg (a+b-1)]
  exact ⟨by omega,hi,lo⟩

theorem impossible (sz : Fintype.card X + 1 = 2*n) (h : Uniform K a b)
    (par : EvenCross K) (k : ℕ) (left : k^2 < Fintype.card X)
    (right : Fintype.card X ≤ k*(k+1)) : ¬Avoid K n := by
  intro avoid
  obtain ⟨pos,big,small⟩ := window h sz avoid par
  have l : (k:ℤ)^2 < Fintype.card X := by exact_mod_cast left
  have r : (Fintype.card X : ℤ) ≤ (k:ℤ)*(k+1) := by exact_mod_cast right
  have z : (k:ℤ) < scale n a := by
    by_contra! t
    nlinarith
  have u : (k:ℤ)+1 ≤ scale n a := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (by omega : 0 ≤ scale n a + k)]

end Book.Bifold

/-! ## PartExchange -/

/-! # A symmetric exchange of the two parts and an arithmetic refinement -/

namespace Book.Bifold
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
variable {K : Bool × X → Bool × X → ℤ} {a b : ℤ} {n : ℕ}

def Exchange (K : Bool × X → Bool × X → ℤ) : Prop :=
  ∀ x y : X, ∃ e : X ≃ X, ∀ z,
    K (false,x) (false,z) = K (true,y) (true,e z) ∧
    K (true,y) (false,z) = K (false,x) (true,e z)

theorem Exchange.even (h : Uniform K a b) (flip : Exchange K) : EvenCross K := by
  intro x y
  obtain ⟨e,he⟩ := flip x y
  let t := K (false,x) (true,y)
  have ht : t ≠ 0 := by
    rcases h.valid.2 (false,x) (true,y) (by simp) with c|c <;> unfold t <;> omega
  let f (u : Bool × X) := if K (false,x) u = t ∧ K (true,y) u = t then 1 else (0:ℕ)
  have fe (z : X) : f (false,z) = f (true,e z) := by
    simp only [f,(he z).1,(he z).2,and_comm]
  have pc : (pages K t (false,x) (true,y)).card = ∑ u, f u := by
    unfold pages
    rw [card_filter]
    apply sum_congr rfl
    intro u _
    by_cases l : u=(false,x)
    · simp [l,f,h.diag,ht.symm]
    by_cases r : u=(true,y)
    · simp [r,f,h.diag,ht.symm]
    simp [l,r,f]
  change (pages K t (false,x) (true,y)).card % 2 = 0
  rw [pc,Fintype.sum_prod_type,Fintype.sum_bool]
  have z : (∑ u, f (false,u)) = ∑ u, f (true,u) := by
    simp_rw [fe]
    exact e.sum_comp (fun u => f (true,u))
  rw [z]
  omega

/-- Each part has odd cardinality. Constant internal degrees are even. -/
theorem Uniform.internal_mod_four (h : Uniform K a b)
    (sz : Fintype.card X + 1 = 2*n) : (a+(Fintype.card X : ℤ)-1)%4 = 0 := by
  classical
  let A : X → X → ℤ := fun x y => K (false,x) (false,y)
  have v : Valid A := ⟨fun x y => h.valid.1 _ _,fun x y e => h.valid.2 _ _ (by simp [e])⟩
  have d (x : X) : A x x = 0 := h.diag _
  let e := Fintype.equivFin X
  let f : X → X → ℤ := fun i j => if e i < e j ∧ A i j = 1 then 1 else 0
  have eq (i j : X) : (if A i j = 1 then (1:ℤ) else 0) = f i j + f j i := by
    rcases lt_trichotomy (e i) (e j) with g|g|g
    · simp [f,g,not_lt.mpr g.le]
    · have := e.injective g
      subst j
      simp [f,d]
    · simp [f,g,not_lt.mpr g.le,v.1 i j]
  have twice (i : X) : 2 * (∑ j, (f i j + f j i)) = a+(Fintype.card X : ℤ)-1 := by
    simp_rw [← eq]
    rw [degree_eq v d]
    have r : row A i = a := by simpa only [row,A,↓reduceIte] using h.parts false i false
    rw [r]
  have tot : 4 * (∑ i, ∑ j, f i j) =
      (Fintype.card X : ℤ) * (a+(Fintype.card X : ℤ)-1) := by
    have u := sum_congr (rfl : (univ : Finset X) = univ) (fun i _ => twice i)
    rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at u
    simp_rw [sum_add_distrib] at u
    rw [sum_comm (f := fun i j => f j i)] at u
    linarith
  have z : (Fintype.card X : ℤ) * (a+(Fintype.card X : ℤ)-1) % 4 = 0 := by omega
  rw [Int.mul_emod] at z
  rcases show (Fintype.card X : ℤ)%4 = 1 ∨ (Fintype.card X : ℤ)%4 = 3 by omega with u|u <;>
    rw [u] at z <;> omega

theorem refined (h : Uniform K a b) (sz : Fintype.card X + 1 = 2*n)
    (avoid : Avoid K n) (par : EvenCross K) :
    ∃ r : ℤ, 0 < r ∧ r^2-r < Fintype.card X ∧ (Fintype.card X : ℤ) ≤ r^2 ∧
      r%4 = if n%2=0 then 2 else 1 := by
  obtain ⟨p,l,r⟩ := window h sz avoid par
  refine ⟨_,p,l,r,?_⟩
  have m := h.internal_mod_four sz
  unfold scale
  split <;> omega

end Book.Bifold

/-! ## Halves -/

/-! # Two translates of the odd-order subgroup -/

namespace Book.Bifold
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A finite abelian group of order twice an odd number is the disjoint
union of a subgroup of odd order and one translate. -/
theorem halves {q : ℕ} (size : Fintype.card G = 2*q) (odd : q%2=1) :
    ∃ (H : AddSubgroup G) (e : Bool × H ≃ G) (t : G),
      Nat.card H = q ∧ ∀ i x, e (i,x) = (if i then t else 0) + x.val := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t,o⟩ := exists_prime_addOrderOf_dvd_card (G := G) 2 (by omega)
  have non : t ≠ 0 := by
    intro h
    simp [h] at o
  have qt : q • t = t := by
    rw [← mod_addOrderOf_nsmul t q,o,odd,one_smul]
  let P := AddSubgroup.zmultiples t
  have so : Nat.card P = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_zmultiples,o]
  have eq : P.index = q := by
    have p := P.index_mul_card
    rw [so,Nat.card_eq_fintype_card,size] at p
    omega
  have two (x : G) : q • x = 0 ∨ q • x = t := by
    have hp := P.nsmul_index_mem x
    rw [eq] at hp
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hp
    rw [← hk,← mod_addOrderOf_zsmul t k,o]
    norm_num
    rcases show k%2=0 ∨ k%2=1 by omega with c|c <;> simp [c]
  let H : AddSubgroup G := {
    carrier := {x : G | q • x = 0}
    zero_mem' := smul_zero _
    add_mem' := by
      intro x y hx hy
      change q • (x+y) = 0
      rw [smul_add,show q • x = 0 from hx,show q • y = 0 from hy,add_zero]
    neg_mem' := by
      intro x hx
      change q • (-x) = 0
      rw [smul_neg,show q • x = 0 from hx,neg_zero] }
  let f : Bool × H → G := fun p => (if p.1 then t else 0) + p.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have s : i=j := by
      have r := congrArg (fun z : G => q • z) h
      have hx : q • x.val = 0 := x.property
      have hy : q • y.val = 0 := y.property
      cases i <;> cases j <;> simp [f,smul_add,qt,hx,hy,non,non.symm] at r ⊢
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  have sur : Function.Surjective f := by
    intro x
    rcases two x with g|g
    · exact ⟨(false,⟨x,g⟩),zero_add _⟩
    have u : q • (x-t) = 0 := by rw [smul_sub,g,qt,sub_self]
    exact ⟨(true,⟨x-t,u⟩),by change t+(x-t) = x; abel⟩
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨H,e,t,?_,fun _ _ => rfl⟩
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := G),size] at h
  omega

end Book.Bifold

/-! ## Cayley -/

/-!
# Abelian Cayley colourings of two consecutive books

A symmetric colouring invariant under all translations of a finite
abelian group splits into two equal parts with the same internal
degrees. Reflection across the sum of the two endpoints of a cross
edge pairs all its pages. Consequently the odd half-order has to be
very close to a square with a prescribed residue for the square root.
-/

namespace Book.Bifold
open Finset
variable {G : Type} [AddCommGroup G]

/-- Translation invariance, without a convention on the diagonal. -/
def Invariant (c : G → G → Bool) : Prop :=
  ∀ x y z, c (x+z) (y+z) = c x y

variable {H : AddSubgroup G} {f : G → ℤ} {e : Bool × H ≃ G} {t : G}

private def mat (f : G → ℤ) (e : Bool × H ≃ G) (i j : Bool × H) : ℤ := f (e j - e i)

private theorem reflect (aff : ∀ i x, e (i,x) = (if i then t else 0) + x.val)
    (neg : ∀ x, f (-x) = f x) : Exchange (mat f e) := by
  intro x y
  refine ⟨Equiv.subLeft (x+y),fun z => ?_⟩
  unfold mat
  constructor <;> rw [← neg (_ - _)] <;> congr 1 <;>
    simp only [aff,Equiv.subLeft_apply,AddSubgroup.coe_sub,AddSubgroup.coe_add,↓reduceIte] <;>
    abel

private theorem uniform [Fintype H]
    (aff : ∀ i x, e (i,x) = (if i then t else 0) + x.val)
    (neg : ∀ x, f (-x) = f x) (zero : f 0 = 0)
    (sg : ∀ x, x ≠ 0 → Sign (f x)) :
    Uniform (mat f e) (∑ y : H, f y.val) (∑ y : H, f (t+y.val)) := by
  constructor
  · constructor
    · intro i j
      simp only [mat,← neg_sub (e i) (e j),neg]
    · intro i j ne
      exact sg _ (sub_ne_zero.mpr (e.injective.ne ne.symm))
  · intro i
    simp [mat,zero]
  intro i x j
  have inside (i : Bool) : (∑ y : H, mat f e (i,x) (i,y)) = ∑ y : H, f y.val := by
    rw [← (Equiv.subRight x).sum_comp (fun y : H => f y.val)]
    exact sum_congr rfl (fun y _ => by simp [mat,aff])
  cases i <;> cases j
  · exact inside false
  · rw [← (Equiv.subRight x).sum_comp (fun y : H => f (t+y.val))]
    apply sum_congr rfl
    intro y _
    simp [mat,aff,add_sub_assoc]
  · rw [← (Equiv.subLeft x).sum_comp (fun y : H => f (t+y.val))]
    apply sum_congr rfl
    intro y _
    unfold mat
    rw [← neg (_ - _)]
    simp [aff,add_sub_assoc]
  · exact inside true

/-- The only candidate half-orders in the abelian Cayley subclass. -/
def Possible (n : ℕ) : Prop :=
  ∃ r : ℤ, 0 < r ∧ r^2-r < 2*(n:ℤ)-1 ∧ 2*(n:ℤ)-1 ≤ r^2 ∧
    r%4 = if n%2=0 then 2 else 1

variable [Fintype G] {n : ℕ} {c : G → G → Bool}

theorem abelian (size : Fintype.card G + 2 = 4*n)
    (sym : ∀ i j, c i j = c j i) (inv : Invariant c)
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) : Possible n := by
  classical
  obtain ⟨H,e,t,card,aff⟩ := halves (G := G) (q := 2*n-1) (by omega) (by omega)
  let f : G → ℤ := fun x => if x=0 then 0 else val (c 0 x)
  have neg (x : G) : f (-x) = f x := by
    have w := inv 0 (-x) x
    rw [zero_add,neg_add_cancel,sym] at w
    simp [f,w]
  have zero : f 0 = 0 := by simp [f]
  have sig (x : G) (ne : x ≠ 0) : Sign (f x) := by
    simp only [f,ite_eq_right ne]
    cases c 0 x <;> simp [Sign,val]
  have h := uniform aff neg zero sig
  have parity := Exchange.even h (reflect aff neg)
  have sz : Fintype.card H + 1 = 2*n := by rw [← Nat.card_eq_fintype_card,card]; omega
  let g : Bool × H → Bool × H → Bool := fun i j => c (e i) (e j)
  have colouring (i j : Bool × H) (ne : i ≠ j) : mat f e i j = val (g i j) := by
    have w := inv 0 (e j-e i) (e i)
    rw [zero_add,sub_add_cancel] at w
    simp [mat,f,g,sub_ne_zero.mpr (e.injective.ne ne.symm),w]
  have avoid : Avoid (mat f e) n := by
    intro i j ne
    rcases h.valid.2 i j ne with u|u
    · have bound : (pages (mat f e) (-1) i j).card < n-1 := by
        by_contra! b
        exact red (Contains.map e.toEmbedding ((contains_iff colouring false (n-1)).mpr
          ⟨i,j,ne,u,b⟩))
      rw [u]
      norm_num
      omega
    · have bound : (pages (mat f e) 1 i j).card < n := by
        by_contra! b
        exact blue (Contains.map e.toEmbedding ((contains_iff colouring true n).mpr
          ⟨i,j,ne,u,b⟩))
      rw [u]
      simp
      omega
  have u := refined h sz avoid parity
  rwa [show (Fintype.card H : ℤ) = 2*(n:ℤ)-1 by omega] at u

/-- No invariant colouring can be extremal at any of these parameters. -/
theorem excluded (size : Fintype.card G + 2 = 4*n)
    (sym : ∀ i j, c i j = c j i) (inv : Invariant c) (bad : ¬Possible n) :
    Contains c false (n-1) ∨ Contains c true n := by
  by_contra! a
  exact bad (abelian size sym inv a.1 a.2)

end Book.Bifold

/-! ## CayleyBound -/

/-!
# Explicit forbidden intervals for translation-invariant witnesses

These exclusions concern only abelian Cayley colourings. They do not
lower the ordinary Ramsey upper bound for unrestricted colourings.
-/

namespace Book.Bifold

variable {n : ℕ}

/-- Between two successive admissible square roots, a whole interval
of consecutive book parameters is excluded. -/
theorem gap (k : ℕ) (res : k%4 = if n%2=0 then 2 else 1)
    (lo : k^2 < 2*n-1) (hi : 2*n-1 ≤ (k+3)*(k+4)) : ¬ Possible n := by
  rintro ⟨r,p,l,u,h⟩
  have g : (k:ℤ)^2 < 2*(n:ℤ)-1 := by
    have a : (k:ℤ)^2 < (↑(2*n-1) : ℤ) := by exact_mod_cast lo
    omega
  have v : 2*(n:ℤ)-1 ≤ ((k:ℤ)+3)*(k+4) := by
    have a : (↑(2*n-1):ℤ) ≤ ((k:ℤ)+3)*(k+4) := by exact_mod_cast hi
    omega
  have z : (k:ℤ) < r := by
    by_contra! w
    nlinarith
  have a : (k:ℤ)+4 ≤ r := by
    split at res <;> split at h <;> omega
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (by omega : 0 ≤ r + k + 3)]

theorem excluded_interval (even : n%2 = 0 → 51 ≤ n ∧ n ≤ 91)
    (odd : n%2 = 1 → 42 ≤ n ∧ n ≤ 78) : ¬ Possible n := by
  by_cases e : n%2=0
  · exact gap 10 (by simp [e]) (by norm_num; have := even e; omega)
      (by norm_num; have := even e; omega)
  have o := odd (by omega)
  exact gap 9 (by simp [e]) (by norm_num; omega) (by norm_num; omega)

variable {G : Type} [AddCommGroup G] [Fintype G] {c : G → G → Bool}

theorem interval (size : Fintype.card G + 2 = 4*n)
    (sym : ∀ i j, c i j = c j i) (inv : Invariant c) (lo : 51 ≤ n) (hi : n ≤ 78) :
    Contains c false (n-1) ∨ Contains c true n :=
  excluded size sym inv (excluded_interval (by omega) (by omega))

theorem at_64 (size : Fintype.card G = 254)
    (sym : ∀ i j, c i j = c j i) (inv : Invariant c) :
    Contains c false 63 ∨ Contains c true 64 :=
  interval (n := 64) (by omega) sym inv (by decide) (by decide)

theorem at_65 (size : Fintype.card G = 258)
    (sym : ∀ i j, c i j = c j i) (inv : Invariant c) :
    Contains c false 64 ∨ Contains c true 65 :=
  interval (n := 65) (by omega) sym inv (by decide) (by decide)

end Book.Bifold
