import BookRamsey
import BookSymmetry
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! ## PageParity -/

/-!
# Page parity at the lower endpoint for a gap of two

Both permitted page maxima, n−3 and n−1, have parity opposite to n.
Every edge with a page count of the other parity therefore saves at
least one page. Summing these savings bounds how many such edges a
witness can have. No regularity or symmetry group is required.
-/

namespace Book.PageParity
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
variable {n : ℕ} {c : X → X → Bool}

/-- The count used here ignores both endpoints, whatever their loop colours. -/
def matrix (c : X → X → Bool) (i j : X) := if i=j then (0:ℤ) else val (c i j)

def number (c : X → X → Bool) (i j : X) : ℕ :=
  (pages (matrix c) (matrix c i j) i j).card

omit [Fintype X] in
theorem off (i j : X) (h : i ≠ j) : matrix c i j = val (c i j) := by
  simp [matrix,h]

omit [Fintype X] in
theorem diag (c : X → X → Bool) (i : X) : matrix c i i = 0 := by
  simp [matrix]

omit [Fintype X] in
theorem valid (hs : ∀ x y, c x y = c y x) : Valid (matrix c) := by
  refine ⟨fun x y => ?_,fun i j h => ?_⟩
  · simp only [matrix,hs x y,eq_comm (a := x)]
  · rw [off i j h]
    cases c i j <;> simp [Sign,val]

private def entry (K : X → X → ℤ) (i j : X) : ℤ :=
  dot K i j + row K i * K i j + row K j * K j i - 4*K i j

omit [DecidableEq X] in
private theorem total (K : X → X → ℤ) (hs : ∀ x y, K x y = K y x) :
    (∑ i, ∑ j, entry K i j) = ∑ i, row K i * (3 * row K i - 4) := by
  have hl : (∑ i, ∑ j, row K i * K i j) = ∑ i, row K i * row K i := by
    simp only [← mul_sum,row]
  have hr : (∑ i, ∑ j, row K j * K j i) = ∑ i, row K i * row K i := by
    rw [sum_comm]
    exact hl
  have h4 : (∑ i, ∑ j, 4 * K i j) = ∑ i, 4 * row K i := by
    simp only [← mul_sum,row]
  unfold entry
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [sum_dot K hs,hl,hr,h4,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

private theorem charge (size : Fintype.card X + 4 = 4*n)
    (hs : ∀ x y, c x y = c y x)
    (red : ¬ Contains c false (n-2)) (blue : ¬ Contains c true n)
    {i j : X} (ne : i ≠ j) :
    entry (matrix c) i j ≤ if number c i j % 2 = n % 2 then -4 else 0 := by
  have v := valid hs
  have e := four_pages v ne (rfl : matrix c i j = _)
  rw [diag,diag] at e
  unfold entry number
  rw [v.1 j i]
  rcases v.2 i j ne with k|k
  · have h : (pages (matrix c) (-1) i j).card < n-2 := by
      by_contra! b
      exact red ((contains_iff (off (c := c)) false (n-2)).mpr ⟨i,j,ne,k,b⟩)
    rw [k] at e ⊢
    split <;> omega
  · have h : (pages (matrix c) 1 i j).card < n := by
      by_contra! b
      exact blue ((contains_iff (off (c := c)) true n).mpr ⟨i,j,ne,k,b⟩)
    rw [k] at e ⊢
    split <;> omega

/-- Count any collection of ordered spines whose page numbers have the
same parity as n. The collection need not be closed under reversal. -/
theorem bound (size : Fintype.card X + 4 = 4*n)
    (hs : ∀ x y, c x y = c y x)
    (red : ¬ Contains c false (n-2)) (blue : ¬ Contains c true n)
    (F : X → Finset X) (par : ∀ i j, j ∈ F i → i ≠ j ∧ number c i j % 2 = n % 2) :
    4 * (∑ i, (F i).card) ≤ (Fintype.card X)^2 := by
  have v := valid hs
  have upper (i j : X) :
      entry (matrix c) i j ≤ (if i=j then (Fintype.card X : ℤ) - 1 else 0) -
        (if j ∈ F i then 4 else 0) := by
    by_cases h : i=j
    · subst j
      have h : i ∉ F i := fun h => (par i i h).1 rfl
      simp [entry,square_diag v (diag c),diag,h]
    have h₁ := charge size hs red blue h
    rw [ite_eq_right h]
    by_cases t : j ∈ F i
    · rw [ite_eq_left (par i j t).2] at h₁
      simpa [t] using h₁
    · rw [ite_eq_right t]
      split at h₁ <;> omega
  have each (i : X) : (∑ j, entry (matrix c) i j) ≤
      (Fintype.card X : ℤ) - 1 - (F i).card * (4:ℤ) := by
    have b := sum_le_sum (s := univ) (fun j _ => upper i j)
    rw [sum_sub_distrib,sum_ite_eq,← sum_filter] at b
    simpa [sum_const] using b
  have low (r : ℤ) : -1 ≤ r * (3 * r - 4) := by
    by_cases h : r ≤ 0
    · nlinarith
    nlinarith [mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ 3*r-1 by omega)]
  have a := sum_le_sum (s := univ) (fun i _ => each i)
  have b := sum_le_sum (s := univ) (fun i _ => low (row (matrix c) i))
  rw [total _ v.1,sum_sub_distrib,← sum_mul] at a
  rw [sum_const,card_univ,nsmul_eq_mul] at a b
  zify
  linarith

theorem forces (size : Fintype.card X + 4 = 4*n)
    (hs : ∀ x y, c x y = c y x)
    (F : X → Finset X) (par : ∀ i j, j ∈ F i → i ≠ j ∧ number c i j % 2 = n % 2)
    (many : ∀ i, Fintype.card X < 4 * (F i).card) (nonempty : Nonempty X) :
    Contains c false (n-2) ∨ Contains c true n := by
  by_contra! h
  have a := bound size hs h.1 h.2 F par
  have b := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => many i)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,← pow_two] at b
  exact a.not_gt b

end Book.PageParity

/-! ## PageExchange -/

/-!
# Translation-invariant colourings in the two-page problem

If two parts of the vertex set are paired across every edge between
them, all those edges have even page numbers. More than a quarter of
the ordered pairs then have the wrong parity for an even target n.

On an abelian group, reflection pairs pages whenever the midpoint
equation is insoluble. On a general group it suffices to have an
index-two subgroup on which conjugation sends every element to itself
or its inverse.
-/
namespace Book.PageParity
open Finset

section Pairing
variable {X : Type} [Fintype X] [DecidableEq X] {c : X → X → Bool}
  {i j : X}

/-- A permutation sending the unmarked half to the marked half pairs pages. -/
theorem paired (hs : ∀ x y, c x y = c y x) (ne : i ≠ j)
    (f : X ≃ X) (mark : X → Prop)
    (flip : ∀ z, mark (f z) ↔ ¬mark z)
    (exch : ∀ z, ¬mark z →
      matrix c i (f z) = matrix c j z ∧ matrix c j (f z) = matrix c i z) :
    number c i j % 2 = 0 := by
  classical
  let t := matrix c i j
  have nt : t ≠ 0 := by
    rcases (valid hs).2 i j ne with h|h <;> unfold t <;> omega
  let a (z : X) : ℕ := if matrix c i z = t ∧ matrix c j z = t then 1 else 0
  let b (z : X) : ℕ := if mark z then a z else 0
  have count : number c i j = ∑ z, a z := by
    unfold number pages
    rw [card_filter]
    apply sum_congr rfl
    intro z _
    by_cases l : z = i
    · subst z
      simp [a,diag,nt.symm]
    by_cases r : z = j
    · subst z
      simp [a,diag,nt.symm]
    simp [l,r,a,t]
  have parts (z : X) : a z = b z + b (f z) := by
    by_cases h : mark z
    · simp [b,flip,h]
    rcases exch z h with ⟨l,r⟩
    simp [b,a,flip,h,l,r,and_comm]
  rw [count]
  simp_rw [parts]
  rw [sum_add_distrib,f.sum_comp b]
  omega

theorem free_exchange (hs : ∀ x y, c x y = c y x) (ne : i ≠ j)
    (f : X ≃ X) (inv : ∀ z, f (f z) = z) (free : ∀ z, f z ≠ z)
    (exch : ∀ z, matrix c i (f z) = matrix c j z ∧
      matrix c j (f z) = matrix c i z) : number c i j % 2 = 0 := by
  let e := Fintype.equivFin X
  refine paired hs ne f (fun z => e z < e (f z)) ?_ (fun z _ => exch z)
  intro z
  rw [inv,not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (e.injective.ne (free z)))

end Pairing

section Abelian
variable {G : Type} [AddCommGroup G] [Fintype G]

private theorem few_doubles (even : 2 ∣ Fintype.card G) :
    2 * Nat.card (Set.range (fun x : G => x+x)) ≤ Fintype.card G := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨h,oh⟩ := exists_prime_addOrderOf_dvd_card (G := G) 2 even
  have nh : h ≠ 0 := by intro a; simp [a] at oh
  have hh : h+h=0 := by rw [← two_nsmul,← oh,addOrderOf_nsmul_eq_zero]
  let T := Set.range (fun x : G => x+x)
  let half : T → G := fun y => y.property.choose
  have half2 (y : T) : half y + half y = y.val := y.property.choose_spec
  let f : Bool × T → G := fun p => (if p.1 then h else 0) + half p.2
  have twice (p : Bool × T) : f p + f p = p.2.val := by
    rcases p with ⟨u,x⟩
    simp only [f,← half2 x]
    cases u
    · simp
    change h+half x + (h+half x) = _
    rw [add_add_add_comm,hh,zero_add]
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have g := congrArg (fun z : G => z+z) eq
    rw [twice,twice] at g
    have xy : x=y := Subtype.ext g
    subst y
    cases i <;> cases j <;> simp [f,nh] at eq ⊢
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := G)] at h
  exact h

/-- Every abelian Cayley colouring is ruled out for even n. -/
theorem abelian {n : ℕ} {c : G → G → Bool}
    (size : Fintype.card G + 4 = 4*n) (even : n % 2 = 0)
    (hs : ∀ x y, c x y = c y x) (inv : Bifold.Invariant c) :
    Contains c false (n-2) ∨ Contains c true n := by
  classical
  let T := Set.range (fun x : G => x+x)
  let F : G → Finset G := fun x => (univ.image (fun z : T => z.val - x))ᶜ
  refine forces size hs F ?_ ?_ inferInstance
  · intro i j h
    have no (z : G) : z+z ≠ i+j := by
      intro e
      have p : j ∈ univ.image (fun z : T => z.val - i) :=
        mem_image.mpr ⟨⟨z+z,z,rfl⟩,mem_univ _,by change z+z-i=j; rw [e]; abel⟩
      exact (mem_compl.mp h) p
    have ne : i≠j := by intro k; exact no i (by rw [k])
    refine ⟨ne,?_⟩
    rw [even]
    have tr (x y u : G) : matrix c (x+u) (y+u) = matrix c x y := by
      simp [matrix,inv x y u]
    have eq (x y z : G) : matrix c x (x+y-z) = matrix c y z := by
      rw [← tr x _ (z-x),show x+(z-x)=z by abel,show x+y-z+(z-x)=y by abel]
      exact (valid hs).1 _ _
    apply free_exchange hs ne (Equiv.subLeft (i+j))
    · intro z; simp
    · intro z hz
      exact no z (by rw [← sub_eq_iff_eq_add'.mp hz])
    · intro z
      exact ⟨eq i j z,by rw [Equiv.subLeft_apply,add_comm i j]; exact eq j i z⟩
  · intro i
    have a := few_doubles (G := G) (by omega)
    rw [Nat.card_eq_fintype_card] at a
    have b := card_image_le (s := univ) (f := fun z : T => z.val-i)
    rw [card_univ] at b
    have c0 := Fintype.card_pos (α := G)
    unfold F
    rw [card_compl]
    change 2 * Fintype.card T ≤ _ at a
    omega

end Abelian

section General
variable {G : Type} [Group G] [Fintype G] {n : ℕ} {c : G → G → Bool}

/-- The diagonal is left unspecified in a Cayley colouring. -/
def LeftInvariant (c : G → G → Bool) : Prop :=
  ∀ g i j, i ≠ j → c (g*i) (g*j) = c i j

omit [Fintype G] in
theorem at_one [DecidableEq G] (inv : LeftInvariant c) (x y : G) :
    matrix c x y = matrix c 1 (x⁻¹*y) := by
  by_cases e : x=y
  · simp [e,diag]
  have ne : (1:G) ≠ x⁻¹*y := by
    intro h
    exact e (by rw [← one_mul y,← mul_inv_cancel x,mul_assoc,← h,mul_one])
  rw [off _ _ e,off _ _ ne]
  have t := inv x⁻¹ x y e
  rw [inv_mul_cancel] at t
  exact congrArg val t.symm

theorem index_two (size : Fintype.card G + 4 = 4*n) (even : n%2=0)
    (hs : ∀ x y, c x y = c y x) (inv : LeftInvariant c)
    (H : Subgroup G) (ix : H.index = 2)
    (action : ∀ t h : G, h ∈ H → t*h*t⁻¹ = h ∨ t*h*t⁻¹ = h⁻¹) :
    Contains c false (n-2) ∨ Contains c true n := by
  classical
  let F : G → Finset G := fun i => (univ.image (fun h : H => i*h.val))ᶜ
  refine forces size hs F ?_ ?_ inferInstance
  · intro i j h
    have no : i⁻¹*j ∉ H := by
      intro a
      exact (mem_compl.mp h) (mem_image.mpr ⟨⟨_,a⟩,mem_univ _,mul_inv_cancel_left i j⟩)
    have ne : i≠j := fun e => no (by rw [e,inv_mul_cancel]; exact H.one_mem)
    refine ⟨ne,?_⟩
    rw [even]
    let f : G ≃ G := ((Equiv.inv G).trans (Equiv.mulLeft j)).trans (Equiv.mulRight i)
    refine paired hs ne f (fun z => i⁻¹*z ∈ H) ?_ ?_
    · intro z
      change i⁻¹*(j*z⁻¹*i) ∈ H ↔ ¬ i⁻¹*z ∈ H
      rw [show i⁻¹*(j*z⁻¹*i) = (i⁻¹*j)*(i⁻¹*z)⁻¹ by group,
        Subgroup.mul_mem_iff_of_index_two ix,Subgroup.inv_mem_iff]
      simp [no]
    · intro z a
      have good : z⁻¹*j ∈ H := by
        rw [show z⁻¹*j = (i⁻¹*z)⁻¹*(i⁻¹*j) by group,
          Subgroup.mul_mem_iff_of_index_two ix,Subgroup.inv_mem_iff]
        simp [a,no]
      have sym := (valid hs).1
      change matrix c i (j*z⁻¹*i) = _ ∧ matrix c j (j*z⁻¹*i) = _
      constructor
      · rw [at_one inv,show i⁻¹*(j*z⁻¹*i) = (i⁻¹*j)*(z⁻¹*j)*(i⁻¹*j)⁻¹ by group]
        rcases action (i⁻¹*j) _ good with g|g
        · rw [g,sym j z,at_one inv z j]
        · rw [g,mul_inv_rev,inv_inv,at_one inv j z]
      · rw [at_one inv,show j⁻¹*(j*z⁻¹*i)=z⁻¹*i by group,sym i z,at_one inv z i]
  · intro i
    have h := H.index_mul_card
    rw [ix,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
    have b := card_image_le (s := univ) (f := fun z : H => i*z.val)
    rw [card_univ] at b
    have p := Fintype.card_pos (α := G)
    unfold F
    rw [card_compl]
    omega

end General

end Book.PageParity
