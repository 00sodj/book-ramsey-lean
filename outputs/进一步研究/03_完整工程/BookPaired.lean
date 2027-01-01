import BookRamsey
import BookOrders
import BookBipGrid

/-! ## PairedWeight -/

/-!
# Doubling a set of paired coordinates in a symmetric weighing matrix

Each two by two submatrix of the input is required to have a single
nonzero entry, which is a sign. A Hadamard transform on both axes then
has only sign entries. This is an abstract form of the paired block
construction, with the split chosen independently of the matrix.
-/

namespace Book.Paired
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {w : ℤ} {C : X → X → ℤ} {D : Y → Y → ℤ}

structure Weight (w : ℤ) (C : X → X → ℤ) : Prop where
  symm : ∀ i j, C i j = C j i
  gram : ∀ i j, dot C i j = if i = j then w else 0

def blocks (C : X → X → ℤ) (D : Y → Y → ℤ) : X ⊕ Y → X ⊕ Y → ℤ
  | .inl i, .inl j => C i j
  | .inr i, .inr j => D i j
  | _, _ => 0

theorem Weight.blocks (c : Weight w C) (d : Weight w D) : Weight w (Paired.blocks C D) := by
  constructor
  · rintro (i|i) (j|j) <;> simp [Paired.blocks,c.symm,d.symm]
  · have a := c.gram
    have b := d.gram
    unfold dot at a b
    rintro (i|i) (j|j) <;> simp [dot,Fintype.sum_sum_type,Paired.blocks,a,b]

theorem Weight.relabel (c : Weight w C) (e : Y ≃ X) :
    Weight w (fun i j => C (e i) (e j)) := by
  refine ⟨fun _ _ => c.symm _ _,fun i j => ?_⟩
  refine (e.sum_comp (fun z => C (e i) z * C (e j) z)).trans ?_
  rw [← dot,c.gram]
  simp only [e.injective.eq_iff]

def h (i j : Bool) : ℤ := if i && j then -1 else 1

def transform (C : X × Bool → X × Bool → ℤ) (i j : X × Bool) : ℤ :=
  ∑ a : Bool, ∑ b : Bool, h i.2 a * C (i.1,a) (j.1,b) * h j.2 b

theorem two_sign (a b : Bool) :
    (∑ k : Bool, h k a * h k b) = if a=b then 2 else 0 := by
  cases a <;> cases b <;> simp [h]

variable {A : X × Bool → X × Bool → ℤ}

theorem Weight.symm_transform (c : Weight w A) (i j : X × Bool) :
    transform A i j = transform A j i := by
  unfold transform
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [c.symm (i.1,b)];ring

omit [Fintype X] [DecidableEq X] in
private theorem part_product (A : X × Bool → X × Bool → ℤ)
    (i j : X × Bool) (k : X) :
    (∑ t : Bool, transform A i (k,t) * transform A j (k,t)) =
      ∑ b : Bool, ∑ a : Bool, ∑ d : Bool,
        2*h i.2 a*h j.2 d*(A (i.1,a) (k,b)*A (j.1,d) (k,b)) := by
  simp only [transform,Fintype.sum_bool,show ∀ a, h false a = 1 from fun _ => rfl,
    show h true true = -1 from rfl,show h true false = 1 from rfl]
  ring

set_option maxHeartbeats 1300000 in
theorem Weight.products (c : Weight w A) (i j : X × Bool) :
    dot (transform A) i j = if i=j then 4*w else 0 := by
  rw [dot,Fintype.sum_prod_type]
  simp_rw [part_product]
  rw [← Fintype.sum_prod_type (f := fun k : X × Bool => ∑ a : Bool, ∑ d : Bool, 2*h i.2 a*h j.2 d*(A (i.1,a) k*A (j.1,d) k))]
  have exchange (f : Bool → Bool → ℤ) :
      (∑ a : Bool, ∑ d : Bool, f a d) = ∑ r : Bool × Bool, f r.1 r.2 :=
    (Fintype.sum_prod_type (fun r : Bool × Bool => f r.1 r.2)).symm
  simp_rw [exchange]
  rw [sum_comm]
  have cg := c.gram
  unfold dot at cg
  simp only [← mul_sum,cg]
  rw [Fintype.sum_prod_type]
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  by_cases e : i=j
  · subst j
    cases x <;> cases y <;> simp [h] <;> ring
  · simp [e]

theorem Weight.lift (c : Weight w A) (s : ∀ i j, Sign (transform A i j)) :
    Barrier.Hadamard (transform A) :=
  ⟨⟨c.symm_transform,s⟩,fun i j ne => (c.products i j).trans (ite_eq_right ne)⟩

end Book.Paired

/-! ## PairedMove -/

/-!
# A third symmetric weighing matrix from an involution of a Hadamard matrix
-/

namespace Book.Paired
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
  {K : X → X → ℤ} {σ τ : X → X}

def swap (σ : X → X) (i j : X) : ℤ := if σ i = j then 1 else 0

def middle (K : X → X → ℤ) (σ τ : X → X) : X ⊕ X → X ⊕ X → ℤ
  | .inl i, .inl j => swap σ i j
  | .inr i, .inr j => -swap τ i j
  | .inl i, .inr j => K i j
  | .inr i, .inl j => K j i

structure Compatible (K : X → X → ℤ) (σ τ : X → X) : Prop
    extends Design.Hadamard K where
  left : Function.Involutive σ
  right : Function.Involutive τ
  intertwine : ∀ x y, K (σ x) y = K x (τ y)

omit [Fintype X] in
theorem swap_symm (d : Function.Involutive σ) (i j : X) :
    swap σ i j = swap σ j i := by
  have h : σ i = j ↔ σ j = i := ⟨fun e => by subst j;exact d i,fun e => by subst i;exact d j⟩
  simp only [swap,h]

theorem swap_gram (d : Function.Involutive σ) (i j : X) :
    (∑ k, swap σ i k * swap σ j k) = if i=j then 1 else 0 := by
  simp [swap,d.injective.eq_iff,eq_comm]

theorem gram_full (h : Design.Hadamard K) (i j : X) :
    (∑ k, K i k * K j k) = if i=j then (Fintype.card X:ℤ) else 0 := by
  by_cases e : i=j
  · subst j
    have s (k : X) : K i k * K i k = 1 := by
      rcases h.sign i k with p|p <;> rw [p] <;> decide
    simp [s]
  · exact (h.ortho i j e).trans (ite_eq_right e).symm

theorem Compatible.weight (h : Compatible K σ τ) :
    Weight ((Fintype.card X:ℤ)+1) (middle K σ τ) := by
  have t : Design.Hadamard (fun i j => K j i) :=
    ⟨fun _ _ => h.sign _ _,Design.columns h.toHadamard⟩
  refine ⟨?_,?_⟩
  · rintro (i|i) (j|j)
    · exact swap_symm h.left i j
    · rfl
    · rfl
    · exact congrArg Neg.neg (swap_symm h.right i j)
  · rintro (i|i) (j|j)
    · simp only [dot,Fintype.sum_sum_type,middle,swap_gram h.left,gram_full h.toHadamard,
        Sum.inl.injEq]
      split <;> omega
    · simp [dot,Fintype.sum_sum_type,middle,swap,mul_ite,ite_mul,h.intertwine]
    · simp [dot,Fintype.sum_sum_type,middle,swap,mul_ite,ite_mul,h.intertwine]
    · simp only [dot,Fintype.sum_sum_type,middle,neg_mul_neg,swap_gram h.right,gram_full t,
        Sum.inr.injEq]
      split <;> omega

end Book.Paired

/-! ## PairedJoin -/

/-!
# A paired construction for symmetric Hadamard matrices

This describes the involution construction of K. Kumar as an assembly
of three smaller weighing matrices. It uses only sign, support and
orthogonality conditions; the two outer matrices need not come from
the same finite field.
https://github.com/vatskishan03/Hadamard/blob/main/symmetric/PERIODIC_GOLAY.md
-/

namespace Book.Paired

abbrev Extra (X : Type) := Bool ⊕ X
abbrev Place (X : Type) := X ⊕ Extra X
abbrev Parts (X : Type) := (Extra X ⊕ Extra X) ⊕ (X ⊕ X)

variable {X : Type}

def assign : Place X × Bool → Parts X
  | (.inl x,false) => .inl (.inl (.inr x))
  | (.inl x,true) => .inr (.inl x)
  | (.inr (.inl b),false) => .inl (.inl (.inl b))
  | (.inr (.inr x),false) => .inr (.inr x)
  | (.inr y,true) => .inl (.inr y)

def unassign : Parts X → Place X × Bool
  | .inl (.inl (.inr x)) => (.inl x,false)
  | .inr (.inl x) => (.inl x,true)
  | .inl (.inl (.inl b)) => (.inr (.inl b),false)
  | .inr (.inr x) => (.inr (.inr x),false)
  | .inl (.inr y) => (.inr y,true)

def rearrange (X : Type) : Place X × Bool ≃ Parts X where
  toFun := assign
  invFun := unassign
  left_inv := by rintro ⟨x | (a|x),b⟩ <;> cases b <;> rfl
  right_inv := by rintro (((b|x)|(a|y))|(i|j)) <;> rfl

variable [Fintype X] [DecidableEq X] {σ τ : X → X}
  {C V : Extra X → Extra X → ℤ} {K : X → X → ℤ}

def fixTwo (σ : X → X) : Extra X → Extra X
  | .inl b => .inl b
  | .inr x => .inr (σ x)

def swapTwo (τ : X → X) : Extra X → Extra X
  | .inl b => .inl (!b)
  | .inr x => .inr (τ x)

structure Outer (A : Extra X → Extra X → ℤ) (g : Extra X → Extra X) : Prop
    extends Weight ((Fintype.card X:ℤ)+1) A where
  zero : ∀ i, A i (g i) = 0
  signs : ∀ i j, g i ≠ j → Sign (A i j)

def assembly (C V : Extra X → Extra X → ℤ) (K : X → X → ℤ) (σ τ : X → X)
    (x y : Place X × Bool) : ℤ :=
  blocks (blocks C V) (middle K σ τ) (assign x) (assign y)

theorem assembly_weight (c : Outer C (fixTwo σ)) (v : Outer V (swapTwo τ))
    (k : Compatible K σ τ) :
    Weight ((Fintype.card X:ℤ)+1) (assembly C V K σ τ) :=
  ((c.toWeight.blocks v.toWeight).blocks k.weight).relabel (rearrange X)

private theorem hd (x : Bool) : Sign (h x true) := by cases x <;> unfold Sign <;> decide

private theorem sign3 {a b c : ℤ} (u : Sign a) (v : Sign b) (w : Sign c) :
    Sign (a*b*c) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    rcases w with rfl|rfl <;> unfold Sign <;> decide

private theorem sign2 {a b : ℤ} (u : Sign a) (v : Sign b) :
    Sign (a*b) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> unfold Sign <;> decide

set_option maxHeartbeats 1400000 in
theorem assembly_sign (c : Outer C (fixTwo σ)) (v : Outer V (swapTwo τ))
    (k : Compatible K σ τ) (i j : Place X × Bool) :
    Sign (transform (assembly C V K σ τ) i j) := by
  have F (x : Bool) : h x false = 1 := by cases x <;> rfl
  have a := c.zero
  have b := v.zero
  rcases i with ⟨x | (u|x),r⟩ <;> rcases j with ⟨y | (w|y),s⟩ <;>
    simp only [transform,Fintype.sum_bool,assembly,assign,blocks,middle,F,mul_zero,zero_mul,
      add_zero,zero_add,one_mul,mul_one]
  · by_cases e : σ x = y
    · subst y
      have z : C (.inr x) (.inr (σ x)) = 0 := a _
      simp only [z,swap,↓reduceIte,add_zero,mul_one]
      exact sign2 (hd _) (hd _)
    · simp only [swap,e,↓reduceIte,mul_zero,zero_mul,zero_add]
      exact c.signs _ _ (by simp [fixTwo,e])
  · exact c.signs _ _ (by simp [fixTwo])
  · exact sign2 (hd _) (k.sign _ _)
  · exact c.signs _ _ (by simp [fixTwo])
  · by_cases e : u=w
    · subst w
      rw [show C (.inl u) (.inl u) = 0 from a _,add_zero]
      exact sign3 (hd _) (v.signs _ _ (by cases u <;> simp [swapTwo])) (hd _)
    · have f : (!u)=w := by cases u <;> cases w <;> trivial
      subst w
      rw [show V (.inl u) (.inl (!u)) = 0 from b _,mul_zero,zero_mul,zero_add]
      exact c.signs _ _ (by simp [fixTwo])
  · exact sign3 (hd _) (v.signs _ _ (by simp [swapTwo])) (hd _)
  · exact sign2 (k.sign _ _) (hd _)
  · exact sign3 (hd _) (v.signs _ _ (by simp [swapTwo])) (hd _)
  · by_cases e : τ x = y
    · subst y
      have z : V (.inr x) (.inr (τ x)) = 0 := b _
      simp only [z,swap,↓reduceIte,mul_zero,zero_mul,zero_add]
      exact Or.inl rfl
    · simp only [swap,e,↓reduceIte,neg_zero,add_zero]
      exact sign3 (hd _) (v.signs _ _ (by simp [swapTwo,e])) (hd _)

theorem symmetric (c : Outer C (fixTwo σ)) (v : Outer V (swapTwo τ))
    (k : Compatible K σ τ) : Barrier.Hadamard (transform (assembly C V K σ τ)) :=
  (assembly_weight c v k).lift (assembly_sign c v k)

theorem order (c : Outer C (fixTwo σ)) (v : Outer V (swapTwo τ))
    (k : Compatible K σ τ) {q : ℕ} (size : Fintype.card X+1=q) :
    KTwo.Offset.Order q := by
  exact KTwo.Offset.Order.of_matrix (symmetric c v k)
    (by simp [Place,Extra]; omega)

end Book.Paired

/-! ## PairedPacked -/

/-!
# Packed certificates for the three smaller matrices

The outer matrices have one zero in each row. Store a sign at that
position and subtract its contribution at the two missing coordinates.
-/

namespace Book.Paired.Packed
open BipGrid Finset

variable {n m : ℕ}

def flat (w : Fin n → ℕ) (i j : Fin n) := value (w i) j.val

theorem had {w : Fin n → ℕ} (h : Mask n m)
    (ort : ∀ i j, i ≠ j → gram n m (w i) (w j) = 0) : Design.Hadamard (flat w) :=
  ⟨fun _ _ => values _ _,fun i j e => (products h _ _).trans (ort i j e)⟩

def label : Extra (Fin n) → Fin (n+2)
  | .inl false => ⟨0,by omega⟩
  | .inl true => ⟨1,by omega⟩
  | .inr i => ⟨i.val+2,by omega⟩

noncomputable def numbering (n : ℕ) : Extra (Fin n) ≃ Fin (n+2) :=
  Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨?_,by simp [Extra];omega⟩
    rintro ((_|_)|i) ((_|_)|j) e <;> simp [label,Fin.ext_iff] at *; omega))

abbrev blank (w : Extra (Fin n) → ℕ) (i j : Extra (Fin n)) :=
  value (w i) (label j).val

def punch (w : Extra (Fin n) → ℕ) (g : Extra (Fin n) → Extra (Fin n))
    (i j : Extra (Fin n)) : ℤ :=
  if g i = j then 0 else blank w i j

abbrev Test (w : Extra (Fin n) → ℕ) (m : ℕ) (g : Extra (Fin n) → Extra (Fin n))
    (i j : Extra (Fin n)) : Prop :=
  punch w g i j = punch w g j i ∧
    (i ≠ j → gram (n+2) m (w i) (w j) =
      blank w i (g i) * blank w j (g i) + blank w i (g j) * blank w j (g j))

theorem outer {w : Extra (Fin n) → ℕ} {g : Extra (Fin n) → Extra (Fin n)}
    (h : Mask (n+2) m) (p : Function.Involutive g)
    (check : ∀ i j, Test w m g i j) : Outer (punch w g) g := by
  refine ⟨⟨fun i j => (check i j).1,?_⟩,fun i => ?_,?_⟩
  · intro i j
    by_cases e : i=j
    · subst j
      have z (t) : punch w g i t * punch w g i t = 1 - if g i = t then 1 else 0 := by
        by_cases r : g i=t
        · simp [punch,r]
        simp only [punch,r,↓reduceIte,sub_zero]
        rcases values (w i) (label t).val with a|a <;> unfold blank <;> rw [a] <;> decide
      rw [dot]
      simp only [z,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq,
        mem_univ,↓reduceIte]
      simp [Extra]
      ring
    · have z (t) :
          punch w g i t * punch w g j t = blank w i t * blank w j t -
          (if g i=t then blank w i t * blank w j t else 0) -
          (if g j=t then blank w i t * blank w j t else 0) := by
        by_cases a : g i=t
        · subst t
          simp [punch,p.injective.ne (Ne.symm e)]
        by_cases b : g j=t
        · simp [punch,a,b]
        simp [punch,a,b]
      have f : (∑ t, blank w i t * blank w j t) = gram (n+2) m (w i) (w j) :=
        ((numbering n).sum_comp
          (fun t => value (w i) t.val * value (w j) t.val)).trans (products h _ _)
      rw [dot,ite_eq_right e]
      simp only [z,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,f,(check i j).2 e]
      ring
  · simp [punch]
  · intro i j ne
    rw [punch,ite_eq_right ne]
    exact values _ _

theorem compatible {w : Fin n → ℕ} {g : Fin n → Fin n} (h : Mask n m)
    (p : Function.Involutive g)
    (ort : ∀ i j, i ≠ j → gram n m (w i) (w j) = 0)
    (sw : ∀ i j : Fin n, bit (w (g i)) j.val = bit (w i) (g j).val) :
    Compatible (flat w) g g := by
  refine ⟨had h ort,p,p,?_⟩
  intro i j
  simp only [flat,value,sw]

theorem fix_inv {g : Fin n → Fin n} (p : Function.Involutive g) :
    Function.Involutive (fixTwo g) := by
  rintro (b|i)
  · rfl
  · simp [fixTwo,p i]

theorem swap_inv {g : Fin n → Fin n} (p : Function.Involutive g) :
    Function.Involutive (swapTwo g) := by
  rintro (b|i)
  · simp [swapTwo]
  · simp [swapTwo,p i]

end Book.Paired.Packed
