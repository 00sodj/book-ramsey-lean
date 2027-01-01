import BookRamsey
import BookSaturation
import BookSymmetry

/-! ## EvenPolarity -/

/-!
# A polarity forced by a Hadamard design between two layers

Assume there are two parts of size q = 2n - 1. In each part the internal
degree is constant, with no equality assumed between the parts. Let the
cross block B have row sums -1 and distinct-row inner products -1.
We only require the book bounds on edges joining the two parts.

For q ≥ 12 these hypotheses force the cross deficits to be a matching.
That matching identifies the two parts so that B is symmetric with
positive diagonal. Its border is a symmetric Hadamard matrix whose
trace is its order. In particular 2n is a square.
-/
namespace Book.EvenPolarity
open Finset

variable {X : Type} [Fintype X]
variable {P Q B : X → X → ℤ} {a c : ℤ}

/-- The cross signs form the core of a normalized Hadamard matrix. -/
structure Core (B : X → X → ℤ) : Prop where
  sign : ∀ i j, Sign (B i j)
  rows : ∀ i, (∑ j, B i j) = -1
  gram : ∀ i j, i ≠ j → (∑ t, B i t * B j t) = -1

/-- Assumptions on the signed adjacency matrix in one part. -/
structure Level (P : X → X → ℤ) (a : ℤ) : Prop where
  symm : ∀ i j, P i j = P j i
  zero : ∀ i, P i i = 0
  rows : ∀ i, (∑ j, P i j) = a

def rev (B : X → X → ℤ) (i j : X) := B j i

def border (B : X → X → ℤ) : Option X → Option X → ℤ
  | some i, some j => B i j
  | _, _ => 1

theorem Core.bordered (b : Core B) : Design.Hadamard (border B) where
  sign := by
    intro i j
    cases i <;> cases j <;> simp only [border]
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact b.sign _ _
  ortho := by
    intro i j ne
    unfold dot
    rw [Fintype.sum_option]
    cases i <;> cases j <;> simp only [border, one_mul, mul_one]
    · contradiction
    · rw [b.rows]; decide
    · rw [b.rows]; decide
    · rw [b.gram _ _ (fun e => ne (congrArg some e))]; decide

theorem Core.flip (b : Core B) : Core (rev B) where
  sign := fun i j => b.sign j i
  rows := by
    intro i
    have e := Design.columns b.bordered none (some i) (by simp)
    rw [Fintype.sum_option] at e
    simp only [border,one_mul] at e
    unfold rev
    omega
  gram := by
    intro i j ne
    have e := Design.columns b.bordered (some i) (some j) (by simpa using ne)
    rw [Fintype.sum_option] at e
    simp only [border,one_mul] at e
    unfold rev
    omega

def gap (P B Q : X → X → ℤ) (d : ℤ) (i j : X) :=
    (∑ k, P i k * B k j) + (∑ k, Q j k * B i k) + d * B i j

private theorem horizontal (p : Level P a) (b : Core B) (r : Level Q c) (i : X) (d : ℤ) :
    (∑ j, gap P B Q d i j) = -a-c-d := by
  have first : (∑ j, ∑ k, P i k * B k j) = -a := by
    rw [sum_comm]
    simp [← mul_sum,b.rows,p.rows]
  have second : (∑ j, ∑ k, Q j k * B i k) = -c := by
    rw [sum_comm]
    have u (k : X) : (∑ j, Q j k) = c := by
      simp_rw [r.symm _ k]
      exact r.rows _
    simp [← sum_mul,u,← mul_sum,b.rows]
  simp only [gap,sum_add_distrib,first,second,← mul_sum,b.rows]
  ring

private theorem vertical (p : Level P a) (b : Core B) (r : Level Q c) (j : X) (d : ℤ) :
    (∑ i, gap P B Q d i j) = -a-c-d := by
  have e (i : X) : gap P B Q d i j = gap Q (rev B) P d j i := by
    unfold gap rev
    rw [add_comm (∑ k, P i k * B k j)]
  simp_rw [e]
  rw [horizontal r b.flip p]
  ring

private theorem weight (p : Level P a) (b : Core B) (i : X) :
    (∑ j, (∑ k, P i k * B k j) * B i j) = -a := by
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  have v (k : X) : (∑ j, P i k * (B k j * B i j)) = -P i k := by
    by_cases e : k=i
    · subst k
      simp [p.zero]
    rw [← mul_sum,b.gram _ _ e,mul_neg_one]
  simp [v,p.rows]

private theorem weighted (p : Level P a) (b : Core B) (r : Level Q c) (d : ℤ) :
    (∑ i, ∑ j, gap P B Q d i j * B i j) =
      (Fintype.card X : ℤ) * (Fintype.card X * d - a - c) := by
  have s (i j : X) : d * B i j * B i j = d := by
    rcases b.sign i j with e|e <;> rw [e] <;> ring
  have e : (∑ i, ∑ j, (∑ k, Q j k * B i k) * B i j) =
      (Fintype.card X : ℤ) * -c := by
    rw [sum_comm]
    have f (j : X) : (∑ i, (∑ k, Q j k * B i k) * B i j) = -c := weight r b.flip j
    simp [f]
  simp only [gap,add_mul,sum_add_distrib,s,weight p b,e,sum_const,card_univ,nsmul_eq_mul]
  ring

/-- Multiplying the cross deficit by the design signs determines the
sum of the two internal signed degrees. -/
theorem force_sum (size : 12 ≤ Fintype.card X) (p : Level P a) (b : Core B)
    (r : Level Q c) (bound : ∀ i j, gap P B Q (a+c-4) i j ≤ 0) :
    a+c = 4 := by
  let d := a+c-4
  let z : ℤ := Fintype.card X
  have nz : 12 ≤ z := by unfold z; exact_mod_cast size
  have s : (∑ i, ∑ j, gap P B Q d i j) = z * (-a-c-d) := by
    simp only [horizontal p b r,sum_const,card_univ,nsmul_eq_mul,z]
  have lo : (∑ i, ∑ j, gap P B Q d i j) ≤ ∑ i, ∑ j, gap P B Q d i j * B i j := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h : gap P B Q d i j ≤ 0 := bound i j
    rcases b.sign i j with e|e <;> rw [e] <;> omega
  have hi : (∑ i, ∑ j, gap P B Q d i j * B i j) ≤ -(∑ i, ∑ j, gap P B Q d i j) := by
    simp only [← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h : gap P B Q d i j ≤ 0 := bound i j
    rcases b.sign i j with e|e <;> rw [e] <;> omega
  rw [s, weighted p b r] at lo hi
  have pos : 0 < z := by omega
  have l : -a-c-d ≤ z*d-a-c := (mul_le_mul_iff_right₀ pos).mp lo
  rw [← mul_neg] at hi
  have u : z*d-a-c ≤ -(-a-c-d) := (mul_le_mul_iff_right₀ pos).mp hi
  unfold d at l u
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · nlinarith
  · have k : 1 ≤ a+c-4 := by omega
    nlinarith [mul_le_mul_of_nonneg_right nz (by omega : 0 ≤ a+c-4)]

private theorem choose_one [DecidableEq X] (f : X → ℤ) (s : ∑ i, f i = -4)
    (ok : ∀ i, f i = 0 ∨ f i ≤ -4) :
    ∃ j : X, ∀ i, f i = if i=j then -4 else 0 := by
  have ne : ∃ j, f j ≠ 0 := by
    by_contra! z
    simp [z] at s
  obtain ⟨j,hj⟩ := ne
  have atj := (ok j).resolve_left hj
  let g (i : X) : ℤ := f i - if i=j then -4 else 0
  have h (i : X) : g i ≤ 0 := by
    unfold g
    by_cases e : i=j
    · subst i
      simp only [↓reduceIte]
      omega
    rw [ite_eq_right e]
    have t := ok i
    omega
  have t : ∑ i, g i = 0 := by simp [g,sum_sub_distrib,s]
  refine ⟨j, fun i => ?_⟩
  have h1 : (∑ k ∈ univ.erase i, g k) ≤ 0 := sum_nonpos fun k _ => h k
  rw [sum_erase_eq_sub (mem_univ i),t] at h1
  have h2 := h i
  exact sub_eq_zero.mp (show g i = 0 from by omega)

set_option maxHeartbeats 500000 in
theorem matching [DecidableEq X] (p : Level P a) (b : Core B) (r : Level Q c)
    (ac : a+c = 4) (ok : ∀ i j, gap P B Q 0 i j = 0 ∨ gap P B Q 0 i j ≤ -4) :
    ∃ e : X ≃ X, ∀ i j, gap P B Q 0 i j = if j=e i then -4 else 0 := by
  have rows (i : X) : (∑ j, gap P B Q 0 i j) = -4 := by
    rw [horizontal p b r]; omega
  have cols (j : X) : (∑ i, gap P B Q 0 i j) = -4 := by
    rw [vertical p b r]; omega
  choose f hf using fun i => choose_one (gap P B Q 0 i) (rows i) (ok i)
  choose g hg using fun j => choose_one (fun i => gap P B Q 0 i j) (cols j) (fun i => ok i j)
  have l (i : X) : g (f i) = i := by
    have z := hf i (f i)
    rw [hg,ite_eq_left rfl] at z
    split at z
    · exact (by assumption : i = g (f i)).symm
    · contradiction
  have u (j : X) : f (g j) = j := by
    have z := hg j (g j)
    rw [hf,ite_eq_left rfl] at z
    split at z
    · exact (by assumption : j = f (g j)).symm
    · contradiction
  exact ⟨⟨f,g,l,u⟩,hf⟩

private theorem commute (p : Level P a) (b : Core B) (r : Level Q c) (i j : X) :
    (∑ k, gap P B Q 0 i k * B j k) = ∑ k, gap P B Q 0 j k * B i k := by
  classical
  have fst (x y : X) :
      (∑ k, (∑ t, P x t * B t k) * B y k) =
        P x y * (Fintype.card X + 1 : ℤ) - a := by
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    have term (t : X) : (∑ k, P x t * (B t k * B y k)) =
        (if t=y then P x y * (Fintype.card X + 1 : ℤ) else 0) - P x t := by
      by_cases e : t=y
      · subst t
        have sq (k : X) : B y k * B y k = 1 := by
          rcases b.sign y k with z|z <;> rw [z] <;> decide
        simp [sq]; ring
      rw [← mul_sum,b.gram _ _ e,ite_eq_right e]
      ring
    simp [term,sum_sub_distrib,p.rows]
  have snd :
      (∑ k, (∑ t, Q k t * B i t) * B j k) = ∑ k, (∑ t, Q k t * B j t) * B i k := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro t _
    rw [r.symm t k]
    ring
  simp only [gap,zero_mul,add_zero,add_mul,sum_add_distrib,fst,snd,p.symm j i]

theorem polarity [DecidableEq X] (p : Level P a) (b : Core B) (r : Level Q c)
    (ac : a+c = 4) (e : X ≃ X)
    (rule : ∀ i j, gap P B Q 0 i j = if j=e i then -4 else 0) :
    (∀ i j, B i (e j) = B j (e i)) ∧ ∀ i, B i (e i) = 1 := by
  constructor
  · intro i j
    have t := commute p b r i j
    simp [rule,ite_mul] at t
    omega
  · have t := weighted p b r 0
    simp only [rule,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,← mul_sum,mul_zero] at t
    have h : (∑ i, B i (e i)) = Fintype.card X := by
      rw [show 0-a-c = -4 by omega] at t
      omega
    let f (i : X) := 1 - B i (e i)
    have u : ∑ i, f i = 0 := by simp [f,sum_sub_distrib,h]
    intro i
    have z (k : X) : 0 ≤ f k := by
      unfold f
      rcases b.sign k (e k) with w|w <;> omega
    have v : 0 ≤ ∑ k ∈ univ.erase i, f k := sum_nonneg fun k _ => z k
    rw [sum_erase_eq_sub (mem_univ i),u] at v
    have y := z i
    unfold f at v y
    omega

theorem square (size : 12 ≤ Fintype.card X) (p : Level P a) (b : Core B)
    (r : Level Q c) (ok : ∀ i j, gap P B Q (a+c-4) i j = 0 ∨
        gap P B Q (a+c-4) i j ≤ -4) :
    ∃ t : ℤ, t^2 = Fintype.card X + 1 := by
  classical
  have ac := force_sum size p b r (by intro i j; rcases ok i j with v|v <;> omega)
  rw [ac,show (4:ℤ)-4=0 by decide] at ok
  obtain ⟨e,he⟩ := matching p b r ac ok
  obtain ⟨sym,dg⟩ := polarity p b r ac e he
  let C (i j : X) := B i (e j)
  have ch : Core C := by
    constructor
    · exact fun i j => b.sign _ _
    · intro i
      exact (e.sum_comp (B i)).trans (b.rows i)
    · intro i j ne
      exact (e.sum_comp (fun k => B i k * B j k)).trans (b.gram i j ne)
  have h : Barrier.Hadamard (border C) := by
    refine ⟨⟨?_,ch.bordered.sign⟩, ch.bordered.ortho⟩
    intro i j
    cases i <;> cases j <;> simp only [border]
    exact sym _ _
  have ds : MarkedHadamard.trace (border C) = Fintype.card X + 1 := by
    unfold MarkedHadamard.trace
    rw [Fintype.sum_option]
    simp [border,C,dg,add_comm]
  obtain ⟨k,hk⟩ := MarkedHadamard.trace_square h (by simp)
  rw [ds,Fintype.card_option] at hk
  push_cast at hk
  refine ⟨2*(k:ℤ)-(Fintype.card X+1),?_⟩
  apply mul_left_cancel₀ (show (Fintype.card X : ℤ)+1 ≠ 0 by omega)
  rw [← hk,pow_two]

variable {K : Bool × X → Bool × X → ℤ} {n : ℕ}

/-- Two internal signed degrees and a cross block of signed row sum -1.
Only the correlation of rows of that block is assumed. -/
structure Layers (K : Bool × X → Bool × X → ℤ) (a c : ℤ) : Prop where
  valid : Valid K
  diag : ∀ i, K i i = 0
  left : ∀ x, (∑ y, K (false,x) (false,y)) = a
  right : ∀ x, (∑ y, K (true,x) (true,y)) = c
  external : ∀ x, (∑ y, K (false,x) (true,y)) = -1
  design : ∀ x y, x ≠ y →
    (∑ z, K (false,x) (true,z) * K (false,y) (true,z)) = -1

variable [DecidableEq X]

def Bounds (K : Bool × X → Bool × X → ℤ) (n : ℕ) : Prop :=
  ∀ x y, (pages K (K (false,x) (true,y)) (false,x) (true,y)).card +
    (if K (false,x) (true,y) = 1 then 1 else 2) ≤ n

/-- A square condition obtained from just the cross-edge page bounds. -/
theorem Layers.necessary (h : Layers K a c) (size : Fintype.card X + 1 = 2*n)
    (large : 7 ≤ n) (free : Bounds K n) : ∃ t : ℤ, t^2 = 2*(n:ℤ) := by
  let P (i j : X) := K (false,i) (false,j)
  let Q (i j : X) := K (true,i) (true,j)
  let B (i j : X) := K (false,i) (true,j)
  have p : Level P a := ⟨fun i j => h.valid.1 _ _,fun i => h.diag _,h.left⟩
  have r : Level Q c := ⟨fun i j => h.valid.1 _ _,fun i => h.diag _,h.right⟩
  have b : Core B := ⟨fun i j => h.valid.2 _ _ (by simp),h.external,h.design⟩
  have left (i : X) : row K (false,i) = a-1 := by
    unfold row
    rw [Fintype.sum_prod_type,Fintype.sum_bool,h.external,h.left]
    omega
  have right (j : X) : row K (true,j) = c-1 := by
    have v (i : X) : K (true,j) (false,i) = rev B j i := h.valid.1 _ _
    unfold row
    rw [Fintype.sum_prod_type,Fintype.sum_bool,h.right]
    simp_rw [v,b.flip.rows]
    omega
  have eq (i j : X) : gap P B Q (a+c-4) i j =
      dot K (false,i) (true,j) + (a+c-4) * K (false,i) (true,j) := by
    unfold dot
    rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm (∑ z, K (false,i) (true,z) * _)]
    unfold gap
    congr 2
    · exact sum_congr rfl fun z _ => by rw [h.valid.1 (true,j) (false,z)]
    · exact sum_congr rfl fun z _ => mul_comm _ _
  have ok (i j : X) : gap P B Q (a+c-4) i j = 0 ∨ gap P B Q (a+c-4) i j ≤ -4 := by
    have ne : (false,i) ≠ (true,j) := by simp
    have t := four_pages h.valid ne (rfl : K (false,i) (true,j) = _)
    have u := free i j
    rw [Fintype.card_prod,Fintype.card_bool,left,right,h.diag,h.diag] at t
    rw [eq]
    rcases h.valid.2 _ _ ne with v|v <;> rw [v] at t u ⊢ <;> norm_num at t u ⊢ <;> omega
  obtain ⟨t,ht⟩ := square (by omega) p b r ok
  exact ⟨t,by omega⟩

/-- Between n = 51 and 97 inclusive, only n = 72 can pass this test. -/
theorem Layers.interval (h : Layers K a c) (size : Fintype.card X + 1 = 2*n)
    (lo : 51 ≤ n) (hi : n ≤ 97) (free : Bounds K n) : n = 72 := by
  obtain ⟨t,ht⟩ := h.necessary size (by omega) free
  have z : -13 ≤ t ∧ t ≤ 13 := by
    constructor
    · by_contra! e
      have k : t ≤ -14 := by omega
      nlinarith
    · by_contra! e
      have k : 14 ≤ t := by omega
      nlinarith
  have d : t ≤ -11 ∨ 11 ≤ t := by
    by_contra! e
    have k : -10 ≤ t ∧ t ≤ 10 := by omega
    nlinarith
  have cases : t = -13 ∨ t = -12 ∨ t = -11 ∨ t = 11 ∨ t = 12 ∨ t = 13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at ht <;> omega

/-- Any such design on two parts of size 127 has an offending spine
with endpoints in different parts. -/
theorem Layers.at_64 (h : Layers K a c) (size : Fintype.card X = 127) :
    ∃ x y, 64 < (pages K (K (false,x) (true,y)) (false,x) (true,y)).card +
      (if K (false,x) (true,y) = 1 then 1 else 2) := by
  by_contra! alt
  have v := h.interval (n := 64) (by omega) (by decide) (by decide) alt
  contradiction

theorem Layers.no_avoid (h : Layers K a c) (size : Fintype.card X + 1 = 2*n)
    (lo : 51 ≤ n) (hi : n ≤ 97) (except : n ≠ 72) : ¬Bifold.Avoid K n := by
  intro bad
  exact except (h.interval size lo hi fun i j => bad (false,i) (true,j) (by simp))

end Book.EvenPolarity

/-! ## EvenCut -/

/-!
# A restriction on every equal split of a regular witness

For n even and 2n nonsquare, split a regular witness for adjacent books
arbitrarily into two equally sized parts. There must be two vertices on
one side whose colours to at least n vertices on the other side agree.
No uniformity assumption is made about either side of this cut.
-/

namespace Book.EvenPolarity
open Finset

variable {X : Type} [Fintype X] {B : X → X → ℤ}

private theorem constant_of_sum (f : X → ℤ) (z : ℤ)
    (h : ∀ i, f i ≤ z) (q : ∑ i, f i = Fintype.card X * z) (i : X) : f i = z := by
  classical
  have d := sum_le_sum (s := univ.erase i) (fun j _ => h j)
  rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),q] at d
  simp only [sum_const,card_univ,nsmul_eq_mul] at d
  exact le_antisymm (h i) (by omega)

private theorem signs_odd (q : Fintype.card X % 2 = 1)
    (f : X → ℤ) (sign : ∀ i, Sign (f i)) : (∑ i, f i) % 2 = 1 := by
  let g i := f i / 2
  have part (i : X) : f i = 2 * g i + 1 := by
    unfold g
    rcases sign i with v|v <;> omega
  have v : (∑ i, f i) = 2 * (∑ i, g i) + Fintype.card X := by
    rw [sum_congr rfl (fun i _ => part i),sum_add_distrib,← mul_sum]
    simp
  omega

private theorem sharp (q : Fintype.card X % 2 = 1) (sg : ∀ i j, Sign (B i j))
    (gr : ∀ i j, i ≠ j → dot B i j ≤ -1) :
    (∀ i j, i ≠ j → dot B i j = -1) ∧ ∀ j, Sign (∑ i, B i j) := by
  classical
  let m : ℤ := Fintype.card X
  let f (i j : X) := dot B i j - if i=j then m + 1 else 0
  have upper (i j : X) : f i j ≤ -1 := by
    unfold f
    by_cases t : i = j
    · subst j
      have sq (z : X) : B i z * B i z = 1 := by
        rcases sg i z with v|v <;> rw [v] <;> decide
      simp [dot,sq,m]
    rw [ite_eq_right t,sub_zero]
    exact gr i j t
  have top (i : X) : (∑ j, f i j) ≤ m * -1 := by
    simpa [m] using sum_le_sum (s := univ) (fun j _ => upper i j)
  have scale : (∑ i, ∑ j, dot B i j) = ∑ z, (∑ i, B i z)^2 := by
    unfold dot
    simp_rw [sum_comm (f := fun j z => B _ z * B j z)]
    rw [sum_comm]
    simp only [← mul_sum,← sum_mul,pow_two]
  have bottom (z : X) : 1 ≤ (∑ i, B i z)^2 := by
    have a := signs_odd q (fun i => B i z) fun i => sg i z
    rcases (show (∑ i, B i z) ≤ -1 ∨ 1 ≤ (∑ i, B i z) by omega) with v|v <;> nlinarith
  have lo : m ≤ ∑ z, (∑ i, B i z)^2 := by
    simpa [m] using sum_le_sum (s := univ) (fun z _ => bottom z)
  have hi : (∑ i, ∑ j, f i j) ≤ m * (m * -1) := by
    simpa [m] using sum_le_sum (s := univ) (fun i _ => top i)
  have tot : (∑ i, ∑ j, f i j) = (∑ z, (∑ i, B i z)^2) - m*(m+1) := by
    simp only [f,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,scale,
      sum_const,card_univ,nsmul_eq_mul,m]
  have full : (∑ i, ∑ j, f i j) = m * (m * -1) := by linarith
  constructor
  · intro i j ne
    have s := constant_of_sum (fun i => ∑ j, f i j) _ top full i
    have t := constant_of_sum (f i) _ (upper i) s j
    simpa [f,ne] using t
  intro j
  have s : (∑ z, -(∑ i, B i z)^2) = m * -1 := by
    rw [sum_neg_distrib]
    linarith
  have k := constant_of_sum (fun z => -(∑ i, B i z)^2) (-1)
    (fun z => by have := bottom z; omega) s j
  have w : (∑ i, B i j)^2 = 1 := by omega
  exact Or.symm (sq_eq_one_iff.mp w)

private theorem across (rows : ∀ i j, i ≠ j → dot B i j = -1)
    (cols : ∀ i j, i ≠ j → dot (rev B) i j = -1)
    (sg : ∀ i j, Sign (B i j)) (i j : X) :
    (∑ t, B i t) = ∑ t, B t j := by
  classical
  have gram {A : X → X → ℤ} (s : ∀ x y, Sign (A x y))
      (g : ∀ x y, x ≠ y → dot A x y = -1) (x y : X) :
      dot A x y = (if x=y then (Fintype.card X:ℤ)+1 else 0)-1 := by
    by_cases h : x=y
    · subst y
      have v (k : X) : A x k * A x k = 1 := by
        rcases s x k with z|z <;> rw [z] <;> decide
      simp [dot,v]
    simp [h,g x y h]
  have mul : (∑ k, dot B i k * B k j) = ∑ l, B i l * dot (rev B) l j := by
    simp only [dot,rev,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [gram sg rows,gram (A := rev B) (fun x y => sg y x) cols,sub_mul,mul_sub,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,sum_sub_distrib,
    sum_ite_eq,sum_ite_eq',mem_univ,↓reduceIte] at mul
  linarith

/-- Negative inner products for all distinct pairs of rows and columns
force one common signed sum and tight inner products. -/
theorem cut_balanced (q : Fintype.card X % 2 = 1) (sg : ∀ i j, Sign (B i j))
    (gr : ∀ i j, i ≠ j → dot B i j ≤ -1)
    (gc : ∀ i j, i ≠ j → dot (rev B) i j ≤ -1) :
    ∃ b : ℤ, Sign b ∧ (∀ i, (∑ j, B i j) = b) ∧ (∀ j, (∑ i, B i j) = b) ∧
      ∀ i j, i ≠ j → dot B i j = -1 := by
  obtain ⟨r,v⟩ := sharp q sg gr
  have c := (sharp (B := rev B) q (fun x y => sg y x) gc).1
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  refine ⟨_,v x,fun i => across r c sg i x,fun j => ?_,r⟩
  exact (across r c sg x j).symm.trans (across r c sg x x)

variable {K : Bool × X → Bool × X → ℤ} {n : ℕ}

/-- Number of vertices on the other side to which two vertices
give the same colour. -/
def agreeing (K : Bool × X → Bool × X → ℤ) (i : Bool) (x y : X) : ℕ :=
  (univ.filter fun t => K (i,x) (!i,t) = K (i,y) (!i,t)).card

private theorem negative (h : Valid K) (size : Fintype.card X + 1 = 2*n)
    (i : Bool) (x y : X) (low : agreeing K i x y < n) :
    (∑ z, K (i,x) (!i,z) * K (i,y) (!i,z)) ≤ -1 := by
  have s (v z : X) := h.2 (i,v) (!i,z) (by cases i <;> simp)
  have e (z : X) : K (i,x) (!i,z) * K (i,y) (!i,z) =
      2 * (if K (i,x) (!i,z) = K (i,y) (!i,z) then 1 else 0) - 1 := by
    rcases s x z with a|a <;> rcases s y z with b|b <;> rw [a,b] <;> decide
  have f : (∑ z, K (i,x) (!i,z) * K (i,y) (!i,z)) =
      2 * (agreeing K i x y : ℤ) - Fintype.card X := by
    simp_rw [e,sum_sub_distrib,← mul_sum]
    simp [agreeing]
  omega

/-- For even n, failure of the agreement bound across an equal cut
of a regular witness forces a negative-sum Hadamard design. -/
theorem cut_layers (h : Saturation.Regular K n) (ev : n%2 = 0)
    (bad : ∀ i x y, x ≠ y → agreeing K i x y < n) : Layers K 2 2 := by
  have size : Fintype.card X + 1 = 2*n := by
    have z := h.size
    rw [Fintype.card_prod,Fintype.card_bool] at z
    omega
  let B (i j : X) := K (false,i) (true,j)
  have gr (x y : X) (ne : x ≠ y) : dot B x y ≤ -1 :=
    negative h.valid size false x y (bad false x y ne)
  have gc (x y : X) (ne : x ≠ y) : dot (rev B) x y ≤ -1 := by
    have z (t v : X) : K (true,v) (false,t) = B t v := h.valid.1 _ _
    have k := negative h.valid size true x y (bad true x y ne)
    simp only [Bool.not_true,z] at k
    exact k
  have sg (x y : X) : Sign (B x y) := h.valid.2 _ _ (by simp)
  obtain ⟨b,sb,cr,cc,gg⟩ := cut_balanced (by omega) sg gr gc
  have cr' (x : X) : (∑ z, K (false,x) (true,z)) = b := cr x
  have cc' (x : X) : (∑ z, K (true,x) (false,z)) = b := by
    simp_rw [h.valid.1 (true,x) (false,_)]
    exact cc x
  have left (x : X) : (∑ z, K (false,x) (false,z)) = 1-b := by
    have u := h.rows (false,x)
    unfold row at u
    rw [Fintype.sum_prod_type,Fintype.sum_bool,cr'] at u
    omega
  have right (x : X) : (∑ z, K (true,x) (true,z)) = 1-b := by
    have u := h.rows (true,x)
    unfold row at u
    rw [Fintype.sum_prod_type,Fintype.sum_bool,cc'] at u
    omega
  have u : Bifold.Uniform K (1-b) b := by
    refine ⟨h.valid,h.diag,?_⟩
    intro i x j
    cases i <;> cases j
    · exact left x
    · exact cr' x
    · exact cc' x
    · exact right x
  classical
  have w := u.internal_mod_four size
  have eq : b = -1 := by unfold Sign at sb; omega
  subst b
  exact ⟨h.valid,h.diag,left,right,cr',gg⟩

private theorem bounds_of_regular [DecidableEq X] (h : Saturation.Regular K n) :
    Bounds K n := by
  intro i j
  have ne : (false,i) ≠ (true,j) := by simp
  have u := h.page_equation _ _ ne
  have v := h.off _ _ ne
  split <;> split at u <;> omega

theorem regular_cut (h : Saturation.Regular K n) (ev : n%2 = 0)
    (large : 7 ≤ n) (ns : ∀ r : ℤ, r^2 ≠ 2*(n:ℤ)) :
    ∃ i x y, x ≠ y ∧ n ≤ agreeing K i x y := by
  classical
  by_contra! bad
  have size : Fintype.card X + 1 = 2*n := by
    have z := h.size
    rw [Fintype.card_prod,Fintype.card_bool] at z
    omega
  obtain ⟨t,ht⟩ := (cut_layers h ev bad).necessary size large (bounds_of_regular h)
  exact ns t ht

theorem regular_cut_64 (h : Saturation.Regular K 64) :
    ∃ i x y, x ≠ y ∧ 64 ≤ agreeing K i x y := by
  classical
  by_contra! bad
  have size : Fintype.card X + 1 = 2*64 := by
    have z := h.size
    rw [Fintype.card_prod,Fintype.card_bool] at z
    omega
  have v := (cut_layers h (by decide) bad).interval size (by decide) (by decide)
    (bounds_of_regular h)
  contradiction

end Book.EvenPolarity
