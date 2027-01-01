import BookRamsey
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Set

/-! ## RowDefect -/

/-!
# Row sums in an almost orthogonal book colouring

For a prospective witness on N = 4n-2 points put d = K1 - 1.
The unweighted and signed row totals of the page inequalities,
combined with the evenness of d, force d = 0 if the diagonal of
K cubed and the operator norm of K are both sufficiently small.
All the estimates use integral quadratic forms.
-/

namespace Book.RowDefect
open Finset

variable {T : Type} [Fintype T] {K : T → T → ℤ} {n : ℕ}

def dev (K : T → T → ℤ) (i : T) := row K i - 1

def act (K : T → T → ℤ) (f : T → ℤ) (i : T) := ∑ j, K i j * f j

def cube (K : T → T → ℤ) (i : T) := ∑ j, K i j * dot K i j

def Tight (K : T → T → ℤ) : Prop :=
  ∀ i j, i ≠ j → dot K i j + K i j * (dev K i + dev K j) ≤ 0

theorem of_avoid (v : Valid K) (hz : ∀ i, K i i = 0)
    (sz : Fintype.card T + 2 = 4*n) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → K i j = val (c i j))
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) : Tight K := by
  classical
  intro i j ne
  have p := four_pages v ne (rfl : K i j = K i j)
  rw [hz,hz] at p
  unfold dev
  rcases v.2 i j ne with z|z
  · have w : (pages K (-1) i j).card < n-1 := by
      by_contra! b
      exact red ((contains_iff col false (n-1)).mpr ⟨i,j,ne,z,b⟩)
    rw [z] at p ⊢
    omega
  have w : (pages K 1 i j).card < n := by
    by_contra! b
    exact blue ((contains_iff col true n).mpr ⟨i,j,ne,z,b⟩)
  rw [z] at p ⊢
  omega

theorem gram_sum (v : Valid K) (i : T) :
    (∑ j, dot K i j) = row K i + act K (dev K) i := by
  unfold dot
  rw [sum_comm]
  simp only [← mul_sum]
  have col (j : T) : ∑ k, K k j = 1 + dev K j := by
    simp only [fun k => v.1 k j, dev, row]
    ring
  simp_rw [col]
  simp [mul_add,sum_add_distrib,row,act]

section Diagonal
variable [DecidableEq T]

private def cost (K : T → T → ℤ) (i j : T) :=
  dot K i j + K i j * (dev K i + dev K j) -
    if i = j then (Fintype.card T : ℤ) - 1 else 0

private theorem unsigned (v : Valid K) (i : T) :
    ∑ j, cost K i j = 2 - (Fintype.card T : ℤ) + 2 * dev K i +
      dev K i ^ 2 + 2 * act K (dev K) i := by
  simp only [cost,sum_sub_distrib,sum_add_distrib,gram_sum v,mul_add,
    sum_ite_eq,mem_univ,↓reduceIte,← sum_mul]
  change row K i + act K (dev K) i + (row K i * dev K i + act K (dev K) i) -
    ((Fintype.card T:ℤ)-1) = _
  rw [show row K i = dev K i + 1 by simp [dev]]
  ring

private theorem weighted (v : Valid K) (hz : ∀ i, K i i = 0) (i : T) :
    (∑ j, K i j * cost K i j) = cube K i +
      (Fintype.card T - 2 : ℤ) * dev K i + ∑ j, dev K j := by
  have e (j : T) : K i j * cost K i j =
      K i j * dot K i j + (dev K i + dev K j) - (if i = j then 2 * dev K i else 0) := by
    by_cases ne : i = j
    · subst j
      simp [cost,hz,two_mul]
    rcases v.2 i j ne with h|h <;> simp [cost,ne,h]
    ring
  simp_rw [e]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq,mem_univ,↓reduceIte,cube]
  ring

private theorem local_bound (v : Valid K) (hz : ∀ i, K i i = 0)
    (h : Tight K) (i : T) :
    |dev K i| * (2 - (Fintype.card T : ℤ) + 2 * dev K i + dev K i ^ 2 +
      2 * act K (dev K) i) +
    dev K i * (cube K i + ((Fintype.card T : ℤ) - 2) * dev K i + ∑ j, dev K j) ≤ 0 := by
  rw [← unsigned v,← weighted v hz,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_nonpos
  intro j _
  rw [← mul_assoc (dev K i),← add_mul]
  by_cases ne : i = j
  · subst j
    simp [cost,hz,square_diag v hz]
  have f : 0 ≤ |dev K i| + dev K i * K i j := by
    rcases v.2 i j ne with a|a <;> rw [a] <;>
      linarith [le_abs_self (dev K i),neg_le_abs (dev K i)]
  exact mul_nonpos_of_nonneg_of_nonpos f (by simpa [cost,ne] using h i j ne)

end Diagonal

private theorem estimate {N d z C τ f s t : ℤ} (hd : d % 2 = 0)
    (b : |τ| ≤ C) (hN : 2 ≤ N) (ht : 0 ≤ t) (hz : z = |d|)
    (h : z * (2 - N + 2*d + d^2 + 2*f) + d * (τ + (N-2)*d + s) ≤ 0) :
    (t*(N-2-C) - 2*t^2) * d^2 + 2*t*s*d ≤ 2*f^2 := by
  have c : 0 ≤ C := le_trans (abs_nonneg _) b
  have nz : 0 ≤ z := by rw [hz]; exact abs_nonneg d
  have sq : z^2 = d^2 := by rw [hz,sq_abs]
  have a : 2*z ≤ d^2 ∧ 0 ≤ 2*d + d^2 := by
    have ds := sq_nonneg d
    rcases le_total 0 d with u|u
    · rw [abs_of_nonneg u] at hz
      rcases (show d = 0 ∨ 2 ≤ d by omega) with e|e
      · omega
      constructor <;> nlinarith
    rw [abs_of_nonpos u] at hz
    rcases (show d = 0 ∨ d ≤ -2 by omega) with e|e
    · omega
    constructor <;> nlinarith
  have w : -(C*z) ≤ d*τ := by
    have g : |d*τ| ≤ C*z := by
      rw [abs_mul,hz,mul_comm C]
      exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
    exact neg_le.mp ((neg_le_abs (d*τ)).trans g)
  have mid : (N-2-C)*d^2 + 2*s*d + 4*z*f ≤ 0 := by
    have p := mul_le_mul_of_nonneg_left a.1 (show 0 ≤ N-2+C by omega)
    have q := mul_nonneg nz a.2
    linarith only [p,q,w,h]
  have r : 0 ≤ (t*z + f)^2 := sq_nonneg _
  linear_combination mul_nonpos_of_nonneg_of_nonpos ht mid + 2*r + 2*t^2*sq

/-- A bound on the local signed triangle count and a bound on the energy
of the single vector of degree deviations suffice. -/
theorem regular {C L t : ℤ} (v : Valid K) (hz : ∀ i, K i i = 0)
    (sz : Fintype.card T + 2 = 4*n) (lo : 2 ≤ Fintype.card T)
    (h : Tight K) (tri : ∀ i, |cube K i| ≤ C)
    (energy : ∑ i, act K (dev K) i ^ 2 ≤ L * ∑ i, dev K i ^ 2)
    (ht : 0 ≤ t) (large : 2*(t^2 + L) < t*((Fintype.card T:ℤ)-2-C)) :
    ∀ i, row K i = 1 := by
  classical
  let m : ℤ := Fintype.card T
  let s := ∑ j, dev K j
  have a (i : T) : (t*(m-2-C) - 2*t^2) * dev K i ^ 2 + 2*t*s*dev K i ≤
      2 * act K (dev K) i ^ 2 := by
    have q := degree_eq v hz i
    have even : dev K i % 2 = 0 := by unfold dev; omega
    exact estimate even (tri i) (by unfold m; exact_mod_cast lo) ht rfl (local_bound v hz h i)
  have b := sum_le_sum (s := univ) fun i _ => a i
  simp only [sum_add_distrib,← mul_sum] at b
  have ns : 0 ≤ 2*t*s*s := by nlinarith only [mul_nonneg ht (sq_nonneg s)]
  change (t*(m-2-C) - 2*t^2) * (∑ i, dev K i ^ 2) + 2*t*s*s ≤ _ at b
  intro i
  by_contra hi
  have non : dev K i ≠ 0 := by unfold dev; omega
  have pos : 0 < ∑ j, dev K j ^ 2 :=
    (sq_pos_of_ne_zero non).trans_le (single_le_sum (f := fun j => dev K j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  have bad := mul_lt_mul_of_pos_right large pos
  unfold m at b
  linarith only [b,ns,energy,bad]

end Book.RowDefect

/-! ## ConferenceCorner -/

/-!
# Principal submatrices of symmetric conference matrices

Retain the first summand T of T ⊕ U. Extending by zero gives the
energy bound. The diagonal of the cube of the retained matrix is
a quadratic form in the deleted corner.
-/

namespace Book.Corner
open Finset RowDefect
variable {T U X : Type} [Fintype T] [Fintype U] [Fintype X]

structure SymmetricConference (C : X → X → ℤ) : Prop where
  valid : Valid C
  diag : ∀ i, C i i = 0
  orth : ∀ i j, i ≠ j → dot C i j = 0

variable {A : X → X → ℤ}

theorem SymmetricConference.involution (h : SymmetricConference A)
    (f : X → ℤ) (i : X) :
    act A (act A f) i = ((Fintype.card X : ℤ)-1)*f i := by
  classical
  unfold act
  simp only [mul_sum]
  rw [sum_comm]
  have z (k : X) : ∑ j, A i j * (A j k * f k) = dot A i k * f k := by
    simp only [dot,sum_mul]
    exact sum_congr rfl fun j _ => by rw [h.valid.1 j k,mul_assoc]
  simp_rw [z]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => by rw [h.orth i k ne.symm,zero_mul]),
    square_diag h.valid h.diag]

theorem SymmetricConference.norm (h : SymmetricConference A) (f : X → ℤ) :
    ∑ i, act A f i ^ 2 = ((Fintype.card X : ℤ)-1) * ∑ i, f i ^ 2 := by
  calc
    _ = ∑ i, ∑ j, f j * (A j i * act A f i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sq]
      conv => lhs; lhs; unfold act
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [h.valid.1 j i]; ring
    _ = ∑ j, f j * act A (act A f) j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [h.involution]; ring

variable {C : T ⊕ U → T ⊕ U → ℤ}

def core (C : T ⊕ U → T ⊕ U → ℤ) (i j : T) := C (.inl i) (.inl j)
def edge (C : T ⊕ U → T ⊕ U → ℤ) (i : T) (a : U) := C (.inl i) (.inr a)

theorem valid (h : SymmetricConference C) : Valid (core C) :=
  ⟨fun _ _ => h.valid.1 _ _,fun i j ne => h.valid.2 _ _ (by simp [ne])⟩

theorem edge_sign (h : SymmetricConference C) (i : T) (a : U) : Sign (edge C i a) :=
  h.valid.2 _ _ (by simp)

theorem products (h : SymmetricConference C) {i j : T} (ne : i ≠ j) :
    dot (core C) i j + ∑ a, edge C i a * edge C j a = 0 := by
  have z := h.orth (.inl i) (.inl j) (by simp [ne])
  unfold dot at z
  rw [Fintype.sum_sum_type] at z
  exact z

theorem energy (h : SymmetricConference C) (f : T → ℤ) :
    ∑ i, act (core C) f i ^ 2 ≤
      ((Fintype.card T:ℤ)+Fintype.card U-1) * ∑ i, f i ^ 2 := by
  let g : T ⊕ U → ℤ := Sum.elim f (fun _ => 0)
  have k (i : T) : act C g (.inl i) = act (core C) f i := by
    simp [act,Fintype.sum_sum_type,core,g]
  have z := h.norm g
  rw [Fintype.sum_sum_type,Fintype.card_sum, Nat.cast_add,Fintype.sum_sum_type] at z
  have aux : (∑ a : U, g (.inr a) ^ 2) = 0 := by simp [g]
  rw [aux,add_zero] at z
  simp_rw [k] at z
  exact le_trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))) z.le

theorem trace_entry (h : SymmetricConference C) (i : T) :
    cube (core C) i =
      ∑ a, ∑ b, edge C i a * edge C i b * C (.inr a) (.inr b) := by
  have mix (a : U) :
      (∑ j, core C i j * edge C j a) + ∑ b, edge C i b * C (.inr a) (.inr b) = 0 := by
    have z := h.orth (.inl i) (.inr a) (by simp)
    unfold dot at z
    rw [Fintype.sum_sum_type] at z
    simp only [core,edge,fun j : T => h.valid.1 (.inl j) (.inr a)]
    exact z
  calc
    _ = ∑ j : T, ∑ a : U, -(edge C i a * (core C i j * edge C j a)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases ne : i = j
      · subst j
        simp [core,h.diag]
      rw [eq_neg_of_add_eq_zero_left (products h ne),mul_neg,mul_sum,← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_neg_distrib,← mul_sum,eq_neg_of_add_eq_zero_left (mix a),mul_neg,neg_neg,mul_sum]
      exact sum_congr rfl fun b _ => by ring

theorem triangle (h : SymmetricConference C) (i : T) :
    |cube (core C) i| ≤ (Fintype.card U:ℤ) * ((Fintype.card U:ℤ)-1) := by
  classical
  rw [trace_entry h]
  have v (a b : U) :
      |edge C i a * edge C i b * C (.inr a) (.inr b)| = 1 - (if a=b then 1 else 0) := by
    by_cases e : a = b
    · subst b
      simp [h.diag]
    rcases edge_sign h i a with x|x <;> rcases edge_sign h i b with y|y <;>
      rcases h.valid.2 (.inr a) (.inr b) (by simp [e]) with z|z <;> norm_num [e,x,y,z]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun a _ => abs_sum_le_sum_abs _ _)).trans ?_
  simp [v,sum_sub_distrib]
  linarith

end Book.Corner

/-! ## ConferenceRigidity -/

/-!
# Deleting four positions from a symmetric conference matrix

Every regular candidate would partition into cells of size n according
to its four boundary signs. The retained size 4n - 2 is incompatible
with this for n > 2. The degree argument removes regularity for n ≥ 11.
-/

namespace Book.Corner
open Finset RowDefect

variable {T U X : Type} [Fintype T] [Fintype U] [Fintype X] {n : ℕ}
    {C : T ⊕ U → T ⊕ U → ℤ}

private theorem diagonal (h : SymmetricConference C) (i : T) : core C i i = 0 :=
  h.diag _

private theorem agree (h : SymmetricConference C) (four : Fintype.card U = 4)
    {i j : T} (diff : edge C j ≠ edge C i) :
    ∑ a, edge C i a * edge C j a < 4 := by
  have b (a : U) : edge C i a * edge C j a ≤ 1 := by
    rcases edge_sign h i a with x|x <;> rcases edge_sign h j a with y|y <;>
      rw [x,y] <;> decide
  obtain ⟨a,ne⟩ : ∃ a, edge C j a ≠ edge C i a := by
    by_contra! b
    exact diff (funext b)
  have d : edge C i a * edge C j a < 1 := by
    rcases edge_sign h i a with x|x <;> rcases edge_sign h j a with y|y <;>
      rw [x,y] <;> omega
  have z := sum_lt_sum (s := univ) (fun a _ => b a) ⟨a,mem_univ _,d⟩
  simpa [four] using z

section Cells
variable [DecidableEq T] [DecidableEq (U → ℤ)]

theorem shape (h : SymmetricConference C) (four : Fintype.card U = 4)
    (sz : Fintype.card T + 2 = 4*n) (tight : Tight (core C))
    (rows : ∀ i, row (core C) i = 1) (i j : T) :
    dot (core C) i j = (if i = j then (Fintype.card T : ℤ) + 3 else 0) -
      if edge C j = edge C i then 4 else 0 := by
  by_cases ne : i = j
  · subst j
    simp only [square_diag (valid h) (diagonal h),↓reduceIte]
    ring
  rw [ite_eq_right ne]
  have p := products h ne
  by_cases eq : edge C j = edge C i
  · have sq (a : U) : edge C i a * edge C i a = 1 := by
      rcases edge_sign h i a with x|x <;> rw [x] <;> decide
    simp only [eq,sq,sum_const,card_univ,four,nsmul_eq_mul] at p
    rw [ite_eq_left eq]
    omega
  rw [ite_eq_right eq]
  have z := agree h four eq
  have b := tight i j ne
  simp only [dev,rows,sub_self,add_zero,mul_zero] at b
  have k := four_pages (valid h) ne (rfl : core C i j = core C i j)
  rw [rows,rows,diagonal h,diagonal h] at k
  rcases (valid h).2 i j ne with s|s <;> rw [s] at k <;> omega

end Cells

theorem cell_count (h : SymmetricConference C) (four : Fintype.card U = 4)
    (sz : Fintype.card T + 2 = 4*n) (tight : Tight (core C))
    (rows : ∀ i, row (core C) i = 1) :
    n ∣ Fintype.card T := by
  classical
  have cnt (i : T) : (univ.filter (fun j => edge C j = edge C i)).card = n := by
    have z := gram_sum (valid h) i
    simp_rw [shape h four sz tight rows] at z
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i),← sum_filter,sum_const,
      nsmul_eq_mul] at z
    have a : act (core C) (dev (core C)) i = 0 := by simp [act,dev,rows]
    rw [rows,a] at z
    omega
  rw [← card_univ,card_eq_sum_card_image (edge C)]
  apply dvd_sum
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  rw [cnt]

theorem no_four (h : SymmetricConference C) (four : Fintype.card U = 4)
    (sz : Fintype.card T + 2 = 4*n) (lo : 11 ≤ n) : ¬Tight (core C) := by
  intro tight
  have tri (i : T) : |cube (core C) i| ≤ 12 := by
    have b := triangle h i
    rw [four] at b
    omega
  have rows := regular (valid h) (diagonal h) sz (by omega) tight tri
    (energy h (dev (core C))) (show (0:ℤ) ≤ 7 by decide)
    (by rw [four]; norm_num; omega)
  have d := cell_count h four sz tight rows
  have e : n ∣ (Fintype.card T + 2) := by rw [sz]; exact dvd_mul_left _ _
  have g := Nat.le_of_dvd (show 0 < 2 by decide) ((Nat.dvd_add_right d).mp e)
  omega

end Book.Corner

/-! ## ConferenceSwitch -/

/-!
# Book obstructions for arbitrary selections and signs

The embedding is arbitrary. The deleted positions and any signs on
them have no effect on the colouring of the surviving vertices.
-/

namespace Book.Corner
open RowDefect Finset

variable {T U X : Type} [Fintype T] [Fintype U] [Fintype X] {n : ℕ}
    {A : X → X → ℤ}

def transport (A : X → X → ℤ) (e : T ≃ X) (d : T → ℤ) (i j : T) :=
  d i * A (e i) (e j) * d j

private theorem mul_sign {x y : ℤ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> unfold Sign <;> decide

theorem SymmetricConference.transport_sign (h : SymmetricConference A)
    (e : T ≃ X) {d : T → ℤ} (sd : ∀ i, Sign (d i)) :
    SymmetricConference (transport A e d) := by
  refine ⟨⟨?_,fun i j ne => mul_sign
    (mul_sign (sd _) (h.valid.2 _ _ (e.injective.ne ne))) (sd _)⟩,?_,?_⟩
  · intro i j
    unfold transport
    rw [h.valid.1 (e i) (e j)]
    ring
  · intro i
    simp [transport,h.diag]
  intro i j ne
  have f (k : T) : transport A e d i k * transport A e d j k =
      d i * d j * (A (e i) (e k) * A (e j) (e k)) := by
    unfold transport
    rcases sd k with a|a <;> rw [a] <;> ring
  have z : ∑ k, A (e i) (e k) * A (e j) (e k) = 0 :=
    (e.sum_comp (fun x => A (e i) x * A (e j) x)).trans (h.orth _ _ (e.injective.ne ne))
  simp only [dot,f,← mul_sum,z,mul_zero]

theorem delete_four (h : SymmetricConference A) (f : T ↪ X)
    (size : Fintype.card X = 4*n+2) (kept : Fintype.card T+2 = 4*n)
    (lo : 11 ≤ n) {d : T → ℤ} (sd : ∀ i, Sign (d i)) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n := by
  classical
  let p (x : X) := x ∈ Set.range f
  let V := {x // ¬p x}
  let e : T ⊕ V ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl V)).trans (Equiv.sumCompl p)
  have four : Fintype.card V = 4 := by
    have a := Fintype.card_congr e
    rw [Fintype.card_sum] at a
    omega
  let s : T ⊕ V → ℤ := Sum.elim d (fun _ => 1)
  have sg : ∀ i, Sign (s i) := by
    rintro (i|a)
    · exact sd i
    exact Or.inr rfl
  have k := h.transport_sign e sg
  by_contra! bad
  apply no_four k four kept lo
  exact of_avoid (valid k) (fun i => k.diag _) kept col bad.1 bad.2

def border (A : X → X → ℤ) : Option X → Option X → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => A i j

theorem bordered (h : Conference A) : SymmetricConference (border A) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro (_|i) (_|j)
    · rfl
    · rfl
    · rfl
    exact h.valid.1 _ _
  · rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · exact Or.inr rfl
    · exact Or.inr rfl
    exact h.valid.2 _ _ (fun e => ne (congrArg some e))
  · rintro (_|i) <;> simp [border,h.diag]
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · simpa [dot,Fintype.sum_option,border,row] using h.balanced j
  · simpa [dot,Fintype.sum_option,border,row] using h.balanced i
  have a := h.corr i j (fun e => ne (congrArg some e))
  unfold dot at a
  simp only [dot,Fintype.sum_option,border,one_mul]
  omega

theorem delete_three (h : Conference A) (f : T ↪ X)
    (size : Fintype.card X = 4*n+1) (kept : Fintype.card T+2 = 4*n)
    (lo : 11 ≤ n) {d : T → ℤ} (sd : ∀ i, Sign (d i)) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n :=
  delete_four (bordered h) (f.trans ⟨some,fun _ _ a => Option.some.inj a⟩)
    (by rw [Fintype.card_option]; omega) kept lo sd col

theorem at_64 (h : SymmetricConference A) (f : Fin 254 ↪ X)
    (size : Fintype.card X = 258) {d : Fin 254 → ℤ} (sd : ∀ i, Sign (d i))
    {c : Fin 254 → Fin 254 → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false 63 ∨ Contains c true 64 :=
  delete_four (n := 64) h f size (by rw [Fintype.card_fin]) (by decide) sd col

theorem graph_257 (h : Conference A) (f : Fin 254 ↪ X)
    (size : Fintype.card X = 257) {d : Fin 254 → ℤ} (sd : ∀ i, Sign (d i))
    {c : Fin 254 → Fin 254 → Bool}
    (col : ∀ i j, i ≠ j → d i * A (f i) (f j) * d j = val (c i j)) :
    Contains c false 63 ∨ Contains c true 64 :=
  delete_three (n := 64) h f size (by rw [Fintype.card_fin]) (by decide) sd col

end Book.Corner
