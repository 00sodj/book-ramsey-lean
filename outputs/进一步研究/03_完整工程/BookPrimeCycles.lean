import BookRamsey
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.BigOperators.Fin

/-! ## PrimeConvolution -/

/-!
# Cancellation for integer circular convolution at prime order

The proof uses finite differences. On a cycle of length p the p-th
difference is zero modulo p. For a nonzero sequence not divisible by p,
the last nonzero difference modulo p is therefore a nonzero constant.
This lets us integrate an exact annihilator repeatedly while preserving
integrality and zero mean. No result about permutation groups is used.
-/

namespace Book.PrimeCycle
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Seq (p : ℕ) := ZMod p → ℤ

def flat (f : Seq p) : Prop := ∀ x, f x = f 0

def conv (f g : Seq p) : Seq p := fun x => ∑ i, f i * g (x-i)

theorem conv_comm (f g : Seq p) : conv f g = conv g f := by
  funext x
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro i
  simp [mul_comm]

theorem conv_assoc (f g h : Seq p) : conv (conv f g) h = conv f (conv g h) := by
  funext x
  simp only [conv,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.subRight i)
  intro j
  simp only [Equiv.subRight_apply]
  rw [show x-i-(j-i) = x-j by abel]

theorem conv_sub (f g h : Seq p) : conv f (g - h) = conv f g - conv f h := by
  funext x
  simp [conv,mul_sub,sum_sub_distrib]

theorem sub_conv (f g h : Seq p) : conv (f-g) h = conv f h - conv g h := by
  funext x
  simp [conv,sub_mul,sum_sub_distrib]

theorem conv_neg (f g : Seq p) : conv f (-g) = -conv f g := by
  funext x
  simp [conv,sum_neg_distrib]

theorem conv_sum (f g : Seq p) : (∑ x, conv f g x) = (∑ x, f x) * ∑ x, g x := by
  unfold conv
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (f i * ·) (Equiv.sum_comp (Equiv.subRight i) g)

theorem flat_zero {f : Seq p} (h : flat f) (u : ∑ i, f i = 0) : f = 0 := by
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have k : (p:ℤ) * f 0 = 0 := by
    calc
      _ = ∑ _ : ZMod p, f 0 := by simp [ZMod.card]
      _ = ∑ i, f i := sum_congr rfl fun i _ => (h i).symm
      _ = 0 := u
  funext i
  exact (h i).trans ((mul_eq_zero.mp k).resolve_left hn)

private def diff (f : Seq p) : Seq p := fun x => f (x+1) - f x

private theorem conv_diff (f g : Seq p) : conv f (diff g) = diff (conv f g) := by
  funext x
  simp only [conv,diff,mul_sub,sum_sub_distrib]
  apply congrArg (· - ∑ i, f i * g (x-i))
  apply sum_congr rfl
  intro i _
  rw [show x-i+1 = x+1-i by abel]

private theorem diff_sum (f : Seq p) : ∑ i, diff f i = 0 := by
  unfold diff
  rw [sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1:ZMod p)) f

private theorem constant_of_shift {α : Type} (f : ZMod p → α)
    (h : ∀ x, f (x+1) = f x) (x : ZMod p) : f x = f 0 := by
  have a (k : ℕ) : f k = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,h,ih]
  simpa using a x.val

private theorem flat_of_diff {f : Seq p} (h : diff f = 0) : flat f :=
  constant_of_shift f (fun x => sub_eq_zero.mp (congrFun h x))

private theorem nilpotent (f : Seq p) (x : ZMod p) :
    ((diff^[p] f x : ℤ) : ZMod p) = 0 := by
  let T : AddMonoid.End (ZMod p → ZMod p) :=
    { toFun := fun g i => g (i+1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : CharP (AddMonoid.End (ZMod p → ZMod p)) p := by
    constructor
    intro m
    rw [← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have k := congrFun (congrArg (fun t : AddMonoid.End (ZMod p → ZMod p) =>
        t (fun _ => 1)) h) 0
      simpa [nsmul_eq_mul] using k
    · intro h
      apply AddMonoid.End.ext
      intro g
      funext i
      simp [nsmul_eq_mul,h]
  have step (n : ℕ) (g : ZMod p → ZMod p) (i : ZMod p) :
      (T^n) g i = g (i+n) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change (T^n) g (i+1) = _
      rw [ih,Nat.cast_succ]
      congr 1
      abel
  have full : T^p = 1 := by
    apply AddMonoid.End.ext
    intro g
    funext i
    rw [step,ZMod.natCast_self,add_zero]
    rfl
  have hzero : (T-1)^p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right T),full,one_pow,sub_self]
  have same (n : ℕ) (i : ZMod p) : ((diff^[n] f i : ℤ) : ZMod p) =
      ((T-1)^n) (fun a => (f a : ZMod p)) i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      change ((diff^[n] f (i+1) - diff^[n] f i : ℤ) : ZMod p) = _
      rw [Int.cast_sub, ih, ih]
      rfl
  rw [same,hzero]
  rfl

private def primitive (f : Seq p) : Prop := ∃ i, (f i : ZMod p) ≠ 0

private theorem sum_div {f g : Seq p} (eq : conv f g = 0) (hit : primitive g) :
    (p : ℤ) ∣ ∑ i, f i := by
  suffices ∀ n : ℕ, (∀ x, ((diff^[n] g x : ℤ) : ZMod p) = 0) →
      (p : ℤ) ∣ ∑ i, f i from this p (nilpotent g)
  intro n
  induction n generalizing g with
  | zero =>
    intro e
    obtain ⟨i,ne⟩ := hit
    exact (ne (e i)).elim
  | succ n ih =>
    intro e
    by_cases t : primitive (diff g)
    · exact ih (g := diff g) (by rw [conv_diff,eq]; funext i; simp [diff]) t
        (by rw [Function.iterate_succ_apply] at e; exact e)
    unfold primitive at t
    push Not at t
    have same (x : ZMod p) : (g x : ZMod p) = g 0 := by
      apply constant_of_shift (fun u => (g u : ZMod p))
      intro u
      have w := t u
      rw [diff,Int.cast_sub,sub_eq_zero] at w
      exact w
    have nz : (g 0 : ZMod p) ≠ 0 := by
      obtain ⟨i,ne⟩ := hit
      rwa [same] at ne
    have a : (∑ i, f i * g (0-i) : ℤ) = 0 := congrFun eq 0
    have b := congrArg (fun z : ℤ => (z : ZMod p)) a
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at b
    have c : (∑ i, (f i : ZMod p)) * (g 0 : ZMod p) = 0 := by
      rw [sum_mul]
      exact Eq.trans (sum_congr rfl fun i _ => by rw [same (0-i)]) b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
    exact (mul_eq_zero.mp c).resolve_right nz

private theorem scale_down {f : Seq p} (nz : f ≠ 0) :
    ∃ (d : ℤ) (g : Seq p), d ≠ 0 ∧ primitive g ∧ ∀ i, f i = d * g i := by
  have ne : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨x,hx⟩ := ne
  clear nz
  suffices ∀ n : ℕ, (f x).natAbs = n →
      ∃ (d : ℤ) (g : Seq p), d ≠ 0 ∧ primitive g ∧ ∀ i, f i = d * g i
      from this _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    intro m
    by_cases u : primitive f
    · exact ⟨1,f,one_ne_zero,u,fun i => (one_mul _).symm⟩
    unfold primitive at u
    push Not at u
    let h : Seq p := fun i => f i / p
    have a (i) : f i = (p:ℤ) * h i := by
      rw [mul_comm]
      exact (Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (u i))).symm
    have z : h x ≠ 0 := fun w => hx (by rw [a x,w,mul_zero])
    have l : (h x).natAbs < n := by
      rw [← m,a,Int.natAbs_mul,Int.natAbs_natCast]
      simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt (Int.natAbs_pos.mpr z)
    obtain ⟨d,g,hd,hg,k⟩ := ih _ l z rfl
    have pn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact ⟨p*d,g,mul_ne_zero pn hd,hg,fun i => by rw [a i,k,mul_assoc]⟩

private theorem antiderivative {f : Seq p} (s : ∑ i, f i = 0) : ∃ v, diff v = f := by
  let a (j : ℕ) := ∑ i ∈ range j, f (i : ZMod p)
  have ap : a p = 0 := by
    unfold a
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (i : ZMod p))]
    refine Eq.trans ?_ s
    apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
    intro i
    apply congrArg f
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt i.isLt]
    cases p with
    | zero => exact Fin.elim0 i
    | succ k => rfl
  have periodic (j : ℕ) (lt : j ≤ p) : a (ZMod.val (j : ZMod p)) = a j := by
    rcases lt.eq_or_lt with rfl|lt
    · simp [ap,show a 0 = 0 by simp [a]]
    rw [ZMod.val_natCast_of_lt lt]
  refine ⟨fun i => a i.val,?_⟩
  funext i
  have w : i+1 = ((i.val+1 : ℕ) : ZMod p) := by simp
  rw [diff,w,periodic _ (ZMod.val_lt i)]
  simp [a,sum_range_succ]

private theorem next {f g : Seq p} (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (ng : primitive g) (eq : conv f g = 0) :
    ∃ v, (∑ i, v i) = 0 ∧ conv v g = 0 ∧ diff v = f := by
  obtain ⟨u,du⟩ := antiderivative hf
  have prod : conv u g = 0 := by
    apply flat_zero
    · apply flat_of_diff
      rw [conv_comm,← conv_diff,du,conv_comm,eq]
    rw [conv_sum,hg,mul_zero]
  obtain ⟨c,hc⟩ := sum_div prod ng
  refine ⟨fun i => u i - c,?_,?_,?_⟩
  · simp only [sum_sub_distrib,hc,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sub_self]
  · rw [conv_comm]
    funext i
    have z : ∑ j, g j * u (i-j) = 0 := congrFun ((conv_comm g u).trans prod) i
    simp only [conv,mul_sub,sum_sub_distrib,← sum_mul,hg,zero_mul,z,sub_zero,Pi.zero_apply]
  · funext i
    rw [diff,sub_sub_sub_cancel_right]
    exact congrFun du i

private theorem impossible {f g : Seq p} (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (nf : primitive f) (ng : primitive g) (eq : conv f g = 0) : False := by
  have go (n : ℕ) : ∃ v, (∑ i, v i) = 0 ∧ conv v g = 0 ∧ diff^[n] v = f := by
    induction n with
    | zero => exact ⟨f,hf,eq,rfl⟩
    | succ n ih =>
      obtain ⟨u,hu,e,w⟩ := ih
      obtain ⟨v,hv,k,a⟩ := next hu hg ng e
      exact ⟨v,hv,k,by rw [Function.iterate_succ_apply,a,w]⟩
  obtain ⟨v,_,_,z⟩ := go p
  obtain ⟨i,ne⟩ := nf
  rw [← z] at ne
  exact ne (nilpotent v i)

/-- Circular convolution on a prime number of positions has no zero
divisors apart from the constant and zero-sum components. -/
theorem cancel {f g : Seq p} (h : conv f g = 0) (ng : ¬flat g) : flat f := by
  by_contra nf
  obtain ⟨a,u,na,hu,du⟩ := scale_down (fun e : diff f = 0 => nf (flat_of_diff e))
  obtain ⟨b,v,nb,hv,dv⟩ := scale_down (fun e : diff g = 0 => ng (flat_of_diff e))
  have z : conv (diff f) (diff g) = 0 := by
    rw [conv_diff,conv_comm,conv_diff,conv_comm,h]
    funext x
    simp [diff]
  have su := diff_sum f
  have sv := diff_sum g
  simp only [du,← mul_sum] at su
  simp only [dv,← mul_sum] at sv
  apply impossible ((mul_eq_zero.mp su).resolve_left na)
    ((mul_eq_zero.mp sv).resolve_left nb) hu hv
  funext i
  have w : a*b*conv u v i = 0 := by
    refine Eq.trans ?_ (congrFun z i)
    unfold conv
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [du,dv]
    ring
  exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero na nb)

theorem cancel_sum {f g : Seq p} (h : conv f g = 0) (ng : ¬flat g)
    (s : ∑ i, f i = 0) : f = 0 :=
  flat_zero (cancel h ng) s

end Book.PrimeCycle

/-! ## PrimePencil -/

/-!
# Translations on two prime cycles

A symmetry mixing the two cycles gives a nonconstant common eigenvector
for all symmetric regular relations respecting that symmetry and the
translations. We eliminate it using cancellation of circular convolution.
-/

namespace Book.PrimeCycle
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Vert (p : ℕ) := Bool × ZMod p
abbrev Rel (p : ℕ) := Vert p → Vert p → ℤ

def shift (t : ZMod p) (x : Vert p) : Vert p := (x.1,x.2+t)

def spin (i : Bool) : ℤ := if i then -1 else 1

def Mix (e : Equiv.Perm (Vert p)) : Prop :=
  ¬flat (fun x => spin (e (false,x)).1)

def block (r : Rel p) (i j : Bool) : Seq p := fun x => r (i,x) (j,0)

abbrev left (r : Rel p) := block r false false
abbrev right (r : Rel p) := block r true true
abbrev bridge (r : Rel p) := block r false true

def rev (f : Seq p) : Seq p := fun x => f (-x)
def internal (r : Rel p) := ∑ i, left r i
def external (r : Rel p) := ∑ i, bridge r i
def eig (r : Rel p) := internal r - external r

def point (d : ℤ) : Seq p := fun x => if x = 0 then d else 0
def lo (r : Rel p) := left r - point (eig r)
def hi (r : Rel p) := right r - point (eig r)

def cyclic (r : Rel p) : Prop := ∀ t x y, r (shift t x) (shift t y) = r x y

structure Form (e : Equiv.Perm (Vert p)) (r : Rel p) : Prop where
  symm : ∀ x y, r x y = r y x
  trans : cyclic r
  aut : ∀ x y, r (e x) (e y) = r x y
  regular : ∀ x y, row r x = row r y

structure Edges (e : Equiv.Perm (Vert p)) (r : Rel p) : Prop extends Form e r where
  diag : ∀ x, r x x = 0
  bit : ∀ x y, r x y = 0 ∨ r x y = 1

variable {e : Equiv.Perm (Vert p)} {r s : Rel p}

theorem cyclic.entry (h : cyclic r) (i j : Bool) (x y : ZMod p) :
    r (i,x) (j,y) = block r i j (x-y) := by
  simpa [shift,block,sub_eq_add_neg] using (h (-y) (i,x) (j,y)).symm

theorem rev_conv (f g : Seq p) : rev (conv f g) = conv (rev f) (rev g) := by
  funext x
  apply Fintype.sum_equiv (Equiv.neg (ZMod p))
  intro i
  simp only [Equiv.neg_apply,rev,neg_neg]
  rw [show -(x - -i) = -x-i by abel]

theorem rev_rev (f : Seq p) : rev (rev f) = f := by
  funext x
  simp [rev]

theorem rev_sum (f : Seq p) : (∑ i, rev f i) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.neg (ZMod p)) f

theorem rev_lo (h : Form e r) : rev (lo r) = lo r := by
  funext i
  have w := h.symm (false,0) (false,i)
  rw [h.trans.entry] at w
  simp [lo,rev,left,block,point] at w ⊢
  rw [w]

theorem rev_hi (h : Form e r) : rev (hi r) = hi r := by
  funext i
  have w := h.symm (true,0) (true,i)
  rw [h.trans.entry] at w
  simp [hi,rev,right,block,point] at w ⊢
  rw [w]

theorem flipped (h : Form e r) : block r true false = rev (bridge r) := by
  funext i
  change r (true,i) (false,0) = _
  rw [h.symm,h.trans.entry,zero_sub]
  rfl

theorem Form.rows (h : Form e r) (i j : Bool) (x : ZMod p) :
    (∑ y, r (i,x) (j,y)) = ∑ y, block r i j y := by
  simp_rw [h.trans.entry]
  exact Equiv.sum_comp (Equiv.subLeft x) _

theorem Form.inside (h : Form e r) : (∑ i, right r i) = internal r := by
  have w := h.regular (true,0) (false,0)
  simp only [row,Fintype.sum_prod_type,Fintype.sum_bool,h.rows,flipped h,rev_sum] at w
  unfold bridge at w
  unfold right internal left
  omega

theorem Form.parts (h : Form e r) (i j : Bool) (x : ZMod p) :
    (∑ y, r (i,x) (j,y)) = if i=j then internal r else external r := by
  rw [h.rows]
  cases i <;> cases j
  · rfl
  · rfl
  · rw [flipped h,rev_sum]
    rfl
  · exact h.inside

theorem point_conv (k : ℤ) (f : Seq p) : conv (point k) f = fun i => k * f i := by
  funext i
  simp [conv,point,ite_mul]

theorem sum_lo (r : Rel p) : (∑ i, lo r i) = external r := by
  simp [lo,point,sum_sub_distrib,eig,internal]

theorem sum_hi (h : Form e r) : (∑ i, hi r i) = external r := by
  simp [hi,point,sum_sub_distrib,eig,h.inside]

def profile (e : Equiv.Perm (Vert p)) (i : Bool) : Seq p :=
  fun x => spin (e (i,x)).1

private theorem Form.eigen (h : Form e r) (i : Bool) (x : ZMod p) :
    (∑ y, r (i,x) y * spin (e y).1) = eig r * profile e i x := by
  have a (z : Vert p) : (∑ y, r z y * spin y.1) = eig r * spin z.1 := by
    rcases z with ⟨j,t⟩
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,← sum_mul,h.parts]
    cases j <;> simp [spin,eig] <;> ring
  refine Eq.trans ?_ (a (e (i,x)))
  apply Fintype.sum_equiv e
  intro y
  rw [h.aut]

private theorem Form.weighted (h : Form e r) (i j : Bool) (x : ZMod p) :
    (∑ y, r (i,x) (j,y) * spin (e (j,y)).1) =
      conv (block r i j) (profile e j) x := by
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro y
  simp [h.trans.entry,profile]

private theorem first (h : Form e r) :
    conv (lo r) (profile e false) = -conv (bridge r) (profile e true) := by
  funext x
  have z := h.eigen false x
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h.weighted,h.weighted] at z
  rw [lo,sub_conv,point_conv]
  simp only [Pi.sub_apply,Pi.neg_apply,left,bridge]
  linarith

private theorem second (h : Form e r) :
    conv (hi r) (profile e true) = -conv (rev (bridge r)) (profile e false) := by
  funext x
  have z := h.eigen true x
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h.weighted,h.weighted,flipped h] at z
  rw [hi,sub_conv,point_conv]
  simp only [Pi.sub_apply,Pi.neg_apply,right]
  linarith

theorem minor (m : Mix e) (h : Form e r) (k : Form e s) :
    conv (lo r) (hi s) = conv (bridge r) (rev (bridge s)) := by
  apply sub_eq_zero.mp
  refine cancel_sum ?_ m ?_
  · change conv _ (profile e false) = 0
    rw [sub_conv,conv_comm (lo r),conv_assoc,first h,conv_neg,
      ← conv_assoc,conv_comm (hi s),conv_assoc,second k,conv_neg,neg_neg,
      ← conv_assoc,sub_self]
  · simp only [Pi.sub_apply,sum_sub_distrib,conv_sum,sum_lo,sum_hi k,
      rev_sum,external,sub_self]

theorem cross_minor (m : Mix e) (h : Form e r) (k : Form e s) :
    conv (lo r) (hi s) = conv (lo s) (hi r) := by
  have w := congrArg rev (minor m h k)
  rw [rev_conv,rev_conv,rev_lo h,rev_hi k,rev_rev,conv_comm (rev _)] at w
  rw [w,minor m k h]

end Book.PrimeCycle

/-! ## PrimeRelations -/

/-!
# Equal internal relations or at most two classes

Suppose that an automorphism mixes the two cycles. For invariant
loopless relations with symmetric zero-one adjacency matrices, the
diagonal part of the minor identity gives a scalar product. Two
disjoint relations have eigenvalues of opposite sign unless one vanishes.
A vanishing eigenvalue for any nonempty relation forces identical
internal relations for every invariant symmetric matrix.
-/

namespace Book.PrimeCycle
open Finset
variable {p : ℕ} [Fact p.Prime]
variable {e : Equiv.Perm (Vert p)} {r s t : Rel p}

def occurs (r : Rel p) := ∃ i j, r i j = 1
def apart (r s : Rel p) := ∀ i j, r i j * s i j = 0

theorem Edges.low (h : Edges e r) : left r 0 = 0 := h.diag _
theorem Edges.high (h : Edges e r) : right r 0 = 0 := h.diag _

theorem Edges.positive (h : Edges e r) (hit : occurs r) :
    0 < internal r + external r := by
  obtain ⟨i,j,ij⟩ := hit
  have l : r i j ≤ row r i := by
    apply single_le_sum (f := fun k => r i k) _ (mem_univ j)
    intro k _
    rcases h.bit i k with a|a <;> omega
  rw [ij,h.regular i (false,0)] at l
  unfold row at l
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h.parts,h.parts] at l
  simp only [Bool.false_eq_true,↓reduceIte] at l
  omega

theorem diagonal_minor (m : Mix e) (h : Edges e r) (k : Edges e s) :
    (∑ i, left r i * right s i) + eig r * eig s =
      ∑ i, bridge r i * bridge s i := by
  have a := congrFun (minor m h.toForm k.toForm) 0
  have b (i : ZMod p) : lo r i * hi s (0-i) =
      left r i * right s i + (if i=0 then eig r * eig s else 0) := by
    rw [zero_sub]
    have u : hi s (-i) = hi s i := congrFun (rev_hi k.toForm) i
    rw [u]
    by_cases z : i = 0
    · subst i
      simp [lo,hi,point,h.low,k.high]
    simp [lo,hi,point,z]
  simp only [conv,b,sum_add_distrib,rev] at a
  simpa using a

theorem opposite (m : Mix e) (h : Edges e r) (k : Edges e s) (d : apart r s) :
    eig r * eig s ≤ 0 := by
  have w := diagonal_minor m h k
  have dis (i : ZMod p) : bridge r i * bridge s i = 0 := d _ _
  simp only [dis,sum_const_zero] at w
  have pos : 0 ≤ ∑ i, left r i * right s i := by
    apply sum_nonneg
    intro i _
    have l : left r i = 0 ∨ left r i = 1 := h.bit _ _
    have u : right s i = 0 ∨ right s i = 1 := k.bit _ _
    exact mul_nonneg (by omega) (by omega)
  omega

theorem zero_eig (m : Mix e) (h : Edges e r) (z : eig r = 0) :
    left r = right r := by
  have w := diagonal_minor m h h
  have b (i : ZMod p) : bridge r i * bridge r i = bridge r i := by
    rcases show bridge r i = 0 ∨ bridge r i = 1 from h.bit _ _ with a|a <;> simp [a]
  simp only [b,z,zero_mul,add_zero] at w
  change (∑ i, left r i * right r i) = external r at w
  have q : internal r = external r := sub_eq_zero.mp z
  have l (i : ZMod p) : 0 ≤ left r i + right r i - 2 * (left r i * right r i) := by
    rcases show left r i = 0 ∨ left r i = 1 from h.bit _ _ with a|a <;>
      rcases show right r i = 0 ∨ right r i = 1 from h.bit _ _ with c|c <;>
      rw [a,c] <;> decide
  have tot : ∑ i, (left r i + right r i - 2 * (left r i * right r i)) = 0 := by
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,h.inside,w,← q]
    unfold internal
    ring
  funext i
  have a := single_le_sum (f := fun i => left r i + right r i - 2 * (left r i * right r i))
    (fun j _ => l j) (mem_univ i)
  rw [tot] at a
  rcases show left r i = 0 ∨ left r i = 1 from h.bit _ _ with u|u <;>
    rcases show right r i = 0 ∨ right r i = 1 from h.bit _ _ with v|v <;>
    rw [u,v] at a ⊢ <;> omega

theorem nonzero (m : Mix e) (h : Edges e r) (hit : occurs r)
    (k : Form e s) (ne : left s ≠ right s) : eig r ≠ 0 := by
  intro z
  have eq := zero_eig m h z
  have lo_eq : lo r = left r := by funext x; simp [lo,z,point]
  have hi_eq : hi r = left r := by funext x; simp [hi,z,point,eq]
  have non : ¬flat (left r) := by
    intro a
    have b : internal r = 0 := by
      apply sum_eq_zero
      intro i _
      exact (a i).trans h.low
    have t := h.positive hit
    unfold eig at z
    omega
  have u := cross_minor m k h.toForm
  rw [hi_eq,lo_eq,conv_comm (left r)] at u
  have v : lo s - hi s = 0 := by
    refine cancel_sum ?_ non ?_
    · rw [sub_conv,u,sub_self]
    · simp only [Pi.sub_apply,sum_sub_distrib,sum_lo,sum_hi k,sub_self]
  exact ne (sub_left_inj.mp (sub_eq_zero.mp v))

theorem three (m : Mix e) {w : Rel p} (b : Form e w) (ne : left w ≠ right w)
    (h : Edges e r) (k : Edges e s) (l : Edges e t)
    (u : occurs r) (v : occurs s) (q : occurs t)
    (d : apart r s) (a : apart r t) (c : apart s t) : False := by
  have nr := nonzero m h u b ne
  have ns := nonzero m k v b ne
  have nt := nonzero m l q b ne
  have rs := opposite m h k d
  have rt := opposite m h l a
  have st := opposite m k l c
  have z (x y : ℤ) (k : x*y ≤ 0) : ¬(0 < x ∧ 0 < y) ∧ ¬(x < 0 ∧ y < 0) := by
    exact ⟨fun p => (not_lt.mpr k) (mul_pos p.1 p.2),
      fun p => (not_lt.mpr k) (mul_pos_of_neg_of_neg p.1 p.2)⟩
  have z₁ := z _ _ rs
  have z₂ := z _ _ rt
  have z₃ := z _ _ st
  omega

end Book.PrimeCycle

/-! ## PrimeClasses -/

/-!
# The mixed case

If the internal relations differ, the common-neighbour count can only
depend on the colour. Subtracting the two diagonal blocks of this
identity gives a convolution with zero product. The two internal graphs
would be complements of the same even degree, impossible for p ≡ 3 mod 4.
-/

namespace Book.PrimeCycle
open Finset

def preserves {X : Type} (r : X → X → ℤ) (e : Equiv.Perm X) : Prop :=
  ∀ i j, r (e i) (e j) = r i j

def homogeneous {X : Type} (r : X → X → ℤ) : Prop :=
  ∀ x y, ∃ e : Equiv.Perm X, preserves r e ∧ e x = y

theorem homogeneous.regular {X : Type} [Fintype X] {r : X → X → ℤ}
    (h : homogeneous r) (i j : X) : row r i = row r j := by
  obtain ⟨e,a,w⟩ := h i j
  subst j
  apply Fintype.sum_equiv e
  exact fun x => (a i x).symm

theorem preserves.dot_eq {X : Type} [Fintype X] {r : X → X → ℤ}
    {e : Equiv.Perm X} (a : preserves r e) (i j : X) : dot r (e i) (e j) = dot r i j := by
  symm
  apply Fintype.sum_equiv e
  intro x
  rw [a,a]

variable {p : ℕ} [hp : Fact p.Prime]
variable {r : Rel p} {e : Equiv.Perm (Vert p)}

def turn (t : ZMod p) : Equiv.Perm (Vert p) where
  toFun := shift t
  invFun := shift (-t)
  left_inv := by rintro ⟨i,x⟩; simp [shift]
  right_inv := by rintro ⟨i,x⟩; simp [shift]

private noncomputable def choosePart (r : Rel p) (test : ℤ → ℤ → Prop) : Rel p := by
  classical
  exact fun i j => if i ≠ j ∧ test (r i j) (dot r i j) then 1 else 0

private theorem choose_pres (test : ℤ → ℤ → Prop) (a : preserves r e) :
    preserves (choosePart r test) e := by
  classical
  intro i j
  simp [choosePart,a i j,a.dot_eq]

private theorem choose_edges (tr : homogeneous r) (h : Edges e r) (test : ℤ → ℤ → Prop) :
    Edges e (choosePart r test) := by
  classical
  have a : homogeneous (choosePart r test) := by
    intro x y
    obtain ⟨z,az,w⟩ := tr x y
    exact ⟨z,choose_pres test az,w⟩
  refine ⟨⟨?_,fun t => choose_pres (e := turn t) test (h.trans t),choose_pres test h.aut,
    a.regular⟩,?_,?_⟩
  · intro i j
    have d : dot r i j = dot r j i := by simp [dot,mul_comm]
    simp only [choosePart,h.symm i j,d,ne_comm (a := i) (b := j)]
  · intro x
    simp [choosePart]
  · intro x y
    unfold choosePart
    split <;> omega

private theorem other (h : Edges e r) (ne : left r ≠ right r) (w : ℤ) :
    ∃ a b, a ≠ b ∧ r a b ≠ w := by
  by_contra! g
  apply ne
  funext i
  by_cases a : i = 0
  · subst i
    rw [h.low,h.high]
  exact (g (false,i) (false,0) (by simp [a])).trans
    (g (true,i) (true,0) (by simp [a])).symm

private theorem determined (tr : homogeneous r) (h : Edges e r) (m : Mix e)
    (ne : left r ≠ right r) (i j x y : Vert p) (ij : i ≠ j) (xy : x ≠ y)
    (same : r i j = r x y) : dot r i j = dot r x y := by
  classical
  by_contra d
  obtain ⟨a,b,ab,diff⟩ := other h ne (r i j)
  let f := fun w z => w = r i j ∧ z = dot r i j
  let g := fun w z => w = r i j ∧ z ≠ dot r i j
  let t := fun w (_ : ℤ) => w ≠ r i j
  refine three m h.toForm ne (choose_edges tr h f) (choose_edges tr h g)
    (choose_edges tr h t) ⟨i,j,?_⟩ ⟨x,y,?_⟩ ⟨a,b,?_⟩ ?_ ?_ ?_
  · simp [choosePart,f,ij]
  · simp [choosePart,g,xy,same.symm,Ne.symm d]
  · simp [choosePart,t,ab,diff]
  all_goals
    intro u v
    simp only [choosePart,f,g,t]
    split <;> split <;> first | rfl | tauto

private theorem linear (tr : homogeneous r) (h : Edges e r) (m : Mix e)
    (ne : left r ≠ right r) :
    ∃ a b : ℤ, ∀ i j, i ≠ j → dot r i j = a * r i j + b := by
  obtain ⟨i,j,ij,c⟩ := other h ne 0
  obtain ⟨x,y,xy,d⟩ := other h ne 1
  have z := (h.bit i j).resolve_left c
  have w := (h.bit x y).resolve_right d
  refine ⟨dot r i j-dot r x y,dot r x y,fun u v uv => ?_⟩
  rcases h.bit u v with g|g
  · rw [determined tr h m ne _ _ x y uv xy (g.trans w.symm),g]
    ring
  · rw [determined tr h m ne _ _ i j uv ij (g.trans z.symm),g]
    ring

private theorem block_dot (h : Form e r) (i j : Bool) (x : ZMod p) :
    (∑ y, r (i,x) (j,y) * r (i,0) (j,y)) =
      conv (block r i j) (rev (block r i j)) x := by
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro y
  simp [h.trans.entry,rev]

theorem internal_rev (h : Form e r) (i : Bool) :
    rev (block r i i) = block r i i := by
  funext x
  have w := h.symm (i,0) (i,x)
  rw [h.trans.entry,zero_sub] at w
  exact w

private theorem difference (h : Form e r) (x : ZMod p) :
    dot r (false,x) (false,0) - dot r (true,x) (true,0) =
      conv (left r) (left r) x - conv (right r) (right r) x := by
  simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,block_dot h,internal_rev h,
    flipped h,rev_rev]
  rw [conv_comm (rev _)]
  unfold left right bridge
  ring

private theorem conv_add (f g k : Seq p) : conv f (g+k) = conv f g + conv f k := by
  funext i
  simp [conv,mul_add,sum_add_distrib]

private theorem diagonal (h : Edges e r) (i : Vert p) : dot r i i = row r i := by
  apply sum_congr rfl
  intro j _
  rcases h.bit i j with z|z <;> simp [z]

private theorem complement (tr : homogeneous r) (h : Edges e r) (m : Mix e)
    (ne : left r ≠ right r) : ∀ x, x ≠ 0 → left r x + right r x = 1 := by
  obtain ⟨d,b,a⟩ := linear tr h m ne
  have z : conv (left r - right r) (left r + right r - point d) = 0 := by
    rw [conv_sub,conv_comm _ (point d),point_conv,sub_conv,conv_add,conv_add,
      conv_comm (right r) (left r)]
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
    have w := difference h.toForm x
    by_cases l : x = 0
    · subst x
      rw [diagonal h,diagonal h,h.regular (false,0) (true,0)] at w
      rw [h.low,h.high]
      linarith
    rw [a _ _ (by simp [l]),a _ _ (by simp [l])] at w
    change d * left r x + b - (d * right r x + b) = _ at w
    linarith
  have u : ¬flat (left r - right r) := by
    intro f
    apply ne
    funext x
    have v := f x
    simp only [Pi.sub_apply,h.low,h.high,sub_self,sub_eq_zero] at v
    exact v
  have eq := cancel ((conv_comm _ _).trans z) u
  obtain ⟨y,ny⟩ := Function.ne_iff.mp ne
  have hy : y ≠ 0 := by rintro rfl; rw [h.low,h.high] at ny; contradiction
  intro x hx
  have k := (eq x).trans (eq y).symm
  simp [point,hx,hy] at k
  have l : left r y = 0 ∨ left r y = 1 := h.bit _ _
  have g : right r y = 0 ∨ right r y = 1 := h.bit _ _
  omega

theorem degree_even (odd : p % 2 = 1) (h : Edges e r) :
    ∃ d : ℤ, internal r = 2*d := by
  let g (x : ZMod p) := if x.val < (-x).val then left r x else 0
  have a (x : ZMod p) : left r x = g x + g (-x) := by
    have b : left r (-x) = left r x := congrFun (internal_rev h.toForm false) x
    by_cases u : x = 0
    · subst x
      simp [g,h.low]
    have y : x.val ≠ (-x).val := by
      intro t
      have eq := ZMod.val_injective p t
      have c : (2:ZMod p) * x = 0 := by rw [two_mul,← sub_neg_eq_add,← eq,sub_self]
      have j : (2:ZMod p) = 0 := (mul_eq_zero.mp c).resolve_right u
      have pn : 2 < p := by have := hp.out.two_le; omega
      have k := ZMod.val_natCast_of_lt pn
      norm_num at k
      rw [j,ZMod.val_zero] at k
      omega
    rcases lt_or_gt_of_ne y with v|v
    · simp [g,v,not_lt_of_ge v.le]
    simp [g,v,not_lt_of_ge v.le,b]
  refine ⟨∑ i, g i,?_⟩
  unfold internal
  simp_rw [a]
  rw [sum_add_distrib,two_mul]
  exact congrArg ((∑ i, g i) + ·) (Equiv.sum_comp (Equiv.neg (ZMod p)) g)

theorem mixed_equal (mod4 : p%4=3) (tr : homogeneous r) (h : Edges e r)
    (m : Mix e) : left r = right r := by
  by_contra ne
  have a (x : ZMod p) : left r x + right r x = 1 - if x = 0 then 1 else 0 := by
    by_cases v : x = 0
    · subst x
      simp [h.low,h.high]
    simp [complement tr h m ne x v,v]
  have w := sum_congr (s₁ := univ) rfl (fun i _ => a i)
  rw [sum_add_distrib,h.inside] at w
  change internal r + internal r = _ at w
  obtain ⟨d,e⟩ := degree_even (by omega) h
  simp [sum_sub_distrib,ZMod.card,e] at w
  omega

end Book.PrimeCycle
