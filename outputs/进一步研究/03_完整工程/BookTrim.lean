import BookRamsey
import BookSaturation

/-! ## TrimEnergy -/

/-!
# An obstruction to removing four vertices from a regular book colouring

For a regular witness on 4n+2 points let S be its zero-diagonal sign
matrix, blue positive. The entries of (4n+1)I - S² are four times the
page deficits, hence nonnegative. This matrix commutes with S. We will
apply an energy estimate for nonnegative weights to its individual rows.
-/

namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ}

def loss (S : X → X → ℤ) (i j : X) : ℤ :=
  (if i=j then (Fintype.card X : ℤ)-1 else 0) - dot S i j

def transform (S : X → X → ℤ) (w : X → ℤ) (i : X) : ℤ := ∑ j, w j * S i j

omit [DecidableEq X] in
private theorem dsymm (S : X → X → ℤ) (i j : X) : dot S i j = dot S j i := by
  unfold dot
  apply sum_congr rfl
  intro k _
  ring

theorem symm (S : X → X → ℤ) (i j : X) : loss S i j = loss S j i := by
  simp only [loss,dsymm S i j,eq_comm (a := i)]

variable (h : Regular S (n+1))
include h

theorem zero (i : X) : loss S i i = 0 := by
  simp [loss,square_diag h.valid h.diag]

theorem nonneg (i j : X) : 0 ≤ loss S i j := by
  by_cases e : i=j
  · rw [e,zero h]
  rw [loss,ite_eq_right e]
  have := h.off i j e
  omega

theorem total (i : X) : (∑ j, loss S i j) = 4*(n:ℤ) := by
  have col (k : X) : ∑ j, S j k = 1 := by
    simp_rw [fun j => h.valid.1 j k]
    exact h.rows k
  have r : ∑ j, dot S i j = 1 := by
    unfold dot
    rw [sum_comm]
    simp_rw [← mul_sum,col,mul_one]
    exact h.rows i
  have size := h.size
  simp only [loss,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,r]
  omega

theorem total_weighted (i j : X) :
    transform S (loss S i) j = transform S (loss S j) i := by
  have u (a b : X) : transform S (loss S a) b =
      (Fintype.card X - 1 : ℤ)*S b a - ∑ x, dot S a x * S b x := by
    unfold transform loss
    simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [u,u,h.valid.1 j i]
  congr 1
  unfold dot
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [h.valid.1 y x]
  ring

omit [DecidableEq X] in
theorem positive_energy (w : X → ℤ) (hw : ∀ x, 0 ≤ w x) :
    (∑ i, (transform S w i)^2) ≤ ((Fintype.card X:ℤ)-1) * ∑ j, (w j)^2 := by
  classical
  have eq : (∑ i, (transform S w i)^2) = ∑ j, ∑ k, w j * w k * dot S j k := by
    simp only [transform,pow_two,dot,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    rw [h.valid.1 i j,h.valid.1 i k]
    ring
  rw [eq,mul_sum]
  apply sum_le_sum
  intro j _
  have one (k : X) (_ : k ∈ univ) : w j * w k * dot S j k ≤
      if j=k then ((Fintype.card X:ℤ)-1)*(w j)^2 else 0 := by
    by_cases e : j=k
    · subst k
      simp only [ite_true,square_diag h.valid h.diag]
      exact le_of_eq (by ring)
    rw [ite_eq_right e]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw j) (hw k)) (h.off j k e)
  simpa only [sum_ite_eq,mem_univ,ite_true] using sum_le_sum one

theorem energy (p : X) {M : ℤ} (cap : ∀ i, loss S p i ≤ M) :
    (∑ i, (transform S (loss S p) i)^2) ≤ (4*(n:ℤ)+1) * (M*(4*n)) := by
  have size := h.size
  have upper := positive_energy h _ (nonneg h p)
  rw [show (Fintype.card X:ℤ)-1 = 4*(n:ℤ)+1 by omega] at upper
  refine upper.trans (mul_le_mul_of_nonneg_left ?_ (by omega))
  rw [← total h p,mul_sum]
  apply sum_le_sum
  intro j _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (cap j) (nonneg h p j)

end Book.FourDeleted

/-! ## TrimScarce -/

/-!
# An edge hit by only one vertex of the removed set

If just one removed vertex p sees i in a given colour, every saturated
edge from i in that colour must also be seen by p in that colour. This
uses the entire deficit budget at i and fixes a weighted product at p.
-/

namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X} {i p : X} {t : ℤ}

/-- Every saturated edge outside D loses at least one page. -/
def Hits (S : X → X → ℤ) (D : Finset X) : Prop :=
  ∀ i, i ∉ D → ∀ j, j ∉ D → i ≠ j → dot S i j = 0 →
    ∃ z ∈ D, S i z = S i j ∧ S j z = S i j

variable (h : Regular S (n+1)) (a : Hits S D)
include h

theorem gap (i j : X) (ne : i ≠ j) (nz : dot S i j ≠ 0) : 4 ≤ loss S i j := by
  have m := h.off i j ne
  have g := h.page_equation i j ne
  rw [loss,ite_eq_right ne]
  omega

include a

theorem some_hit (four : 4 ≤ D.card) (oi : i ∉ D) (s : Sign t) : ∃ p ∈ D, S i p=t := by
  by_contra! none
  have bound (j : X) (_ : j ∈ univ) :
      2*(1+t*S i j) ≤ loss S i j + if i=j then 2 else 0 := by
    by_cases ne : i=j
    · subst j
      rw [h.diag,zero h]
      simp
    rw [ite_eq_right ne]
    by_cases e : S i j=t
    · have o : j ∉ D := fun mem => none j mem e
      have nz : dot S i j ≠ 0 := by
        intro eq
        obtain ⟨p,hp,u,_⟩ := a i oi j o ne eq
        exact none p hp (u.trans e)
      have g := gap h i j ne nz
      rw [e]
      rcases s with rfl|rfl <;> omega
    have g := nonneg h i j
    rcases s with rfl|rfl <;> rcases h.valid.2 i j ne with u|u <;> rw [u] at e ⊢ <;> omega
  have z := sum_le_sum bound
  have r : ∑ j, S i j = 1 := h.rows _
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,card_univ,r,
    total h,sum_ite_eq,mem_univ,ite_true] at z
  have := h.size
  have z' := card_le_univ D
  unfold Sign at s
  omega

theorem scarce (oi : i ∉ D) (mem : p ∈ D) (e : S i p=t)
    (only : ∀ z ∈ D, S i z=t → z=p) :
    transform S (loss S p) i = -(4*(n:ℤ))*t := by
  have ip : i ≠ p := fun eq => oi (eq.symm ▸ mem)
  have ts : Sign t := e ▸ h.valid.2 i p ip
  let cost (j : X) := (1+t*S i j)*(1-t*S p j)
  let cap (j : X) := loss S i j + if j=p then 2 else 0
  have bound (j : X) (_ : j ∈ univ) : cost j ≤ cap j := by
    by_cases u : j=i
    · subst j
      simp only [cost,cap,h.diag,h.valid.1 p i,e,zero h,ite_eq_right ip]
      rcases ts with rfl|rfl <;> decide
    by_cases v : j=p
    · subst j
      have z := nonneg h i p
      simp only [cost,cap,e,h.diag,ite_true]
      rcases ts with rfl|rfl <;> omega
    have b : S i j=t → S p j ≠ t → 4 ≤ loss S i j := by
      intro tij np
      apply gap h i j (Ne.symm u)
      intro eq
      obtain ⟨x,m,r,w⟩ := a i oi j (fun f => v (only j f tij)) (Ne.symm u) eq
      have xp := only x m (r.trans tij)
      subst x
      exact np ((h.valid.1 p j).trans (w.trans tij))
    simp only [cost,cap,ite_eq_right v]
    have z := nonneg h i j
    rcases ts with rfl|rfl <;> rcases h.valid.2 i j (Ne.symm u) with r|r <;>
      rcases h.valid.2 p j (Ne.symm v) with w|w <;> rw [r,w] at b ⊢ <;> omega
  have eq : (∑ j, cost j) = ∑ j, cap j := by
    have each (j : X) : cost j = 1 + t * S i j - t * S p j - S i j*S p j := by
      unfold cost
      rcases ts with rfl|rfl <;> ring
    have ri : ∑ j, S i j = 1 := h.rows _
    have rp : ∑ j, S p j = 1 := h.rows _
    have le := sum_le_sum bound
    apply le_antisymm le
    simp only [each,cap,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,mul_one,card_univ,ri,rp,total h,sum_ite_eq',mem_univ,ite_true]
    have neg := h.off i p ip
    unfold dot at neg
    have := h.size
    omega
  have full := (sum_eq_sum_iff_of_le bound).mp eq
  have point (j : X) : loss S i j * S p j = loss S i j * (-t) := by
    have f := full j (mem_univ j)
    by_cases v : j=p
    · subst j
      simp only [cost,cap,e,h.diag,ite_true] at f
      rcases ts with rfl|rfl <;> rw [h.diag] <;> omega
    simp only [cost,cap,ite_eq_right v] at f
    rcases ts with rfl|rfl <;> rcases h.valid.2 p j (Ne.symm v) with w|w <;>
      rw [w] at f ⊢ <;> simp_all only [neg_neg,one_mul,mul_one,
        neg_mul,mul_neg,sub_self,mul_zero,add_zero] <;> omega
  rw [total_weighted h p i]
  unfold transform
  simp_rw [point,← sum_mul,total h]
  ring

end Book.FourDeleted

/-! ## TrimFour -/

/-!
# From local page deficits to a global obstruction

For i outside the four removed vertices, either two removed incidences
have each colour, or one of the colours occurs just once. In the second
case the corresponding weighted product has absolute value 4n.
-/
namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X}

def cut (S : X → X → ℤ) (D : Finset X) (i : X) : ℤ := ∑ j ∈ D, S i j

variable (h : Regular S (n+1)) (a : Hits S D) (four : D.card=4)
include h four

private theorem boundary (i : X) (hi : i ∈ D) : (cut S D i)^2 ≤ 9 := by
  have detail : ∀ j ∈ D.erase i, -1 ≤ S i j ∧ S i j ≤ 1 := by
    intro j hj
    have z := h.valid.2 i j (Ne.symm (mem_erase.mp hj).1)
    unfold Sign at z
    omega
  have upper := sum_le_sum (fun j hj => (detail j hj).2)
  have lower := sum_le_sum (fun j hj => (detail j hj).1)
  have u : (D.erase i).card=3 := by have := card_erase_add_one hi; omega
  simp only [sum_const,u,nsmul_eq_mul] at upper lower
  unfold cut
  rw [← sum_erase_add _ _ hi,h.diag,add_zero]
  push_cast at upper lower
  nlinarith

include a
private theorem outside (i : X) (hi : i ∉ D) :
    (4*(n:ℤ))^2 * (cut S D i)^2 ≤
      4 * ∑ p ∈ D, (transform S (loss S p) i)^2 := by
  let V (t : ℤ) := D.filter fun p => S i p=t
  have has (t : ℤ) (ht : Sign t) : 0 < (V t).card := by
    obtain ⟨p,u,v⟩ := some_hit h a four.ge hi ht
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨u,v⟩⟩
  have g := has 1 (Or.inr rfl)
  have k := has (-1) (Or.inl rfl)
  have split : (V 1).card + (V (-1)).card = 4 ∧
      cut S D i = ((V 1).card:ℤ) - (V (-1)).card := by
    have add (j : X) (hj : j ∈ D) :
        (if S i j = 1 then 1 else (0:ℕ)) + (if S i j = -1 then 1 else 0) = 1 := by
      rcases h.valid.2 i j (fun e => hi (e.symm ▸ hj)) with e|e <;> rw [e] <;> decide
    have sub (j : X) (hj : j ∈ D) :
        S i j = (if S i j = 1 then 1 else (0:ℤ)) - (if S i j = -1 then 1 else 0) := by
      rcases h.valid.2 i j (fun e => hi (e.symm ▸ hj)) with e|e <;> rw [e] <;> decide
    simp only [V,cut,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    constructor
    · rw [← sum_add_distrib,sum_congr rfl add,sum_const,four]
      decide
    · rw [← sum_sub_distrib]
      exact sum_congr rfl sub
  by_cases z : cut S D i = 0
  · rw [z]
    have v := sum_nonneg (s := D) (fun j _ => sq_nonneg (transform S (loss S j) i))
    nlinarith
  have choose : ∃ t, Sign t ∧ (V t).card=1 := by
    by_cases e : (V 1).card=1
    · exact ⟨1,Or.inr rfl,e⟩
    exact ⟨-1,Or.inl rfl,by omega⟩
  obtain ⟨t,ts,only⟩ := choose
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp only
  have m : p ∈ V t := by rw [hp];simp
  obtain ⟨mem,e⟩ := mem_filter.mp m
  have unique (j : X) (hj : j ∈ D) (u : S i j=t) : j=p := by
    have v : j ∈ V t := mem_filter.mpr ⟨hj,u⟩
    rwa [hp,mem_singleton] at v
  have s := single_le_sum (f := fun j => (transform S (loss S j) i)^2)
    (fun _ _ => sq_nonneg _) mem
  rw [scarce h a hi mem e unique] at s
  have w : (cut S D i)^2 = 4 := by
    rcases (show cut S D i=2 ∨ cut S D i= -2 by omega) with u|u <;> rw [u] <;> decide
  rw [w]
  rcases ts with rfl|rfl <;> nlinarith

theorem cut_upper {M : ℤ} (cap : ∀ p ∈ D, ∀ i, loss S p i ≤ M) :
    (4*(n:ℤ))^2 * (∑ i, (cut S D i)^2) ≤
      (4*(n:ℤ))^2 * 36 + 16 * ((4*n+1)*(M*(4*n))) := by
  have each (i : X) (_ : i ∈ univ) :
      (4*(n:ℤ))^2 * (cut S D i)^2 ≤
        (if i ∈ D then (4*(n:ℤ))^2 * 9 else 0) +
        4 * ∑ p ∈ D, (transform S (loss S p) i)^2 := by
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (boundary h four i hi) (sq_nonneg _))
        (mul_nonneg (by decide) (sum_nonneg (fun j _ => sq_nonneg _)))
    · rw [ite_eq_right hi,zero_add]
      exact outside h a four i hi
  have up := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,four,sum_comm] at up
  have v := sum_le_sum (fun p hp => energy h p (cap p hp))
  rw [sum_const,nsmul_eq_mul,four] at v
  push_cast at up v
  linarith

end Book.FourDeleted

/-! ## TrimObstruction -/

/-!
# A quantitative obstruction to trimming a regular witness

If deleting four points from order 4n+2 still gives a witness at order
4n−2 for the next smaller adjacent pair, some edge incident to a
deleted vertex has a deficit of at least n(n−2)/(7n+1) pages.
-/
namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X}

variable (h : Regular S (n+1)) (four : D.card=4)
include h four

theorem cut_lower {M : ℤ} (cap : ∀ p ∈ D, ∀ i ∈ D, loss S p i ≤ M) :
    4*(4*(n:ℤ)+1)-12*M ≤ ∑ i, (cut S D i)^2 := by
  have bound (p : X) (hp : p ∈ D) :
      4*(n:ℤ)+1-3*M ≤ ∑ j ∈ D, dot S p j := by
    have le := sum_le_sum (s := D.erase p) (fun j hj => cap p hp j (mem_of_mem_erase hj))
    have u : (D.erase p).card=3 := by have := card_erase_add_one hp; omega
    rw [sum_const,u,nsmul_eq_mul] at le
    have e : (∑ j ∈ D, loss S p j) ≤ (3:ℤ)*M := by
      rw [← sum_erase_add _ _ hp,zero h,add_zero]
      exact le
    simp only [loss,sum_sub_distrib,sum_ite_eq,ite_eq_left hp] at e
    have := h.size
    omega
  have eq : (∑ i, (cut S D i)^2) = ∑ j ∈ D, ∑ k ∈ D, dot S j k := by
    simp only [cut,pow_two,dot,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    rw [h.valid.1 i j,h.valid.1 i k]
    ring
  have z := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,four] at z
  rw [eq]
  push_cast at z
  linarith

theorem needed (a : Hits S D) {M : ℤ} (cap : ∀ p ∈ D, ∀ i, loss S p i ≤ M) :
    4*(n:ℤ)*(n-2 : ℤ) ≤ (7*n+1 : ℤ)*M := by
  have lo := cut_lower h four (fun p hp i _ => cap p hp i)
  have up := cut_upper h a four cap
  have z := (mul_le_mul_of_nonneg_left lo (sq_nonneg (4*(n:ℤ)))).trans up
  have hn : 0 < (n:ℤ) := by
    have := h.size
    have e := card_le_univ D
    omega
  apply le_of_mul_le_mul_left _ hn
  linarith only [z]

theorem large_loss (a : Hits S D) :
    ∃ p ∈ D, ∃ i, p ≠ i ∧
      4*(n:ℤ)*(n-2 : ℤ) ≤ (7*n+1 : ℤ)*loss S p i := by
  have sz := h.size
  have pos : 0 < n := by have := card_le_univ D; omega
  obtain ⟨p,hp⟩ := card_pos.mp (show D.card>0 by omega)
  have pick (x : X) : ∃ y : X, x ≠ y ∧ ∀ z, loss S x z ≤ loss S x y := by
    have v : (univ.erase x).Nonempty := by
      rw [← card_pos,card_erase_of_mem (mem_univ x),card_univ];omega
    obtain ⟨y,hy,top⟩ := (univ.erase x).exists_max_image (loss S x) v
    refine ⟨y,Ne.symm (mem_erase.mp hy).1,fun z => ?_⟩
    by_cases eq : z=x
    · rw [eq,zero h]
      exact nonneg h x y
    exact top z (mem_erase.mpr ⟨eq,mem_univ z⟩)
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice pick
  obtain ⟨q,hq,maxq⟩ := D.exists_max_image (fun x => loss S x (f x)) ⟨p,hp⟩
  exact ⟨q,hq,f q,(hf q).1,needed h four a (fun x hx y => ((hf x).2 y).trans (maxq x hx))⟩

end Book.FourDeleted

/-! ## TrimTile -/

/-!
# What must change when four vertices are removed

These statements concern induced restrictions with unchanged edge colours.
The remaining colouring need not have constant degrees. In particular no
tile of order 258 can produce the desired colouring on 254 vertices just
by deleting four vertices.
-/
namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X}

def keep (S : X → X → ℤ) (D : Finset X) (i j : {x // x ∉ D}) : Bool :=
  decide (S i.1 j.1=1)

private theorem tint (s : ℤ) (b : Bool) (eq : s=val b) : decide (s=1)=b := by
  subst s
  cases b <;> decide

private theorem survives {i j : X} (oi : i ∉ D) (oj : j ∉ D) (ne : i ≠ j)
    {b : Bool} (e : S i j=val b) (unhit : ∀ z ∈ D, S i z = S i j → S j z ≠ S i j)
    {k : ℕ} (size : k ≤ (pages S (S i j) i j).card) :
    Contains (keep S D) b k := by
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin k) (s := pages S (S i j) i j) (by simpa)
  have w (u : Fin k) : f u ≠ i ∧ f u ≠ j ∧ S i (f u)=S i j ∧ S j (f u)=S i j :=
    (mem_filter.mp (hf ⟨u,rfl⟩)).2
  let g : Fin k ↪ {x // x ∉ D} := ⟨fun u => ⟨f u,fun m =>
    unhit (f u) m (w u).2.2.1 (w u).2.2.2⟩,fun _ _ q => f.injective (congrArg Subtype.val q)⟩
  refine ⟨⟨i,oi⟩,⟨j,oj⟩,fun v => ne (congrArg Subtype.val v),tint _ _ e,g,fun u => ?_⟩
  obtain ⟨x,y,l,r⟩ := w u
  exact ⟨fun v => x (congrArg Subtype.val v),fun v => y (congrArg Subtype.val v),
    tint _ _ (l.trans e),tint _ _ (r.trans e)⟩

variable (h : Regular S (n+1))
include h

theorem hits_of_avoid (r : ¬ Contains (keep S D) false (n-1))
    (b : ¬ Contains (keep S D) true n) : Hits S D := by
  intro i oi j oj ne eq
  by_contra! bad
  have a := h.page_equation i j ne
  rw [eq] at a
  rcases h.valid.2 i j ne with e|e
  · apply r
    apply survives oi oj ne (b := false) e bad
    rw [ite_eq_right (by omega : S i j ≠ 1)] at a
    omega
  · apply b
    apply survives oi oj ne (b := true) e bad
    rw [ite_eq_left e] at a
    omega

theorem loss_obstruction (four : D.card=4)
    (r : ¬ Contains (keep S D) false (n-1)) (b : ¬ Contains (keep S D) true n) :
    ∃ p ∈ D, ∃ i, p ≠ i ∧
      4*(n:ℤ)*(n-2 : ℤ) ≤ (7*n+1 : ℤ)*loss S p i :=
  large_loss h four (hits_of_avoid h r b)

theorem close (four : D.card=4) {M : ℤ} (cap : ∀ p ∈ D, ∀ i, loss S p i ≤ M)
    (small : (7*n+1 : ℤ)*M < 4*(n:ℤ)*(n-2 : ℤ)) :
    Contains (keep S D) false (n-1) ∨ Contains (keep S D) true n := by
  by_contra! bad
  exact (not_lt_of_ge (needed h four (hits_of_avoid h bad.1 bad.2) cap)) small

theorem covered (four : D.card=4) {d : X → ℤ} (v : Cover S d) (large : 10 ≤ n) :
    Contains (keep S D) false (n-1) ∨ Contains (keep S D) true n := by
  apply close h four (M := 4)
  · intro p _ i
    by_cases e : p=i
    · subst p
      rw [zero h]
      decide
    rw [loss,ite_eq_right e,v.exact_products h p i e]
    rcases v.sign p with x|x <;> rcases v.sign i with y|y <;>
      rcases h.valid.2 p i e with z|z <;> rw [x,y,z] <;> decide
  have n10 : (10:ℤ) ≤ n := by omega
  nlinarith

omit h in
theorem no_tile {C : X → X → ℤ} (a : Board.Tile C) (sz : Fintype.card X = 4*n+2)
    (four : D.card=4) (large : 10 ≤ n) :
    Contains (keep C D) false (n-1) ∨ Contains (keep C D) true n := by
  let K := put C (fun i => -C i i)
  have reg : Regular K (n+1) := Saturation.erase a (by omega)
  have cv : Cover K (fun i => C i i) := by
    apply (cover_iff_tile reg).mpr
    have eq : put K (fun i => C i i) = C := by
      funext i j
      by_cases u : i=j
      · subst j
        simp [K,put]
      · simp [K,put,u]
    rwa [eq]
  have tr (b : Bool) (k : ℕ) (z : Contains (keep K D) b k) :
      Contains (keep C D) b k := by
    have key (i j : {x // x ∉ D}) (ne : i ≠ j) : keep C D i j = keep K D i j := by
      have e : i.val ≠ j.val := fun u => ne (Subtype.ext u)
      simp [keep,K,put,e]
    obtain ⟨i,j,ne,e,f,w⟩ := z
    refine ⟨i,j,ne,(key i j ne).trans e,f,fun t => ?_⟩
    obtain ⟨x,y,u,v⟩ := w t
    exact ⟨x,y,(key _ _ x.symm).trans u,(key _ _ y.symm).trans v⟩
  exact (covered reg four cv large).imp (tr _ _) (tr _ _)

omit h in
theorem at_64 {C : X → X → ℤ} (a : Board.Tile C) (sz : Fintype.card X = 258)
    (four : D.card=4) :
    Contains (keep C D) false 63 ∨ Contains (keep C D) true 64 :=
  no_tile (n := 64) a sz four (by decide)

omit h in
theorem regular_64 (h : Regular S 65) (four : D.card=4)
    (r : ¬ Contains (keep S D) false 63) (b : ¬ Contains (keep S D) true 64) :
    ∃ p ∈ D, ∃ i, p ≠ i ∧
      (pages S (S p i) p i).card + 9 + (if S p i=1 then 1 else 2) ≤ 65 := by
  obtain ⟨p,hp,i,e,z⟩ := loss_obstruction (n := 64) h four r b
  refine ⟨p,hp,i,e,?_⟩
  rw [loss,ite_eq_right e,h.page_equation p i e] at z
  split <;> split at z <;> omega

end Book.FourDeleted
