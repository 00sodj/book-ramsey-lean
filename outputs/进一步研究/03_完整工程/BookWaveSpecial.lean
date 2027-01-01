import BookRamsey
import BookWaveRoots
import BookWaveMoments

/-! ## PageTrace -/

/-!
# Gram products and diagonal sums in the frequency matrices
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] {r : Z → G}
    (F : Frame r X) {M : X → X → ℤ}

theorem shifted_slice (h : Symmetry G M) (t u : Z) (k j : I) :
    (∑ v : Z, χ (t*v)*(M (F.e (k,u)) (F.e (j,v)) : Closure))=
      χ (t*u)*slice F M t k j := by
  symm
  rw [slice_apply,mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft u)
  intro v
  have m := h (r u) (F.e (k,0)) (F.e (j,v))
  rw [F.shift,F.shift,add_zero] at m
  change _=χ (t*(u+v))*(M (F.e (k,u)) (F.e (j,u+v)) : Closure)
  rw [m,mul_add,add,mul_assoc]
  rfl

def diagonal_sum (M : X → X → ℤ) (t : Z) := ∑ i : I, M (base F i) (F.e (i,t))

theorem trace_slice (M : X → X → ℤ) (t : Z) :
    (slice F M t).trace=coeff (fun v => (diagonal_sum F M v : Closure)) t := by
  simp only [Matrix.trace,Matrix.diag_apply,slice_apply,coeff,diagonal_sum,Int.cast_sum,mul_sum]
  rw [sum_comm]

theorem flat_coeff (v : Z → ℤ) (a : Closure)
    (h : ∀ t : Z, t ≠ 0 → coeff (fun y => (v y : Closure)) t=a) (t : Z) (nt : t ≠ 0) :
    (71:Closure)*v t=coeff (fun y => (v y : Closure)) 0 - a := by
  let f : Seq := fun y => (v y : Closure)
  have e (i : Z) : χ (i*(-t))*coeff f i=χ (i*(-t))*a+
      (if i=0 then coeff f 0-a else 0) := by
    by_cases u : i=0
    · simp [u,zero]
    simp only [u,ite_false,add_zero]
    rw [show coeff f i=a from h i u]
  have z := invert f t
  simp_rw [e] at z
  rw [sum_add_distrib,← sum_mul,total,ite_eq_right (neg_ne_zero.mpr nt),zero_mul,
    zero_add,sum_ite_eq',ite_eq_left (mem_univ _)] at z
  exact z.symm

variable [Fintype X]

theorem slice_square (h : Symmetry G M) (sym : ∀ x y, M x y=M y x) (t : Z) :
    (slice F M t)^2=slice F (dot M) t := by
  ext i j
  rw [pow_two,Matrix.mul_apply,slice_apply]
  have e (v : Z) : (dot M (base F i) (F.e (j,v)) : Closure)=
      ∑ k : I, ∑ u : Z, (M (base F i) (F.e (k,u)) : Closure)*M (F.e (k,u)) (F.e (j,v)) := by
    rw [dot,← Equiv.sum_comp F.e (fun x => M (base F i) x*M (F.e (j,v)) x),
      Fintype.sum_prod_type,Int.cast_sum]
    simp only [Int.cast_sum,Int.cast_mul]
    exact sum_congr rfl (fun k _ => sum_congr rfl (fun u _ => by rw [sym (F.e (j,v))]))
  simp_rw [e,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (v : Z) (k : I) =>
    ∑ u : Z, χ (t*v)*((M (base F i) (F.e (k,u)) : Closure)*M (F.e (k,u)) (F.e (j,v))))]
  apply sum_congr rfl
  intro k _
  rw [slice_apply,sum_mul,sum_comm]
  apply sum_congr rfl
  intro u _
  simp_rw [mul_left_comm _ (M (base F i) (F.e (k,u)) : Closure),← mul_sum,
    shifted_slice F h]
  ring

theorem flat_diagonal (sz : Fintype.card X=284) (h : Symmetry G M) {s : ℤ}
    (rowM : ∀ x, row M x=s) (sym : ∀ x y, M x y=M y x)
    (large : Large G X) (t : Z) (nt : t ≠ 0) :
    diagonal_sum F M t=diagonal_sum F M 1 := by
  let a := (slice F M 1).trace
  have k (u : Z) (nu : u ≠ 0) :
      coeff (fun v => (diagonal_sum F M v : Closure)) u=a := by
    rw [← trace_slice F M u,Matrix.trace_eq_sum_roots_charpoly,
      common F sz h rowM sym large u nu,← Matrix.trace_eq_sum_roots_charpoly]
  apply Int.cast_injective (α := Closure)
  apply mul_left_cancel₀ (by norm_num : (71:Closure) ≠ 0)
  exact (flat_coeff _ a k t nt).trans (flat_coeff _ a k 1 one_ne_zero).symm

end
end Book.PageParity.Wave

/-! ## PageBlock -/

/-!
# Integral block sums, their squares and their bounds
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] {r : Z → G} (F : Frame r X)

theorem block_sym {M : X → X → ℤ} (h : Symmetry G M)
    (sym : ∀ x y, M x y=M y x) (i j : I) :
    block F M i j=block F M j i := by
  apply Fintype.sum_equiv (Equiv.neg Z)
  intro u
  rw [across F h,sym]
  rfl

variable [Fintype X]

theorem block_row {M : X → X → ℤ} {s : ℤ} (h : ∀ x, row M x=s) (i : I) :
    row (block F M) i=s := by
  have e := h (base F i)
  rw [row,← Equiv.sum_comp F.e (M (base F i)),Fintype.sum_prod_type] at e
  exact e

theorem block_dot {M : X → X → ℤ} (h : Symmetry G M)
    (sym : ∀ x y, M x y=M y x) (i j : I) :
    dot (block F M) i j=block F (dot M) i j := by
  apply Int.cast_injective (α := Closure)
  rw [dot,Int.cast_sum,← slice_zero,← slice_square F h sym,pow_two,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul,slice_zero,slice_zero,block_sym F h sym k j]

variable (D : Data G X)
abbrev B := block F D.M
abbrev U := block F D.W

theorem gram_rows (i j : I) :
    dot (B F D) i j+4*U F D i j=if i=j then H D.d else 0 := by
  rw [B,block_dot F D.invM D.symM,U,block,block,mul_sum,← sum_add_distrib]
  simp_rw [D.gram]
  by_cases h : i=j <;> simp [base,h]

theorem nonnegative (i j : I) : 0 ≤ U F D i j :=
  sum_nonneg (fun _ _ => D.nonneg _ _)

theorem row_norm (i : I) : dot (B F D) i i ≤ H D.d := by
  have a := gram_rows F D i i
  rw [ite_eq_left rfl] at a
  have b := nonnegative F D i i
  omega

theorem entry_bound (i j : I) : -20 ≤ B F D i j ∧ B F D i j ≤ 20 := by
  have a := (limits D.d D.odd D.low D.high).2.2.2.2
  have h : B F D i j*B F D i j ≤ 404 := by
    apply le_trans _ ((row_norm F D i).trans a)
    exact single_le_sum (fun k _ => mul_self_nonneg (B F D i k)) (mem_univ j)
  constructor
  · by_contra! e
    have k : B F D i j ≤ -21 := by omega
    nlinarith
  by_contra! e
  have k : 21 ≤ B F D i j := by omega
  nlinarith

omit [Fintype X] in
theorem trace_sum (A : X → X → ℤ) :
    (∑ i, block F A i i)=∑ v, diagonal_sum F A v := by
  unfold block diagonal_sum
  rw [sum_comm]

omit [Fintype X] in
theorem trace_bound (A : X → X → ℤ) (m : ℤ) (l : ∀ i, -m ≤ block F A i i)
    (u : ∀ i, block F A i i ≤ m) :
    -4*m ≤ ∑ i, block F A i i ∧ (∑ i, block F A i i) ≤ 4*m := by
  constructor
  · calc
      _ = ∑ _ : I, -m := by simp [I]
      _ ≤ _ := sum_le_sum (fun i _ => l i)
  calc
    _ ≤ ∑ _ : I, m := sum_le_sum (fun i _ => u i)
    _ = _ := by simp [I]

theorem diag_W (i : I) : U F D i i ≤ V D.d := by
  have e := block_row F D.rowW i
  rw [← e]
  exact single_le_sum (fun j _ => nonnegative F D i j) (mem_univ i)

end
end Book.PageParity.Wave

/-! ## PageRootChoice -/

/-!
# The row sum must occur among the four nonzero-frequency roots
-/
namespace Book.PageParity.Wave
open Book.PageParity.Char (Closure)
noncomputable section

structure Conditions (A B : Four Closure) (d k : ℤ) : Prop where
  lo : -11 ≤ d
  hi : d ≤ 7
  odd : d%2=1
  low : 0 ≤ k
  high : k ≤ 4
  bound : 70*k ≤ 279-3*d^2-8*d
  tr : A.trace=(4:Closure)*d
  same : B.trace=A.trace
  tr2 : (A^2).trace=4*(H d : Closure)-280*k
  same2 : k=0 → (B^2).trace=(A^2).trace
  integral : ∃ m : ℤ, (m:Closure)=A.charpoly.eval (2*(d:Closure)+3)

variable {A B : Four Closure} {d k : ℤ}

theorem force_two (h : Conditions A B d k) (x z : Closure)
    (a : A.charpoly.roots={(S d:Closure),x,x,z})
    (b : x ∈ B.charpoly.roots) (c : z ∈ B.charpoly.roots) :
    (S d:Closure) ∈ B.charpoly.roots := by
  obtain ⟨m,hm⟩ := h.integral
  have e := (first_moment a).symm.trans h.tr
  have f := (second_moment a).symm.trans h.tr2
  rw [root_eval a] at hm
  unfold S at e f hm
  unfold H at f
  push_cast at e f hm
  have u : 2*x+z=2*d-2 := by linear_combination e
  have v : 2*x^2+z^2=1128-8*d-280*k := by linear_combination f
  have w : (m:Closure)=(2*d+3-x)^2*(2*d+3-z) := by rw [hm]; ring
  rcases repeated d k m h.lo h.hi h.odd h.low h.high h.bound x z u v w with ⟨q,ne⟩|q
  · obtain ⟨y,t,r⟩ := second_pair _ (root_card B) x z b c ne
    have one := (first_moment r).symm.trans (h.same.trans (first_moment a))
    have two := (second_moment r).symm.trans ((h.same2 q).trans (second_moment a))
    have eq : ((S d:Closure)-y)*((S d:Closure)-t)=0 := by
      linear_combination (y+t+x-(S d:Closure))/2 * one - (1/2)*two
    rw [r]
    rcases mul_eq_zero.mp eq with f|f
    · simp [sub_eq_zero.mp f]
    simp [sub_eq_zero.mp f]
  have t : (S d:Closure)=x := by rw [q]; simp [S]
  rwa [t]

theorem force_one (h : Conditions A B d k) (x y z : Closure)
    (a : A.charpoly.roots={(S d:Closure),x,y,z})
    (b : x ∈ B.charpoly.roots) (c : y ∈ B.charpoly.roots) (v : z ∈ B.charpoly.roots) :
    (S d:Closure) ∈ B.charpoly.roots := by
  by_cases e : x=y
  · subst y
    exact force_two h x z a b v
  by_cases f : z=x
  · subst z
    apply force_two h x y _ b c
    rw [a]
    exact congrArg (fun t => (S d:Closure) ::ₘ x ::ₘ t) (Multiset.cons_swap _ _ _)
  by_cases g : z=y
  · subst z
    apply force_two h y x _ c b
    rw [a]
    exact congrArg (fun t => (S d:Closure) ::ₘ t)
      ((Multiset.cons_swap x y {y}).trans
        (congrArg (fun t => y ::ₘ t) (Multiset.cons_swap x y 0)))
  obtain ⟨w,r⟩ := third_pair _ (root_card B) x y z b c v e f g
  have one := (first_moment r).symm.trans (h.same.trans (first_moment a))
  have p : (S d:Closure)=w := by linear_combination -one
  rw [r,p]
  simp

end
end Book.PageParity.Wave

/-! ## PageTraceValues -/

/-!
# Traces at frequency zero and at all other frequencies
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] {r : Z → G} (F : Frame r X)

theorem trace_total (A : X → X → ℤ) {h k : ℤ} (zero : diagonal_sum F A 0=h)
    (off : ∀ t, t ≠ 0 → diagonal_sum F A t=k) :
    (∑ i, block F A i i)=h+70*k := by
  rw [trace_sum]
  have e (t : Z) : diagonal_sum F A t=(if t=0 then h-k else 0)+k := by
    by_cases a : t=0
    · rw [a,zero,ite_eq_left rfl,sub_add_cancel]
    rw [off _ a,ite_eq_right a,zero_add]
  simp_rw [e]
  simp [sum_add_distrib,Z,ZMod.card]
  ring

theorem trace_values (A : X → X → ℤ) {h k : ℤ} (z : diagonal_sum F A 0=h)
    (off : ∀ t, t ≠ 0 → diagonal_sum F A t=k) :
    (slice F A 0).trace=(h:Closure)+70*k ∧ (slice F A 1).trace=(h:Closure)-k := by
  constructor
  · simp only [Matrix.trace,Matrix.diag_apply,slice_zero,← Int.cast_sum,trace_total F A z off]
    push_cast
    rfl
  rw [trace_slice]
  have e (t : Z) : χ (1*t)*(diagonal_sum F A t:Closure)=
      (if t=0 then (h:Closure)-k else 0)+χ (1*t)*k := by
    by_cases a : t=0
    · rw [a,z,ite_eq_left rfl,mul_zero,zero,one_mul,one_mul,sub_add_cancel]
    rw [off _ a,ite_eq_right a,zero_add]
  unfold coeff
  simp_rw [e]
  rw [sum_add_distrib,show (∑ t : Z, χ (1*t)*(k:Closure))=0 from
    constant_coeff (k:Closure) 1 one_ne_zero]
  simp

variable [Fintype X] (D : Data G X)

theorem trace_M (large : Large G X) :
    (slice F D.M 0).trace=4*(D.d:Closure) ∧
    (slice F D.M 1).trace=(slice F D.M 0).trace := by
  let v := diagonal_sum F D.M 1
  have z : diagonal_sum F D.M 0=4*D.d := by simp [diagonal_sum,base,D.diag,I]
  have off (t : Z) (nt : t ≠ 0) : diagonal_sum F D.M t=v :=
    flat_diagonal F D.size D.invM D.rowM D.symM large t nt
  have a := trace_bound F D.M 20 (fun i => (entry_bound F D i i).1)
    (fun i => (entry_bound F D i i).2)
  rw [trace_total F D.M z off] at a
  have ev : v%2=0 := by
    have odd (i : I) : D.M (base F i) (F.e (i,1))%2=1 := by
      rcases D.off (base F i) (F.e (i,1)) (by simp [base]) with h|h <;> omega
    unfold v diagonal_sum
    change (∑ i : Fin 4, D.M (base F i) (F.e (i,1)))%2=0
    rw [Fin.sum_univ_four]
    have h0 := odd 0
    have h1 := odd 1
    have h2 := odd 2
    have h3 := odd 3
    omega
  have low := D.low
  have hi := D.high
  have e : v=0 := by omega
  obtain ⟨u,w⟩ := trace_values F D.M z off
  simp [e,u,w]

theorem trace_gram (large : Large G X) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 4 ∧ 70*k ≤ 279-3*D.d^2-8*D.d ∧
      ((slice F D.M 0)^2).trace=4*(H D.d:Closure)-280*k ∧
      (k=0 → ((slice F D.M 1)^2).trace=((slice F D.M 0)^2).trace) := by
  let k := diagonal_sum F D.W 1
  have z : diagonal_sum F D.W 0=0 := by simp [diagonal_sum,base,D.zeroW]
  have off (t : Z) (nt : t ≠ 0) : diagonal_sum F D.W t=k :=
    flat_diagonal F D.size D.invW D.rowW D.symW large t nt
  have lo : 0 ≤ k := sum_nonneg (fun _ _ => D.nonneg _ _)
  have ub := trace_bound F D.W (V D.d) (fun i => by
    have h := (limits D.d D.odd D.low D.high).2.1
    exact (neg_nonpos.mpr h.le).trans (nonnegative F D i i)) (diag_W F D)
  rw [trace_total F D.W z off] at ub
  have ⟨eq,_,hi,_⟩ := limits D.d D.odd D.low D.high
  refine ⟨k,lo,by omega,?_,?_⟩
  · unfold H S at eq
    nlinarith [ub.2]
  have e (t : Z) : diagonal_sum F (dot D.M) t+4*diagonal_sum F D.W t=
      if t=0 then 4*H D.d else 0 := by
    unfold diagonal_sum
    rw [mul_sum,← sum_add_distrib]
    simp_rw [D.gram]
    by_cases n : t=0
    · simp [n,base,I]
    simp [n,base,Ne.symm n]
  have g : diagonal_sum F (dot D.M) 0=4*H D.d := by simpa [z] using e 0
  have a (t : Z) (n : t ≠ 0) : diagonal_sum F (dot D.M) t= -4*k := by
    have b := e t
    rw [off t n,ite_eq_right n] at b
    omega
  obtain ⟨u,v⟩ := trace_values F (dot D.M) g a
  rw [slice_square F D.invM D.symM,slice_square F D.invM D.symM,u,v]
  push_cast
  constructor
  · ring
  intro q
  rw [q]
  push_cast
  ring

end
end Book.PageParity.Wave

/-! ## PageFullRoot -/

/-!
# A nonprincipal eigenvector for the row sum
-/
namespace Book.PageParity.Wave
open Module Module.End Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
    {r : Z → G} (F : Frame r X) (D : Data G X)

theorem slice_integral :
    ∃ m : ℤ, (m:Closure)=(slice F D.M 0).charpoly.eval (2*(D.d:Closure)+3) := by
  let A : Four ℤ := Matrix.of (B F D)
  let f := Int.castRingHom Closure
  have e : slice F D.M 0=A.map f := by
    ext i j
    exact slice_zero F D.M i j
  refine ⟨A.charpoly.eval (2*D.d+3),?_⟩
  rw [e,Matrix.charpoly_map,show 2*(D.d:Closure)+3=f (2*D.d+3) by simp [f],
    Polynomial.eval_map_apply]
  rfl

theorem full_root (large : Large G X) (ctrl : Control r X) :
    (S D.d:Closure) ∈ (slice F D.M 1).charpoly.roots := by
  obtain ⟨tr,same⟩ := trace_M F D large
  obtain ⟨k,lo,hi,h,t2,s2⟩ := trace_gram F D large
  have cond : Conditions (slice F D.M 0) (slice F D.M 1) D.d k :=
    ⟨D.low,D.high,D.odd,lo,hi,h,tr,same,t2,s2,slice_integral F D⟩
  have reg (i : I) : (∑ j, slice F D.M 0 i j)=(S D.d:Closure) := by
    simp only [slice_zero,← Int.cast_sum]
    exact congrArg (Int.cast (R:=Closure)) (block_row F D.rowM i)
  have sym (i j : I) : slice F D.M 0 i j=slice F D.M 0 j i := by
    rw [slice_zero,slice_zero,block_sym F D.invM D.symM]
  obtain ⟨L,e,g⟩ := cut _ _ reg sym
  have p (a : Closure) (ha : a ∈ L) : a ∈ (slice F D.M 1).charpoly.roots := by
    obtain ⟨f,hf,n⟩ := g a ha
    apply reaches_one F D.size D.invM D.rowM D.symM large ctrl a (expand F 0 f)
      ((expand_eigen F D.M D.invM _ _ _).mpr hf)
    intro u
    apply n
    intro i j
    simpa only [expand_base] using u (base F i) (base F j)
  have c := root_card (slice F D.M 0)
  rw [e,Multiset.card_cons] at c
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp (show L.card=3 by omega)
  exact force_one cond x y z e (p x (by simp)) (p y (by simp)) (p z (by simp))

include F in
theorem special (large : Large G X) (ctrl : Control r X) :
    ∃ f : Space X, f ≠ 0 ∧ f ∈ (operator D.M).eigenspace (S D.d:Closure) ∧
      ∀ (t : Z) x, f (r t • x)=χ t*f x := by
  have h := (root_iff _ _).mp (full_root F D large ctrl)
  obtain ⟨v,m,n⟩ := h.exists_hasEigenvector
  refine ⟨expand F 1 v,(expand_ne_zero F 1 v).mpr n,
    (expand_eigen F D.M D.invM _ _ _).mpr m,fun t x => ?_⟩
  obtain ⟨⟨i,u⟩,rfl⟩ := F.e.surjective x
  rw [F.shift,expand_apply,expand_apply,one_mul,one_mul,add,mul_assoc]

end
end Book.PageParity.Wave
