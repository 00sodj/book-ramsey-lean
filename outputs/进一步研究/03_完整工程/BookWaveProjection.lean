import BookRamsey
import BookWaveFibre

/-! ## PageQuartet -/

/-!
# Four points carrying a symmetric regular weight
-/
namespace Book.PageParity.Wave
open Finset MulAction
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

structure Quad (G : Type) [Group G] [MulAction G X] (f : Space X) (x y z w : X) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w
  points : fibre G f x={x,y,z,w}

variable {f : Space X} {x y z w : X}

theorem quad_of_card (h : (fibre G f x).card=4) :
    ∃ y z w, Quad G f x y z w := by
  have a : ((fibre G f x).erase x).card=3 := by
    rw [card_erase_of_mem (self_mem f x),h]
  obtain ⟨y,z,w,yz,yw,zw,q⟩ := card_eq_three.mp a
  have ne (i : X) (m : i ∈ ({y,z,w} : Finset X)) : x ≠ i :=
    Ne.symm (mem_erase.mp (show i ∈ (fibre G f x).erase x from q.symm ▸ m)).1
  refine ⟨y,z,w,ne y (by simp),ne z (by simp),ne w (by simp),yz,yw,zw,?_⟩
  rw [← q,insert_erase (self_mem f x)]

theorem Quad.swap (q : Quad G f x y z w) : Quad G f x z y w := by
  refine ⟨q.xz,q.xy,q.xw,q.yz.symm,q.zw,q.yw,?_⟩
  rw [q.points]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

theorem Quad.last (q : Quad G f x y z w) : Quad G f x w y z := by
  refine ⟨q.xw,q.xy,q.xz,q.yw.symm,q.zw.symm,q.yz,?_⟩
  rw [q.points]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

theorem Quad.total (q : Quad G f x y z w) (A : X → ℤ) :
    (∑ i ∈ fibre G f x,A i)=A x+(A y+(A z+A w)) := by
  simp [q.points,q.xy,q.xz,q.xw,q.yz,q.yw,q.zw]

variable (D : Data G X)

theorem Quad.pairs (q : Quad G f x y z w) (h : Harmonic D f) :
    D.W y z=D.W x w ∧ D.W y w=D.W x z ∧ D.W z w=D.W x y := by
  have a (v : X) (m : v ∈ fibre G f x) :
      D.W v x+(D.W v y+(D.W v z+D.W v w))=V D.d := by
    rw [← q.total (D.W v),fibre_same m,mass D h]
  have e := a x (self_mem f _)
  have u := a y (by simp [q.points])
  have v := a z (by simp [q.points])
  have w' := a w (by simp [q.points])
  rw [D.zeroW] at e
  rw [D.zeroW,D.symW y x] at u
  rw [D.zeroW,D.symW z x,D.symW z y] at v
  rw [D.zeroW,D.symW w x,D.symW w y,D.symW w z] at w'
  omega

theorem dot_fibre (h : Harmonic D f) (i j : X) :
    dot D.W i j=∑ k ∈ fibre G f i, D.W i k*D.W j k := by
  symm
  apply sum_subset (subset_univ _)
  intro k _ n
  rw [show D.W i k=0 from by_contradiction (fun e => n (support D h i k e)),zero_mul]

theorem dot_away (h : Harmonic D f) (i j : X) (n : j ∉ fibre G f i) : dot D.W i j=0 := by
  rw [dot_fibre D h]
  apply sum_eq_zero
  intro k hk
  have e : D.W j k=0 := by
    by_contra bad
    apply n
    rw [fibre_same hk,← fibre_same (support D h j k bad)]
    exact self_mem _ _
  rw [e,mul_zero]

theorem QQ (f : Space X) (a : ℤ) (h : ∀ i, ((fibre G f i).card:ℤ)=a) :
    Q G f*Q G f=a • Q G f := by
  ext i j
  rw [Q_mul]
  have e (z : X) (m : z ∈ fibre G f j) : Q G f i z=Q G f i j := by
    rw [Q_sym f i z,Q_sym f i j]
    simp [Q,fibre_same m]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,h,Matrix.smul_apply,smul_eq_mul]

theorem Q_commutes (f : Space X) (h : mat D.M*Q G f=S D.d • Q G f) :
    Commute (mat D.M) (Q G f) := by
  have m : (mat D.M).transpose=mat D.M := Matrix.ext (fun i j => D.symM j i)
  have q : (Q G f).transpose=Q G f := Matrix.ext (fun i j => Q_sym _ j i)
  have e := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,q,m,Matrix.transpose_smul,q] at e
  exact h.trans e.symm

end
end Book.PageParity.Wave

/-! ## PageProjection -/

/-!
# An obstruction from the trace of a scaled projection
-/
namespace Book.PageParity.Wave
open Matrix
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

private theorem no_trace (A R : Matrix X X Closure) (a : A.trace= -568)
    (r : R.trace=852) (aa : A*A=(96:Closure) • R) (ar : A*R=(4:Closure) • A)
    (ra : R*A=(4:Closure) • A) (rr : R*R=(4:Closure) • R) : False := by
  obtain ⟨t,h⟩ := IsAlgClosed.exists_pow_nat_eq (24:Closure) (by decide : 0 < 2)
  let T := A+t • R
  have sq : T*T=(8*t) • T := by
    unfold T
    rw [add_mul,mul_add,mul_add,aa,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,ar,ra,rr,smul_add]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination -4*(R i j)*h
  have e : T.toLin'*T.toLin'=(8*t) • T.toLin' := by
    rw [Module.End.mul_eq_comp,← Matrix.toLin'_mul,sq,map_smul]
  let k := Module.finrank Closure T.toLin'.range
  have w : T.trace=8*t*k := by
    rw [← Matrix.trace_toLin'_eq]
    exact Char.trace_scaled T.toLin' (8*t) e
  rw [show T=A+t • R from rfl,trace_add,trace_smul,a,r,smul_eq_mul] at w
  have z : (568:Closure)=t*(852-8*k) := by linear_combination -w
  have q : (568:ℤ)^2=24*(852-8*(k:ℤ))^2 := by
    apply Int.cast_injective (α := Closure)
    push_cast
    rw [show (322624:Closure)=568^2 by norm_num,z,mul_pow,h]
  have d : (24:ℤ) ∣ 568^2 := ⟨_,q⟩
  exact (by decide : ¬ (24:ℤ) ∣ 568^2) d

theorem projection (A R : Matrix X X ℤ) (a : A.trace= -568)
    (r : R.trace=852) (aa : A*A=(96:ℤ) • R) (ar : A*R=(4:ℤ) • A)
    (ra : R*A=(4:ℤ) • A) (rr : R*R=(4:ℤ) • R) : False := by
  let f := Int.castRingHom Closure
  let φ : Matrix X X ℤ →+* Matrix X X Closure := f.mapMatrix
  have tr (B : Matrix X X ℤ) : (φ B).trace=(B.trace:Closure) :=
    (AddMonoidHom.map_trace f B).symm
  have scale (B : Matrix X X ℤ) (n : ℤ) : φ (n • B)=(n:Closure) • φ B := by
    rw [map_zsmul]
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,zsmul_eq_mul,smul_eq_mul]
  apply no_trace (φ A) (φ R)
  · rw [tr,a]; norm_num
  · rw [tr,r]; norm_num
  · rw [← map_mul,aa,scale]; norm_num
  · rw [← map_mul,ar,scale]; norm_num
  · rw [← map_mul,ra,scale]; norm_num
  rw [← map_mul,rr,scale]; norm_num

end
end Book.PageParity.Wave

/-! ## PageUniform -/

/-!
# The case of three equal weights inside each block
-/
namespace Book.PageParity.Wave
open Finset MulAction
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] (D : Data G X)
    {f : Space X}

theorem uniform_bad (diag : D.d= -3)
    (sq : Q G f*Q G f=(4:ℤ) • Q G f)
    (h : mat D.M*Q G f=S D.d • Q G f)
    (u : mat D.W=(23:ℤ) • (Q G f-1)) : False := by
  let A := mat D.M
  let R := Q G f
  have q : R*A=S D.d • R := (Q_commutes D f h).eq.symm.trans h
  have a : A.trace= -852 := by
    simp [A,mat,Matrix.trace,D.diag,diag,D.size]
  have r : R.trace=284 := by
    simp [R,Q,Matrix.trace,self_mem,D.size]
  have g := gram_matrix D
  rw [u,diag,show H (-3)=292 by decide] at g
  rw [diag,show S (-3)= -4 by decide] at h q
  change A*R=(-4:ℤ) • R at h
  change R*A=(-4:ℤ) • R at q
  change R*R=(4:ℤ) • R at sq
  have aa : A*A=(292:ℤ) • (1 : Matrix X X ℤ) - (4:ℤ) • ((23:ℤ) • (R-1)) :=
    eq_sub_of_add_eq g
  apply projection (A+R) ((4:ℤ) • (1 : Matrix X X ℤ)-R)
  · rw [Matrix.trace_add,a,r]
    decide
  · rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,D.size,r,smul_eq_mul]
    decide
  · rw [add_mul,mul_add,mul_add,aa,h,q,sq]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  · rw [add_mul,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,mul_one,h,sq]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  · rw [sub_mul,mul_add R,smul_mul_assoc,one_mul,q,sq]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  rw [sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,mul_one,sq,sub_self,sub_zero]

variable [IsPretransitive G X]

theorem uniform (x y z w : X) (q : Quad G f x y z w) (h : Harmonic D f)
    (mq : mat D.M*Q G f=S D.d • Q G f)
    (a : D.W x y=D.W x z) (b : D.W x y=D.W x w) : False := by
  have m := congrArg (fun T : Matrix X X ℤ => T x x) mq
  change (mat D.M*Q G f) x x=(S D.d)*Q G f x x at m
  rw [Q_mul,q.total,show Q G f x x=1 by simp [Q,self_mem],mul_one] at m
  change D.M x x+(D.M x y+(D.M x z+D.M x w))=S D.d at m
  rw [D.diag,S] at m
  have d : -5 ≤ D.d ∧ D.d ≤ 1 := by
    have a := D.off x y q.xy
    have b := D.off x z q.xz
    have c := D.off x w q.xw
    omega
  have t := mass D h x
  rw [q.total,D.zeroW,← a,← b] at t
  have odd := D.odd
  have e : D.d= -3 ∧ D.W x y=23 := by
    rcases show D.d= -5 ∨ D.d= -3 ∨ D.d= -1 ∨ D.d=1 by omega with k|k|k|k <;>
      rw [k] at t <;> norm_num [V,S,H] at t <;> omega
  have card (i : X) : ((fibre G f i).card:ℤ)=4 := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G x i
    rw [fibre_shift,card_map,q.points]
    simp [q.xy,q.xz,q.xw,q.yz,q.yw,q.zw]
  apply uniform_bad D e.1 (QQ f 4 card) mq
  ext i j
  obtain ⟨g,rfl⟩ := exists_smul_eq G x i
  obtain ⟨v,rfl⟩ := (MulAction.toPerm g).surjective j
  change D.W (g • x) (g • v)=23*(Q G f (g • x) (g • v)-(1 : Matrix X X ℤ) (g • x) (g • v))
  rw [D.invW,Q_inv,Matrix.one_apply,(MulAction.injective g).eq_iff]
  by_cases u : v ∈ fibre G f x
  · rw [show Q G f x v=1 by simp [Q,u]]
    rw [q.points] at u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl|rfl|rfl
    · simp [D.zeroW]
    · rw [ite_eq_right q.xy,e.2]; decide
    · rw [ite_eq_right q.xz,← a,e.2]; decide
    rw [ite_eq_right q.xw,← b,e.2]; decide
  have n : x ≠ v := by intro e; subst v; exact u (self_mem _ _)
  have c : D.W x v=0 := by_contradiction (fun p => u (support D h x v p))
  simp [Q,u,n,c]

end
end Book.PageParity.Wave

/-! ## PagePairWeight -/

/-!
# A distinguished matching on the four-element blocks
-/
namespace Book.PageParity.Wave
open Finset MulAction
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] [IsPretransitive G X]
    (D : Data G X) {f : Space X}

theorem pair_bad (rig : Rigid G D.M) (h : Harmonic D f) (x : X)
    (card : (fibre G f x).card=2) : False := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show ((fibre G f x).erase x).card=1 by
    rw [card_erase_of_mem (self_mem f x),card])
  have n (z : X) : z ∈ (fibre G f x).erase x ↔ z=y := by rw [e,mem_singleton]
  have xy := ((mem_erase.mp ((n y).mpr rfl)).1).symm
  have d := mass D h x
  rw [← add_sum_erase _ _ (self_mem f x),e,sum_singleton,D.zeroW,zero_add] at d
  have pos := (limits D.d D.odd D.low D.high).2.1
  apply no_match D rig (mat D.W) D.symW D.invW (commutes D) x y xy
    (show D.W x y ≠ 0 by omega)
  intro z nz
  by_cases v : z=x
  · subst z
    exact D.zeroW x
  change D.W x z=0
  by_contra a
  exact nz ((n z).mp (mem_erase.mpr ⟨v,support D h _ _ a⟩))

theorem special_weight (rig : Rigid G D.M) (h : Harmonic D f)
    (mq : mat D.M*Q G f=S D.d • Q G f)
    (x y z w : X) (q : Quad G f x y z w)
    (ne : D.W x y ≠ D.W x z) (nn : D.W x y ≠ D.W x w) : False := by
  let a := D.W x y
  let b := D.W x z
  let c := D.W x w
  let m := 2*a*(b+c)
  let n := a^2+b^2+c^2-m
  let T := mat D.W
  let R := T*T+(2*a) • T - n • (1 : Matrix X X ℤ) - m • Q G f
  have com : Commute (mat D.M) R :=
    ((((commutes D).mul_right (commutes D)).add_right ((commutes D).smul_right _)).sub_right
      ((Commute.one_right _).smul_right _)).sub_right ((Q_commutes D f mq).smul_right _)
  have atR (i j : X) : R i j=dot D.W i j+2*a*D.W i j -
      n*(if i=j then 1 else 0) - m*Q G f i j := by
    unfold R
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Matrix.mul_apply,T,mat,Matrix.of_apply,dot]
    simp_rw [D.symW _ j]
  have sym (i j : X) : R i j=R j i := by
    have e : dot D.W i j=dot D.W j i := by simp [dot,mul_comm]
    rw [atR,atR,e,D.symW i j,Q_sym f i j]
    simp [eq_comm]
  have act : Symmetry G R := by
    intro g i j
    have e : dot D.W (g • i) (g • j)=dot D.W i j := by
      symm
      apply Fintype.sum_equiv (MulAction.toPerm g)
      intro k
      change _=D.W (g • i) (g • k)*D.W (g • j) (g • k)
      rw [D.invW,D.invW]
    rw [atR,atR,e,D.invW,Q_inv,(MulAction.injective g).eq_iff]
  have localR (v : X) (hv : v ∈ fibre G f x) : R x v=
      0*D.W v x+(a*D.W v y+(b*D.W v z+c*D.W v w))+
      2*a*D.W x v - n*(if x=v then 1 else 0) - m*1 := by
    rw [atR,dot_fibre D h,q.total,D.zeroW,show Q G f x v=1 by simp [Q,hv]]
  obtain ⟨yz,yw,zw⟩ := q.pairs D h
  apply no_match D rig R sym act com x y q.xy
  · have u : R x y=2*(a-b)*(a-c) := by
      rw [localR y (by simp [q.points]),ite_eq_right q.xy,D.zeroW,yz,yw]
      unfold m a b c
      ring
    rw [u]
    exact mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr ne)) (sub_ne_zero.mpr nn)
  intro v nv
  by_cases hv : v ∈ fibre G f x
  · rw [localR v hv]
    rw [q.points] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with p|p|p|p <;> subst v
    · rw [ite_eq_left rfl,D.zeroW]
      unfold n m a b c
      ring
    · exact (nv rfl).elim
    · rw [ite_eq_right q.xz,D.symW z y,yz,D.zeroW,zw]
      unfold m a b c
      ring
    rw [ite_eq_right q.xw,D.symW w y,D.symW w z,yw,zw,D.zeroW]
    unfold m a b c
    ring
  have nx : x ≠ v := by intro u; subst v; exact hv (self_mem f x)
  have zero : D.W x v=0 := by_contradiction (fun e => hv (support D h x v e))
  rw [atR,dot_away D h _ _ hv,zero,ite_eq_right nx]
  simp [Q,hv]

end
end Book.PageParity.Wave

/-! ## PageNoLarge -/

/-!
# A transitive counterexample must have a multiplier of order five or seven
-/
namespace Book.PageParity.Wave
open MulAction
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] [IsPretransitive G X]
    (D : Data G X) {r : Z → G}

theorem no_large (F : Frame r X) (ctrl : Control r X) (rig : Rigid G D.M)
    (large : Large G X) : False := by
  obtain ⟨f,n,h,e⟩ := special F D large ctrl
  obtain ⟨x,nz⟩ := Function.ne_iff.mp n
  change f x ≠ 0 at nz
  have u := harmonic D f h
  have bound := four_bound F f x nz e
  have size := (size_cases D u x bound).resolve_left (pair_bad D rig u x)
  have q := fibre_sum D f h x nz e size
  obtain ⟨y,z,w,a⟩ := quad_of_card size
  by_cases b : D.W x y=D.W x z
  · by_cases c : D.W x y=D.W x w
    · exact uniform D x y z w a u q b c
    exact special_weight D rig u q x w y z a.last (Ne.symm c)
      (fun k => c (b.trans k.symm))
  by_cases c : D.W x y=D.W x w
  · exact special_weight D rig u q x z y w a.swap (Ne.symm b)
      (fun k => b (c.trans k.symm))
  exact special_weight D rig u q x y z w a b c

end
end Book.PageParity.Wave
