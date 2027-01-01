import BookRamsey
import BookWaveMoments
import BookWaveSpecial

/-! ## PageRows -/

/-!
# The integral four-row check for the two possible multipliers

The row sum fixes the diagonal once the other three entries are
chosen. Residues at the fixed points of the multiplier leave at
most eight choices for each off-diagonal entry.
-/
namespace Book.PageParity.Wave.Check

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ

def diag (d : ℤ) (r : Row) := S d-(r.a+r.b+r.c)
def weight (d : ℤ) (r : Row) := H d-((diag d r)^2+r.a^2+r.b^2+r.c^2)

def options (p : ℤ) : List ℤ :=
  if p=5 then [-19,-11,-9,-1,1,9,11,19] else [-15,-13,-1,1,13,15]

def valid (p d : ℤ) (r : Row) : Prop :=
  (diag d r-d)%4=2 ∧ (diag d r-d)%p=0 ∧
    0 ≤ weight d r ∧ weight d r ≤ 4*V d ∧ weight d r%(8*p)=0

instance (p d : ℤ) (r : Row) : Decidable (valid p d r) := by unfold valid; infer_instance

def rows (p d : ℤ) : List Row :=
  let O := options p
  (O.flatMap fun a => O.flatMap fun b => O.map fun c => Row.mk a b c).filter
    (fun r => decide (valid p d r))

def pair (d : ℤ) (r t : Row) := r.a*(diag d r+diag d t)+r.b*t.b+r.c*t.c

def across (d : ℤ) (r t u v : Row) : Prop :=
  r.b*(diag d r+diag d u)+r.a*u.b+r.c*u.c ≤ 0 ∧
  r.c*(diag d r+diag d v)+r.a*v.b+r.b*v.c ≤ 0 ∧
  t.b*(diag d t+diag d u)+t.a*u.a+t.c*u.c ≤ 0 ∧
  t.c*(diag d t+diag d v)+t.a*v.a+t.b*v.c ≤ 0 ∧
  u.c*(diag d u+diag d v)+u.a*v.a+u.b*v.b ≤ 0

instance (d : ℤ) (r t u v : Row) : Decidable (across d r t u v) := by
  unfold across; infer_instance

def answer (p d w u a : ℤ) : Prop :=
  p=5 ∧ ((d= -9 ∧ w=0 ∧ u= -36 ∧ a%5=1) ∨
    (d= -1 ∧ w=80 ∧ (u= -4 ∨ u= -196)) ∨
    (d=5 ∧ (w=80 ∨ w=120) ∧ (u= -8 ∨ u= -28) ∧ a%5=4))

instance (p d w u a : ℤ) : Decidable (answer p d w u a) := by unfold answer; infer_instance

def test (p d : ℤ) : Bool :=
  let L := rows p d
  L.all fun r => L.all fun t =>
    if r.a=t.a ∧ pair d r t ≤ 0 then
      L.all fun u =>
        if r.b=u.a ∧ t.b=u.b then
          L.all fun v =>
            if r.c=v.a ∧ t.c=v.b ∧ u.c=v.c ∧ across d r t u v then
              decide (answer p d (weight d r) (pair d r t) r.a)
            else true
        else true
    else true

set_option maxHeartbeats 900000 in
theorem five : ∀ i : Fin 10, test 5 (2*(i.val:ℤ)-11)=true := by decide +kernel
set_option maxHeartbeats 900000 in
theorem seven : ∀ i : Fin 10, test 7 (2*(i.val:ℤ)-11)=true := by decide +kernel

theorem checked (p d : ℤ) (hp : p=5 ∨ p=7) (lo : -11 ≤ d) (hi : d ≤ 7) (odd : d%2=1)
    (r t u v : Row) (hr : r ∈ rows p d) (ht : t ∈ rows p d) (hu : u ∈ rows p d)
    (hv : v ∈ rows p d) (a : r.a=t.a) (b : r.b=u.a) (c : r.c=v.a)
    (e : t.b=u.b) (f : t.c=v.b) (g : u.c=v.c)
    (one : pair d r t ≤ 0) (other : across d r t u v) :
    answer p d (weight d r) (pair d r t) r.a := by
  have ok : test p d=true := by
    let i : Fin 10 := ⟨((d+11)/2).toNat,by omega⟩
    have x : 2*(i.val:ℤ)-11=d := by unfold i; simp only; omega
    rw [← x]
    exact hp.elim (fun z => z.symm ▸ five i) (fun z => z.symm ▸ seven i)
  unfold test at ok
  have z := List.all_eq_true.mp (List.all_eq_true.mp ok _ hr) _ ht
  rw [ite_eq_left (show r.a=t.a ∧ pair d r t ≤ 0 from ⟨a,one⟩)] at z
  have x := List.all_eq_true.mp z _ hu
  rw [ite_eq_left (show r.b=u.a ∧ t.b=u.b from ⟨b,e⟩)] at x
  have y := List.all_eq_true.mp x _ hv
  rw [ite_eq_left (show r.c=v.a ∧ t.c=v.b ∧ u.c=v.c ∧ across d r t u v from
    ⟨c,f,g,other⟩)] at y
  exact of_decide_eq_true y

theorem member (p d a b c : ℤ) (m : a ∈ options p) (n : b ∈ options p)
    (q : c ∈ options p) (h : valid p d ⟨a,b,c⟩) : Row.mk a b c ∈ rows p d := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,m,List.mem_flatMap.mpr
    ⟨b,n,List.mem_map.mpr ⟨c,q,rfl⟩⟩⟩,decide_eq_true h⟩

theorem option (p a : ℤ) (hp : p=5 ∨ p=7) (lo : -20 ≤ a) (hi : a ≤ 20)
    (odd : a%2=1) (e : (a-1)%p=0 ∨ (a+1)%p=0) : a ∈ options p := by
  rcases hp with rfl|rfl <;> simp [options] <;> omega

end Book.PageParity.Wave.Check

/-! ## PageCyclesMod -/

/-!
# Divisibility of a sum invariant under a prime-order dilation
-/
namespace Book.PageParity.Wave
open Finset MulAction Subgroup
attribute [local instance] prime71
open scoped Classical
noncomputable section

theorem multiple {p : ℕ} (prime : p.Prime) {q : Z} (nz : q ≠ 0)
    (ne : q ≠ 1) (pow : q^p=1) (v : Z → ℤ) (fixed : ∀ t, v (q*t)=v t) :
    (p:ℤ) ∣ (∑ t,v t)-v 0 := by
  let a := Units.mk0 q nz
  let A := zpowers a
  have ord : orderOf a=p := by
    have e : a^p=1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact pow)
    exact (prime.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr e)).resolve_left
      (fun h => ne (congrArg Units.val (orderOf_eq_one_iff.mp h)))
  let f (x : Z) := v x-(if x=0 then v 0 else 0)
  have fix (i : ℕ) (t : Z) : v (q^i*t)=v t := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_assoc,fixed,ih]
  have act (b : A) (t : Z) : f (b • t)=f t := by
    change f (b.val.val*t)=_
    have k : v (b.val.val*t)=v t := by
      obtain ⟨i,e⟩ := mem_powers_iff_mem_zpowers.mpr b.property
      rw [← e,Units.val_pow_eq_pow_val]
      exact fix i t
    simp [f,k,b.val.ne_zero]
  have each (x : Z) : (p:ℤ) ∣ ∑ y : orbit A x, f y.val := by
    have k (y : orbit A x) : f y.val=f x := by
      obtain ⟨b,e⟩ := y.property
      rw [← e,act]
    simp_rw [k]
    by_cases n : x=0
    · simp [n,f]
    have inj : Function.Injective (fun b : A => b • x) := by
      intro b c h
      exact Subtype.ext (Units.ext (mul_right_cancel₀ n h))
    have count : Fintype.card (orbit A x)=p := by
      rw [← Nat.card_eq_fintype_card]
      exact (Set.ncard_range_of_injective inj).trans ((Nat.card_zpowers a).trans ord)
    rw [sum_const,card_univ,count,nsmul_eq_mul]
    exact dvd_mul_right _ _
  have s : (∑ t, f t)=(∑ t, v t)-v 0 := by simp [f,sum_sub_distrib]
  rw [← s,← Equiv.sum_comp (selfEquivSigmaOrbits A Z).symm f,Fintype.sum_sigma]
  exact dvd_sum (fun x _ => each x.out)

theorem symmetric_sum (v : Z → ℤ) (sym : ∀ t, v (-t)=v t) :
    2 ∣ (∑ t,v t)-v 0 := by
  simpa only [Nat.cast_ofNat] using
    multiple Nat.prime_two (q := -1) (by decide) (by decide) (by decide) v
      (fun t => by rw [neg_one_mul,sym])

theorem signs_sum (v : Z → ℤ) (binary : ∀ t : Z, t ≠ 0 → v t=1 ∨ v t= -1)
    (sym : ∀ t, v (-t)=v t) : ((∑ t, v t)-v 0)%4=2 := by
  let w (t : Z) : ℤ := if v t=1 then 0 else 1
  have p := symmetric_sum w (fun t => by simp only [w,sym])
  have each (t : Z) : v t+2*w t=1+(if t=0 then v 0+2*w 0-1 else 0) := by
    by_cases n : t=0
    · rw [n,ite_eq_left rfl]; ring
    rw [ite_eq_right n]
    rcases binary t n with h|h <;> simp [h,w]
  have h := sum_congr (s₁:=univ) rfl (fun t _ => each t)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ _)] at h
  omega

theorem odd_sum (v : Z → ℤ) (s : ∀ t, v t=1 ∨ v t= -1) : (∑ t, v t)%2=1 := by
  have h (t : Z) : 2 ∣ v t-1 := by rcases s t with a|a <;> omega
  have d := dvd_sum (s:=univ) (fun t _ => h t)
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at d
  omega

end
end Book.PageParity.Wave

/-! ## PageCompress -/

/-!
# Congruences for each row of the compressed matrix
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
open scoped Classical
variable {G X : Type} [Group G] [MulAction G X] {r : Z → G} (F : Frame r X)
    {p : ℕ} (R : Dilates F.e p G)

theorem dilated {M : X → X → ℤ} (h : Symmetry G M) (i j : I) (t : Z) :
    M (base F i) (F.e (j,R.q*t))=M (base F i) (F.e (j,t)) := by
  have e := h R.g (F.e (i,0)) (F.e (j,t))
  rw [R.act,R.act,mul_zero] at e
  exact e

theorem reflected {M : X → X → ℤ} (h : Symmetry G M) (s : ∀ i j, M i j=M j i)
    (i : I) (t : Z) :
    M (base F i) (F.e (i,-t))=M (base F i) (F.e (i,t)) := by
  rw [across F h i i t,s]

include R in
theorem fixed_residue {M : X → X → ℤ} (prime : p.Prime)
    (h : Symmetry G M) (i j : I) :
    (p:ℤ) ∣ block F M i j-M (base F i) (base F j) :=
  multiple prime R.nz R.ne R.power (fun t => M (base F i) (F.e (j,t))) (dilated F R h i j)

structure All (i j k l : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

namespace All
variable {i j k l : I} (h : All i j k l)

theorem jfirst : All i j k l → All j i k l :=
  fun h => ⟨h.ij.symm,h.jk,h.jl,h.ik,h.il,h.kl⟩

theorem kfirst : All i j k l → All k i j l :=
  fun h => ⟨h.ik.symm,h.jk.symm,h.kl,h.ij,h.il,h.jl⟩

theorem lfirst : All i j k l → All l i j k :=
  fun h => ⟨h.il.symm,h.jl.symm,h.kl.symm,h.ij,h.ik,h.jk⟩

include h in
theorem sum (u : I → ℤ) : (∑ t, u t)=u i+u j+u k+u l := by
  have e : ({i,j,k,l} : Finset I)=univ := by
    apply eq_univ_of_card
    simp [I,h.ij,h.ik,h.il,h.jk,h.jl,h.kl]
  rw [← e]
  simp [h.ij,h.ik,h.il,h.jk,h.jl,h.kl,add_assoc]

theorem extend (i j : I) (ne : i ≠ j) : ∃ k l, All i j k l := by
  have n : (({i,j} : Finset I)ᶜ).card=2 := by simp [card_compl,ne,I]
  obtain ⟨k,l,kl,e⟩ := card_eq_two.mp n
  have a : k ≠ i ∧ k ≠ j := by
    simpa using (show k ∈ ({i,j} : Finset I)ᶜ by simp [e])
  have b : l ≠ i ∧ l ≠ j := by
    simpa using (show l ∈ ({i,j} : Finset I)ᶜ by simp [e])
  exact ⟨k,l,ne,a.1.symm,b.1.symm,a.2.symm,b.2.symm,kl⟩

end All

variable [Fintype X] (D : Data G X) {i j k l : I}

def triple (i j k l : I) : Check.Row := ⟨B F D i j,B F D i k,B F D i l⟩

theorem triple_diag (h : All i j k l) :
    Check.diag D.d (triple F D i j k l)=B F D i i := by
  have n : (∑ t, B F D i t)=S D.d := block_row F D.rowM i
  rw [h.sum] at n
  simp only [Check.diag,triple]
  omega

theorem triple_w (h : All i j k l) :
    Check.weight D.d (triple F D i j k l)=4*U F D i i := by
  have e := gram_rows F D i i
  rw [dot,h.sum,ite_eq_left rfl] at e
  rw [Check.weight,triple_diag F D h]
  simp only [triple,pow_two]
  omega

theorem B_rev (i j : I) : B F D i j=B F D j i := block_sym F D.invM D.symM i j
theorem U_rev (i j : I) : U F D i j=U F D j i := block_sym F D.invW D.symW i j

include R in
theorem option_mem (prime : p.Prime) (hp : p=5 ∨ p=7) (ne : i ≠ j) :
    B F D i j ∈ Check.options p := by
  have v (t : Z) : D.M (base F i) (F.e (j,t))=1 ∨ D.M (base F i) (F.e (j,t))= -1 :=
    D.off _ _ (by simp [base,ne])
  have w := odd_sum _ v
  have n := entry_bound F D i j
  have m := fixed_residue F R prime D.invM i j
  apply Check.option _ _ (by rcases hp with rfl|rfl <;> norm_num) n.1 n.2 w
  rcases D.off (base F i) (base F j) (by simp [base,ne]) with e|e
  · exact Or.inl (Int.emod_eq_zero_of_dvd (by rw [e] at m; exact m))
  right
  rw [e,sub_neg_eq_add] at m
  exact Int.emod_eq_zero_of_dvd m

include R in
theorem row_legal (prime : p.Prime) (hp : p=5 ∨ p=7) (h : All i j k l) :
    triple F D i j k l ∈ Check.rows p D.d := by
  apply Check.member _ _ _ _ _
    (option_mem F R D prime hp h.ij)
    (option_mem F R D prime hp h.ik)
    (option_mem F R D prime hp h.il)
  change Check.valid _ _ (triple F D i j k l)
  rw [Check.valid,triple_diag F D h,triple_w F D h]
  have m := fixed_residue F R prime D.invM i i
  have n := fixed_residue F R prime D.invW i i
  rw [D.diag] at m
  rw [D.zeroW,sub_zero] at n
  have u := symmetric_sum (fun t => D.W (base F i) (F.e (i,t))) (reflected F D.invW D.symW i)
  have z : D.W (base F i) (F.e (i,0))=0 := D.zeroW _
  rw [z,sub_zero] at u
  have e := signs_sum (fun t => D.M (base F i) (F.e (i,t)))
    (fun t ne => D.off _ _ (by simp [base,Ne.symm ne])) (reflected F D.invM D.symM i)
  rw [show D.M (base F i) (F.e (i,0))=D.d from D.diag _] at e
  refine ⟨e,Int.emod_eq_zero_of_dvd m,mul_nonneg (by decide) (nonnegative F D i i),
    mul_le_mul_of_nonneg_left (diag_W F D i) (by decide),?_⟩
  change 2 ∣ U F D i i at u
  change (p:ℤ) ∣ U F D i i at n
  rcases hp with rfl|rfl <;> norm_num at n ⊢ <;> omega

end Book.PageParity.Wave

/-! ## PageShapes -/

/-!
# Applying the checked row list to arbitrary pairs of cycles
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) {p : ℕ} (R : Dilates F.e p G) (D : Data G X)
    {i j k l : I}

theorem cross_nonpos (h : All i j k l) {a b : I} (ne : a ≠ b) :
    B F D a i*B F D b i+B F D a j*B F D b j+
      B F D a k*B F D b k+B F D a l*B F D b l ≤ 0 := by
  have q := gram_rows F D a b
  rw [dot,h.sum,ite_eq_right ne] at q
  have u := nonnegative F D a b
  omega

theorem pair_value (h : All i j k l) :
    Check.pair D.d (triple F D i j k l) (triple F D j i k l)= -4*U F D i j := by
  have q := gram_rows F D i j
  rw [dot,h.sum,ite_eq_right h.ij,B_rev F D j i] at q
  rw [Check.pair,triple_diag F D h,triple_diag F D h.jfirst]
  simp only [triple]
  linear_combination q

theorem cross_values (h : All i j k l) :
    Check.across D.d (triple F D i j k l) (triple F D j i k l)
      (triple F D k i j l) (triple F D l i j k) := by
  unfold Check.across
  rw [triple_diag F D h,triple_diag F D h.jfirst,triple_diag F D h.kfirst,
    triple_diag F D h.lfirst]
  simp only [triple]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have u := cross_nonpos F D h h.ik
    rw [B_rev F D k i] at u
    linear_combination u
  · have u := cross_nonpos F D h h.il
    rw [B_rev F D l i] at u
    linear_combination u
  · have u := cross_nonpos F D h h.jk
    rw [B_rev F D k j] at u
    linear_combination u
  · have u := cross_nonpos F D h h.jl
    rw [B_rev F D l j] at u
    linear_combination u
  have u := cross_nonpos F D h h.kl
  rw [B_rev F D l k] at u
  linear_combination u

include R in
theorem row_result (prime : p.Prime) (hp : p=5 ∨ p=7) (ne : i ≠ j) :
    Check.answer p D.d (4*U F D i i) (-4*U F D i j) (B F D i j) := by
  obtain ⟨k,l,h⟩ := All.extend i j ne
  have w := Check.checked p D.d (by rcases hp with rfl|rfl <;> norm_num)
    D.low D.high D.odd _ _ _ _ (row_legal F R D prime hp h)
    (row_legal F R D prime hp h.jfirst) (row_legal F R D prime hp h.kfirst)
    (row_legal F R D prime hp h.lfirst)
    (B_rev F D i j) (B_rev F D i k) (B_rev F D i l)
    (B_rev F D j k) (B_rev F D j l) (B_rev F D k l)
    (by rw [pair_value F D h]; linarith [nonnegative F D i j]) (cross_values F D h)
  rw [triple_w F D h,pair_value F D h] at w
  exact w

include D R in
theorem no_seven (e : p=7) : False := by
  subst p
  have u := (row_result F R D (by decide) (Or.inr rfl) (by decide : (0:I) ≠ 1)).1
  norm_num at u

theorem shapes (T : Dilates F.e 5 G) (ne : i ≠ j) :
    (D.d= -9 ∧ U F D i i=0 ∧ U F D i j=9 ∧ B F D i j%5=1) ∨
    (D.d= -1 ∧ U F D i i=20 ∧ (U F D i j=1 ∨ U F D i j=49)) ∨
    (D.d=5 ∧ (U F D i i=20 ∨ U F D i i=30) ∧
      (U F D i j=2 ∨ U F D i j=7) ∧ B F D i j%5=4) := by
  have h := (row_result F T D (by decide) (Or.inl rfl) ne).2
  omega

theorem two_cases (T : Dilates F.e 5 G) :
    D.d= -1 ∨ D.d= -9 ∨ D.d=5 := by
  have h := shapes F D T (by decide : (0:I) ≠ 1)
  omega

end Book.PageParity.Wave
