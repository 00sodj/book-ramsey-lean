import BookRamsey
import BookPrimeCycles

/-! ## PageMix -/

/-!
# Two prime cycles and a mixing symmetry

For a homogeneous binary relation the excess of the external degree
over the internal degree is either zero or one. Summing its level
sets extends the sign of the inequality to arbitrary nonnegative
integer relations. We also record the sums of the two scalar-product
blocks for an integer matrix on the two cycles.
-/

namespace Book.PageParity.Mix
open PrimeCycle Finset
variable {p : ℕ} [hp : Fact p.Prime] {e : Equiv.Perm (Vert p)} {r : Rel p}

theorem binary (res : p%4=3) (m : PrimeCycle.Mix e)
    (h : Edges e r) (tr : homogeneous r) :
    (eig r = 0 ∨ eig r = -1) ∧ 0 ≤ internal r ∧ ∃ a : ℤ, internal r=2*a := by
  have eq := mixed_equal res tr h m
  have s := diagonal_minor m h h
  have l (x : ZMod p) : left r x * left r x = left r x := by
    rcases show left r x=0 ∨ left r x=1 from h.bit _ _ with a|a <;> rw [a] <;> decide
  have b (x : ZMod p) : bridge r x * bridge r x = bridge r x := by
    rcases show bridge r x=0 ∨ bridge r x=1 from h.bit _ _ with a|a <;> rw [a] <;> decide
  simp only [← eq,l,b] at s
  change internal r + eig r * eig r=external r at s
  have zero : eig r * (eig r+1)=0 := by unfold eig at *; linarith
  refine ⟨?_,?_,degree_even (by omega) h⟩
  · rcases mul_eq_zero.mp zero with z|z
    · exact Or.inl z
    exact Or.inr (by omega)
  unfold internal
  apply sum_nonneg
  intro x _
  rcases show left r x=0 ∨ left r x=1 from h.bit _ _ with h|h <;> omega

def test (r : Rel p) (f : ℤ → Bool) : Rel p :=
  fun i j => if i ≠ j ∧ f (r i j) then 1 else 0

theorem edge_test (f : ℤ → Bool) (h : Form e r) (tr : homogeneous r) :
    Edges e (test r f) ∧ homogeneous (test r f) := by
  have keep (g : Equiv.Perm (Vert p)) (a : preserves r g) : preserves (test r f) g :=
    fun i j => by simp only [test,a i j,g.injective.ne_iff]
  have t : homogeneous (test r f) := by
    intro i j
    obtain ⟨g,a,w⟩ := tr i j
    exact ⟨g,keep g a,w⟩
  refine ⟨⟨⟨?_,fun a => keep (turn a) (h.trans a),keep e h.aut,t.regular⟩,?_,?_⟩,t⟩
  · intro i j
    simp only [test,h.symm i j,ne_comm (a := i)]
  · intro i
    simp [test]
  intro i j
  unfold test
  split <;> simp

private theorem layers (a : ℤ) (n : ℕ) (h : a ≤ n) (pos : 0 ≤ a) :
    (∑ k ∈ range n, if (k:ℤ)<a then (1:ℤ) else 0)=a := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ]
    by_cases e : a ≤ n
    · rw [ih e,ite_eq_right (not_lt.mpr e),add_zero]
    have v : a = (n:ℤ)+1 := by omega
    rw [ite_eq_left (by omega : (n:ℤ)<a)]
    have eq : (∑ k ∈ range n, if (k:ℤ)<a then (1:ℤ) else 0) = n := by
      have u (k : ℕ) (hk : k ∈ range n) : (if (k:ℤ)<a then (1:ℤ) else 0)=1 :=
        ite_eq_left (by have hkn := mem_range.mp hk; omega)
      rw [sum_congr rfl u,sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [eq,← v]

theorem nonnegative (res : p%4=3) (m : PrimeCycle.Mix e)
    (h : Form e r) (tr : homogeneous r) (diag : ∀ i, r i i=0)
    (pos : ∀ i j, 0 ≤ r i j) : eig r ≤ 0 := by
  let n := ∑ i, ∑ j, (r i j).toNat
  let F (k : ℕ) := test r (fun a => decide ((k:ℤ)<a))
  have bound (i j : Vert p) : r i j ≤ n := by
    have a : (r i j).toNat ≤ ∑ k, (r i k).toNat :=
      single_le_sum (f := fun k => (r i k).toNat) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have b : (∑ k, (r i k).toNat) ≤ n :=
      single_le_sum (f := fun l => ∑ k, (r l k).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have decomp (i j : Vert p) : (∑ k ∈ range n, F k i j)=r i j := by
    by_cases ne : i=j
    · subst j; simp [F,test,diag]
    simpa [F,test,ne] using layers (r i j) n (bound i j) (pos i j)
  have small (k : ℕ) : eig (F k) ≤ 0 := by
    obtain ⟨a,t⟩ := edge_test (fun v => decide ((k:ℤ)<v)) h tr
    rcases (binary res m a t).1 with u|u <;> change eig (F k)=_ at u <;> omega
  have a : (∑ k ∈ range n, internal (F k))=internal r := by
    unfold internal left block
    rw [sum_comm]
    simp_rw [decomp]
  have b : (∑ k ∈ range n, external (F k))=external r := by
    unfold external bridge block
    rw [sum_comm]
    simp_rw [decomp]
  have q := sum_nonpos (s := range n) (fun k _ => small k)
  unfold eig at q ⊢
  rwa [sum_sub_distrib,a,b] at q

private theorem inside (cy : cyclic r) (i j : Bool) (x : ZMod p) :
    (∑ y, r (i,x) (j,y)) = ∑ y, block r i j y := by
  simp_rw [cy.entry]
  exact Equiv.sum_comp (Equiv.subLeft x) _

theorem inside_dot (cy : cyclic r) :
    internal (dot r) = (internal r)^2+(external r)^2 := by
  have h (k : Bool) (j : ZMod p) : (∑ i, r (false,i) (k,j)) =
      ∑ i, block r false k i := by
    simp_rw [cy.entry]
    exact Equiv.sum_comp (Equiv.subRight j) _
  have u (k : Bool) :
      (∑ j, (∑ i, r (false,i) (k,j)) * r (false,0) (k,j)) =
        (∑ i, block r false k i)^2 := by
    simp_rw [h]
    rw [← mul_sum,inside cy,pow_two]
  unfold internal left external bridge block dot
  rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [← sum_mul]
  rw [u,u]
  exact add_comm _ _

theorem outside_dot (h : Form e r) :
    external (dot r) = 2*internal r*external r := by
  have g (k : Bool) (j : ZMod p) : (∑ i, r (false,i) (k,j)) =
      if k=false then internal r else external r := by
    simp_rw [h.symm (false,_)]
    exact h.parts k false j
  have u (k : Bool) :
      (∑ j, (∑ i, r (false,i) (k,j)) * r (true,0) (k,j)) =
        (if k=false then internal r else external r)*(if true=k then internal r else external r) := by
    simp_rw [g]
    rw [← mul_sum,h.parts]
  change (∑ i, ∑ z, r (false,i) z * r (true,0) z) = _
  rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [← sum_mul]
  rw [u,u]
  simp only [Bool.true_eq_false,↓reduceIte]
  ring

end Book.PageParity.Mix

/-! ## PageMixArithmetic -/

/-!
# Arithmetic of the two projections of an involution
-/

namespace Book.PageParity.Mix

set_option maxHeartbeats 700000 in
theorem projection_arithmetic {d q a b e f : ℤ}
    (diag : q=d+1 ∨ q=d-1) (pos : 0 ≤ a) (neg : 0 ≤ b)
    (pa : ∃ k : ℤ, a=2*k) (pb : ∃ k : ℤ, b=2*k)
    (pe : e=0 ∨ e=1) (pf : f=0 ∨ f=1)
    (rows : 2*d+2 = q+4*(a-b)+2*(e-f))
    (bound : q^2+8*(a+b)+4*(e+f) ≤ (q-2*e+2*f)^2)
    (other : (2*d+2)^2 ≤ (q-2*e+2*f)^2) :
    (q+2*(a-b))^2+(2*(a-b+e-f))^2 = q^2+8*(a+b)+4*(e+f) ∧
    (2*(283+d^2)-(q^2+8*(a+b)+4*(e+f)) = 560 ∨
      2*(283+d^2)-(q^2+8*(a+b)+4*(e+f)) = 568) := by
  have lo : -5 ≤ d := by
    by_contra! bad
    have l : 0 < q-2*e+2*f-(2*d+2) := by omega
    have u : 0 < -(2*d+2)-(q-2*e+2*f) := by omega
    linarith [mul_pos l u]
  have hi : d ≤ 1 := by
    by_contra! bad
    have l : 0 < q-2*e+2*f+(2*d+2) := by omega
    have u : 0 < 2*d+2-(q-2*e+2*f) := by omega
    linarith [mul_pos l u]
  have linear : 8*(a+b)+4*(e+f) ≤
      if e=f then 0 else if e=1 then -4*q+4 else 4*q+4 := by
    rcases pe with rfl|rfl <;> rcases pf with rfl|rfl <;> norm_num <;> linarith
  have list : (d= -3 ∧ q= -4 ∧ a=0 ∧ b=0 ∧ e=0 ∧ f=0) ∨
      (d= -1 ∧ q= -2 ∧ a=0 ∧ b=0 ∧ e=1 ∧ f=0) ∨
      (d= -1 ∧ q=0 ∧ a=0 ∧ b=0 ∧ e=0 ∧ f=0) := by
    obtain ⟨k,hk⟩ := pa
    obtain ⟨l,hl⟩ := pb
    split at linear
    · omega
    split at linear <;> omega
  rcases list with h|h|h <;>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h <;> decide

private theorem small_squares : ∀ a b : Fin 24,
    a.val ^ 2 + b.val ^ 2 ≠ 560 ∧ a.val ^ 2 + b.val ^ 2 ≠ 568 := by
  decide +kernel

theorem not_two_squares (a b : ℤ)
    (eq : a^2+b^2=560 ∨ a^2+b^2=568) : False := by
  have absSq (v : ℤ) : (v.natAbs:ℤ)^2=v^2 := by
    rw [pow_two,pow_two,← Int.natCast_mul,Int.natAbs_mul_self]
  have sm (u v : ℤ) (h : u^2+v^2 ≤ 568) : u.natAbs < 24 := by
    by_contra! t
    have big : (24:ℤ) ≤ u.natAbs := by omega
    nlinarith [sq_nonneg v,absSq u]
  have x := sm a b (by omega)
  have y := sm b a (by omega)
  have z := small_squares ⟨a.natAbs,x⟩ ⟨b.natAbs,y⟩
  change a.natAbs^2+b.natAbs^2 ≠ 560 ∧ a.natAbs^2+b.natAbs^2 ≠ 568 at z
  zify at z
  rw [← Int.natCast_natAbs a,← Int.natCast_natAbs b,absSq a,absSq b] at z
  omega

end Book.PageParity.Mix

/-! ## PageMixBound -/

/-!
# The symmetric projection of a paired 284-point matrix
-/

namespace Book.PageParity.Mix
open PrimeCycle Finset
local instance prime : Fact (Nat.Prime 71) := ⟨by decide⟩
abbrev base : Vert 71 := (false,0)
variable {e : Equiv.Perm (Vert 71)} {r : Rel 71}

private theorem diag_bound (m : PrimeCycle.Mix e) (h : Form e r)
    (tr : homogeneous r) (neg : ∀ i j, i ≠ j → dot r i j ≤ 0) :
    dot r base base ≤ (internal r-external r)^2 ∧
      (internal r+external r)^2 ≤ (internal r-external r)^2 := by
  let k := dot r base base
  let u : Rel 71 := fun i j => (if i=j then k else 0) - dot r i j
  have same (i : Vert 71) : dot r i i=k := by
    obtain ⟨g,hg,eq⟩ := tr base i
    rw [← eq,hg.dot_eq]
  have keep (g : Equiv.Perm (Vert 71)) (a : preserves r g) : preserves u g :=
    fun i j => by simp only [u,a.dot_eq i j,g.injective.eq_iff]
  have t : homogeneous u := by
    intro i j
    obtain ⟨g,hg,eq⟩ := tr i j
    exact ⟨g,keep g hg,eq⟩
  have v : Form e u := by
    refine ⟨?_,fun a => keep (turn a) (h.trans a),keep e h.aut,t.regular⟩
    intro i j
    simp only [u,eq_comm (a := i),dot,mul_comm (r i _)]
  have small := nonnegative (by decide) m v t
    (fun i => by simp [u,same]) (fun i j => by
      by_cases ne : i=j
      · subst j; simp [u,same]
      simp [u,ne,neg i j ne])
  have l : internal u = k-internal (dot r) := by
    simp [internal,left,block,u,sum_sub_distrib]
  have b : external u = -external (dot r) := by
    simp [external,bridge,block,u]
  have cross : external (dot r) ≤ 0 :=
    sum_nonpos (s := univ) (fun i _ => neg (false,i) (true,0) (by simp))
  rw [eig,l,b,inside_dot h.trans,outside_dot h] at small
  rw [outside_dot h] at cross
  unfold k at small
  constructor <;> linarith

private theorem counts (h : Form e r) (tr : homogeneous r) (m : PrimeCycle.Mix e)
    {q : ℤ} (diag : ∀ i, r i i=q)
    (off : ∀ i j, i ≠ j → r i j= -2 ∨ r i j=0 ∨ r i j=2) :
    ∃ a b u v : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (∃ t : ℤ, a=2*t) ∧ (∃ t : ℤ, b=2*t) ∧
      (u=0 ∨ u=1) ∧ (v=0 ∨ v=1) ∧
      internal r=q+2*(a-b) ∧ external r=2*(a-b+u-v) ∧
      dot r base base=q^2+8*(a+b)+4*(u+v) := by
  let A := test r (fun t => decide (t=2))
  let B := test r (fun t => decide (t= -2))
  obtain ⟨ha,ta⟩ := edge_test (fun t => decide (t=2)) h tr
  obtain ⟨hb,tb⟩ := edge_test (fun t => decide (t= -2)) h tr
  change Edges e A at ha
  change Edges e B at hb
  obtain ⟨ea,pa,da⟩ := binary (by decide) m ha ta
  obtain ⟨eb,pb,db⟩ := binary (by decide) m hb tb
  have form (i j : Vert 71) :
      r i j=(if i=j then q else 0) + 2*A i j - 2*B i j ∧
      r i j*r i j=(if i=j then q^2 else 0) + 4*A i j + 4*B i j := by
    by_cases ne : i=j
    · subst j
      simp [diag,ha.diag,hb.diag,pow_two]
    rcases off i j ne with eq|eq|eq <;> norm_num [A,B,test,ne,eq]
  refine ⟨internal A,internal B,-eig A,-eig B,pa,pb,da,db,by omega,by omega,?_,?_,?_⟩
  · have l (x : ZMod 71) : left r x = (if x=0 then q else 0)+2*left A x-2*left B x := by
      simpa [left,block] using (form (false,x) (false,0)).1
    unfold internal
    simp_rw [l]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    simp only [sum_ite_eq',mem_univ,ite_true]
    ring
  · have b (x : ZMod 71) : bridge r x=2*bridge A x-2*bridge B x := by
      simpa [bridge,block] using (form (false,x) (true,0)).1
    unfold eig external
    simp_rw [b]
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    ring
  · have sum (F : Rel 71) (a : Form e F) :
        (∑ j, F base j)=internal F + external F := by
      unfold base
      rw [Fintype.sum_prod_type,Fintype.sum_bool,a.parts,a.parts]
      simp [add_comm]
    unfold dot
    simp_rw [fun j => (form base j).2]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ite_eq,
      ite_eq_left (mem_univ _),sum A ha.toForm,sum B hb.toForm]
    unfold eig
    ring

theorem concentration (m : PrimeCycle.Mix e) (h : Form e r) (tr : homogeneous r)
    {q d : ℤ} (diag : ∀ i, r i i=q) (qd : q=d+1 ∨ q=d-1)
    (off : ∀ i j, i ≠ j → r i j= -2 ∨ r i j=0 ∨ r i j=2)
    (rows : ∀ i, row r i=2*d+2)
    (neg : ∀ i j, i ≠ j → dot r i j ≤ 0) :
    internal (dot r) = dot r base base ∧
      (2*(283+d^2)-dot r base base=560 ∨ 2*(283+d^2)-dot r base base=568) := by
  obtain ⟨a,b,u,v,pa,pb,da,db,ea,eb,ia,ib,mass⟩ := counts h tr m diag off
  have total : internal r+external r=2*d+2 := by
    have t := rows (false,0)
    rw [row,Fintype.sum_prod_type,Fintype.sum_bool,h.parts,h.parts] at t
    simpa [add_comm] using t
  have diff : internal r-external r=q-2*u+2*v := by rw [ia,ib];ring
  obtain ⟨l,bound⟩ := diag_bound m h tr neg
  rw [total,diff] at bound
  rw [mass,diff] at l
  rw [inside_dot h.trans,ia,ib,mass]
  exact projection_arithmetic qd pa pb da db ea eb (by omega) l bound

end Book.PageParity.Mix

/-! ## PageMixProjection -/

/-!
# A paired colouring cannot have a mixing symmetry

An involution exchanging the two vertices at each site splits the
signed matrix into two projections. The first has a concentrated
Gram block. The other must then have internal squared norm 560 or
568, but the two prime cycles express this norm as two squares.
-/

namespace Book.PageParity.Mix
open PrimeCycle Finset
local instance prime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
abbrev Site := Vert 71
abbrev Point := Site × Bool
abbrev Mat := Point → Point → ℤ

def plus (M : Mat) : Rel 71 := fun i j => M (i,false) (j,false)+M (i,false) (j,true)
def minus (M : Mat) : Rel 71 := fun i j => M (i,false) (j,false)-M (i,false) (j,true)

structure Paired (M : Mat) (d : ℤ) : Prop where
  sym : ∀ i j, M i j=M j i
  diag : ∀ i, M i i=d
  off : ∀ i j, i ≠ j → Sign (M i j)
  rows : ∀ i, row M i=2*d+2
  norm : ∀ i, dot M i i=283+d^2
  neg : ∀ i j, i ≠ j → dot M i j ≤ 0
  flip : ∀ i j u v, M (i,!u) (j,!v)=M (i,u) (j,v)
  rotate : ∀ t i j u v, M (shift t i,u) (shift t j,v)=M (i,u) (j,v)

variable {M : Mat} {d : ℤ}

theorem Paired.sym_plus (h : Paired M d) (i j : Site) : plus M i j=plus M j i := by
  unfold plus
  rw [h.sym (i,false) (j,false),h.sym (i,false) (j,true)]
  exact congrArg (_ + ·) (h.flip j i false true)

theorem Paired.plus_dot (h : Paired M d) (i j : Site) :
    dot (plus M) i j = dot M (i,false) (j,false) + dot M (i,false) (j,true) := by
  unfold dot
  rw [← sum_add_distrib,Fintype.sum_prod_type (f := fun x : Point =>
    M (i,false) x * M (j,false) x + M (i,false) x * M (j,true) x)]
  apply sum_congr rfl
  intro k _
  have a : M (j,true) (k,true)=M (j,false) (k,false) := h.flip j k false false
  have b : M (j,true) (k,false)=M (j,false) (k,true) := h.flip j k false true
  rw [Fintype.sum_bool,a,b]
  unfold plus
  ring

theorem Paired.minus_dot (h : Paired M d) (i j : Site) :
    dot (minus M) i j = dot M (i,false) (j,false) - dot M (i,false) (j,true) := by
  unfold dot
  rw [← sum_sub_distrib,Fintype.sum_prod_type (f := fun x : Point =>
    M (i,false) x * M (j,false) x - M (i,false) x * M (j,true) x)]
  apply sum_congr rfl
  intro k _
  have a : M (j,true) (k,true)=M (j,false) (k,false) := h.flip j k false false
  have b : M (j,true) (k,false)=M (j,false) (k,true) := h.flip j k false true
  rw [Fintype.sum_bool,a,b]
  unfold minus
  ring

theorem Paired.neg_plus (h : Paired M d) (i j : Site) (ne : i ≠ j) :
    dot (plus M) i j ≤ 0 := by
  rw [h.plus_dot]
  exact add_nonpos (h.neg _ _ (by simpa using ne)) (h.neg _ _ (by simp))

private theorem zero_inside (r : Rel 71) (neg : ∀ i j, i ≠ j → dot r i j ≤ 0)
    (e : internal (dot r) = dot r base base) (x : ZMod 71) (ne : x ≠ 0) :
    dot r (false,x) base=0 := by
  let f (a : ZMod 71) := (if a=0 then dot r base base else 0)-dot r (false,a) base
  have pos (a : ZMod 71) : 0 ≤ f a := by
    by_cases h : a=0
    · subst a; simp [f,base]
    unfold f
    rw [ite_eq_right h]
    exact sub_nonneg.mpr (neg _ _ (by simpa [base] using h))
  have sum : ∑ a, f a=0 := by
    unfold f
    rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
    exact sub_eq_zero.mpr e.symm
  have small := single_le_sum (f := f) (fun a _ => pos a) (mem_univ x)
  have h := pos x
  rw [sum] at small
  unfold f at small h
  rw [ite_eq_right ne] at small h
  omega

theorem no_mix (h : Paired M d) (tr : homogeneous (plus M))
    {e : Equiv.Perm Site} (aut : preserves (plus M) e) (m : PrimeCycle.Mix e) : False := by
  have cyc : cyclic (plus M) := by
    intro t i j
    rw [plus,plus,h.rotate,h.rotate]
  have form : Form e (plus M) := ⟨h.sym_plus,cyc,aut,tr.regular⟩
  let q := plus M base base
  have diag (i : Site) : plus M i i=q := by
    obtain ⟨g,hg,eq⟩ := tr base i
    rw [← eq,hg base base]
  have qd : q=d+1 ∨ q=d-1 := by
    unfold q plus
    rw [h.diag]
    rcases h.off (base,false) (base,true) (by simp) with a|a <;> omega
  have vals (i j : Site) (ne : i ≠ j) : plus M i j= -2 ∨ plus M i j=0 ∨ plus M i j=2 := by
    unfold plus
    rcases h.off (i,false) (j,false) (by simpa using ne) with a|a <;>
      rcases h.off (i,false) (j,true) (by simp) with b|b <;> omega
  have rows (i : Site) : row (plus M) i=2*d+2 := by
    rw [← h.rows (i,false)]
    unfold row plus
    rw [Fintype.sum_prod_type (f := fun x : Point => M (i,false) x)]
    exact sum_congr rfl (fun j _ => by rw [Fintype.sum_bool,add_comm])
  obtain ⟨inside,defect⟩ := concentration m form tr diag qd vals rows h.neg_plus
  have exact_norm : internal (dot (minus M))=dot (minus M) base base := by
    have each (x : ZMod 71) : dot (minus M) (false,x) base =
        if x=0 then dot (minus M) base base else 0 := by
      by_cases k : x=0
      · subst x; simp [base]
      have z := zero_inside _ h.neg_plus inside x k
      rw [h.plus_dot] at z
      rw [ite_eq_right k,h.minus_dot]
      have a := h.neg ((false,x),false) (base,false) (by simp [base,k])
      have b := h.neg ((false,x),false) (base,true) (by simp)
      omega
    change (∑ x, dot (minus M) (false,x) base)=_
    rw [sum_congr rfl (fun x _ => each x)]
    simp
  have cm : cyclic (minus M) := by
    intro t i j
    rw [minus,minus,h.rotate,h.rotate]
  rw [inside_dot cm,h.minus_dot,h.norm] at exact_norm
  rw [h.plus_dot,h.norm] at defect
  exact not_two_squares (internal (minus M)) (external (minus M)) (by omega)

end Book.PageParity.Mix
