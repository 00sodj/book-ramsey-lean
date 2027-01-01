import BookRamsey
import BookPageMix
import BookPageCentre

/-! ## PageHalfEstimate -/

/-!
# A bound on a homogeneous principal block

Two prime cycles and a mixing permutation force the difference of
the two block sums to respect upper and lower entrywise estimates.
For a second, possibly nonsymmetric block with a constant row sum,
the analogous difference for its Gram matrix is an integer square.
-/

namespace Book.PageParity.Mix
open PrimeCycle Finset
variable {p : ℕ} [hp : Fact p.Prime] {e : Equiv.Perm (Vert p)} {r : Rel p}

theorem linear_bound (res : p%4=3) (m : PrimeCycle.Mix e)
    (h : Form e r) (tr : homogeneous r) (d k q : ℤ)
    (diag : ∀ i, r i i=d) (low : ∀ i j, i ≠ j → 0 ≤ k*r i j+q) :
    k*eig r ≤ k*d+q := by
  let u : Rel p := fun i j => k*r i j+q-(if i=j then k*d+q else 0)
  have keep (g : Equiv.Perm (Vert p)) (a : preserves r g) : preserves u g :=
    fun i j => by simp only [u,a i j,g.injective.eq_iff]
  have t : homogeneous u := by
    intro i j
    obtain ⟨g,hg,eq⟩ := tr i j
    exact ⟨g,keep g hg,eq⟩
  have v : Form e u := by
    refine ⟨?_,fun a => keep (turn a) (h.trans a),keep e h.aut,t.regular⟩
    intro i j
    simp only [u,eq_comm (a := i),h.symm i j]
  have small := nonnegative res m v t
    (fun i => by simp [u,diag]) (fun i j => by
      by_cases ne : i=j
      · subst j; simp [u,diag]
      simpa only [u,ite_eq_right ne,sub_zero] using low i j ne)
  have l : internal u = k*internal r+(p:ℤ)*q-(k*d+q) := by
    simp [internal,left,block,u,sum_sub_distrib,sum_add_distrib,← mul_sum,ZMod.card]
  have b : external u = k*external r+(p:ℤ)*q := by
    simp [external,bridge,block,u,sum_add_distrib,← mul_sum,ZMod.card]
  rw [eig,l,b] at small
  unfold eig
  linarith

private def total (r : Rel p) (i k : Bool) := ∑ x, block r i k x

private theorem row_total (h : cyclic r) (i k : Bool) (x : ZMod p) :
    (∑ y, r (i,x) (k,y)) = total r i k := by
  simp_rw [h.entry]
  exact Equiv.sum_comp (Equiv.subLeft x) _

private theorem dot_total (h : cyclic r) (i k : Bool) :
    total (dot r) i k =
      total r i true*total r k true + total r i false*total r k false := by
  have g (l : Bool) (j : ZMod p) : (∑ a, r (i,a) (l,j)) = total r i l := by
    simp_rw [h.entry]
    exact Equiv.sum_comp (Equiv.subRight j) _
  change (∑ a, ∑ z, r (i,a) z * r (k,0) z) = _
  rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [← sum_mul,g,← mul_sum,row_total h]

theorem eig_square (h : cyclic r) (f : Form e (dot r))
    (rows : ∀ i j, row r i=row r j) : ∃ t : ℤ, eig (dot r)=t^2 := by
  have a := rows (false,0) (true,0)
  unfold row at a
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool] at a
  simp only [row_total h] at a
  have b : total (dot r) true true = total (dot r) false false := by
    unfold total block
    simp_rw [f.symm (true,_) (true,0)]
    simpa [internal,left,block] using f.parts true true 0
  rw [dot_total h,dot_total h] at b
  refine ⟨total r false false - total r true false,?_⟩
  change total (dot r) false false - total (dot r) false true = _
  rw [dot_total h,dot_total h]
  have t : (total r false true-total r true true)^2 =
      (total r false false-total r true false)^2 := by
    rw [show total r false true-total r true true =
      -(total r false false-total r true false) by linarith,neg_sq]
  linarith

end Book.PageParity.Mix

/-! ## PageHalfBound -/

/-!
# Two invariant halves at order 284

Write the first 142 rows as [A B] and let R be their Gram matrix.
A mixing symmetry simultaneously preserving A and R would force
the contribution of B to be an integer square in the interval
from 258 to 284.
-/

namespace Book.PageParity.Mix
open PrimeCycle Finset
local instance halfPrime : Fact (Nat.Prime 71) := ⟨by decide⟩
variable {e : Equiv.Perm (Vert 71)} {A B R : Rel 71}

private theorem gaps {d a t : ℤ} (small : d^2 ≤ 147) (near : d-1 ≤ a ∧ a ≤ d+1)
    (lower : 283+d^2 ≤ a^2+t^2) (upper : t^2 ≤ 284) : False := by
  have dl : -12 ≤ d := by
    by_contra! h
    nlinarith [show d ≤ -13 by omega]
  have du : d ≤ 12 := by
    by_contra! h
    nlinarith [show 13 ≤ d by omega]
  have tl : -16 ≤ t := by
    by_contra! h
    nlinarith [show t ≤ -17 by omega]
  have tu : t ≤ 16 := by
    by_contra! h
    nlinarith [show 17 ≤ t by omega]
  have a2 : a^2 ≤ d^2+25 := by
    rcases show a=d-1 ∨ a=d ∨ a=d+1 by omega with rfl|rfl|rfl <;> linarith
  linarith [mul_nonneg (show 0 ≤ 16-t by omega) (show 0 ≤ 16+t by omega)]

private theorem bridge_bound (m : PrimeCycle.Mix e) (cy : cyclic B)
    (rows : ∀ i j, row B i=row B j) (bit : ∀ i j, B i j=1 ∨ B i j= -1)
    (h : Form e (dot B)) (tr : homogeneous (dot B)) :
    ∃ t : ℤ, eig (dot B)=t^2 ∧ t^2 ≤ 284 := by
  have size : (∑ _ : Vert 71, (1:ℤ))=142 := by simp [Vert,ZMod.card]
  have diag (i : Vert 71) : dot B i i=142 := by
    rw [← size]
    apply sum_congr rfl
    intro j _
    rcases bit i j with a|a <;> rw [a] <;> decide
  have low (i j : Vert 71) (_ : i ≠ j) : 0 ≤ 1*dot B i j+142 := by
    rw [one_mul,← size,dot,← sum_add_distrib]
    apply sum_nonneg
    intro k _
    rcases bit i k with a|a <;> rcases bit j k with b|b <;> rw [a,b] <;> decide
  obtain ⟨t,ht⟩ := eig_square cy h rows
  have u := linear_bound (by decide) m h tr 142 1 142 diag low
  exact ⟨t,ht,by omega⟩

theorem half_impossible (m : PrimeCycle.Mix e)
    (cy : cyclic B) (ca : cyclic A) (asym : ∀ i j, A i j=A j i)
    (cr : cyclic R) (sum : ∀ i j, R i j=dot A i j+dot B i j)
    (rows : ∀ i j, row B i=row B j) (bit : ∀ i j, B i j=1 ∨ B i j= -1)
    (keep : preserves A e ∧ preserves R e)
    (tr : ∀ i j, ∃ g : Equiv.Perm (Vert 71), preserves A g ∧ preserves R g ∧ g i=j)
    {d : ℤ} (small : d^2 ≤ 147) (adiag : ∀ i, A i i=d)
    (aoff : ∀ i j, i ≠ j → A i j=1 ∨ A i j= -1)
    (diag : ∀ i, R i i=283+d^2) (off : ∀ i j, i ≠ j → R i j ≤ 0) : False := by
  have diff (g : Equiv.Perm (Vert 71)) (a : preserves A g) (b : preserves R g) :
      preserves (dot B) g := by
    intro i j
    have eq := b i j
    rw [sum,sum,a.dot_eq] at eq
    exact add_left_cancel eq
  have ha : homogeneous A := by
    intro i j
    obtain ⟨g,a,_,z⟩ := tr i j
    exact ⟨g,a,z⟩
  have hr : homogeneous R := by
    intro i j
    obtain ⟨g,_,b,z⟩ := tr i j
    exact ⟨g,b,z⟩
  have hf : homogeneous (dot B) := by
    intro i j
    obtain ⟨g,a,b,z⟩ := tr i j
    exact ⟨g,diff g a b,z⟩
  have sym (r : Rel 71) (i j : Vert 71) : dot r i j=dot r j i := by
    simp only [dot,mul_comm (r i _)]
  have fa : Form e A := ⟨asym,ca,keep.1,ha.regular⟩
  have fr : Form e R := ⟨fun i j => by rw [sum,sum,sym A i j,sym B i j],
    cr,keep.2,hr.regular⟩
  have ff : Form e (dot B) := ⟨sym B,fun t => diff (turn t) (ca t) (cr t),
    diff e keep.1 keep.2,hf.regular⟩
  obtain ⟨t,eq,upper⟩ := bridge_bound m cy rows bit ff hf
  have l := linear_bound (by decide) m fa ha d 1 1 adiag (fun i j ne => by
    rcases aoff i j ne with u|u <;> omega)
  have u := linear_bound (by decide) m fa ha d (-1) 1 adiag (fun i j ne => by
    rcases aoff i j ne with u|u <;> omega)
  have w := linear_bound (by decide) m fr hr (283+d^2) (-1) 0 diag
    (fun i j ne => by have := off i j ne; omega)
  have add : eig R=eig A ^ 2 + eig (dot B) := by
    have x : internal R=internal (dot A)+internal (dot B) := by
      simp [internal,left,block,sum,sum_add_distrib]
    have y : external R=external (dot A)+external (dot B) := by
      simp [external,bridge,block,sum,sum_add_distrib]
    rw [eig,x,y,inside_dot ca,outside_dot fa,eig,eig]
    ring
  exact gaps (a := eig A) small (by omega) (by omega) upper

end Book.PageParity.Mix

/-! ## PageHalfOrbit -/

/-!
# Splitting a Sylow orbit inside a nontransitive normal subgroup

Take the orbit H of such a normal subgroup and a 71-point
Sylow orbit K contained in H. If no element splits K, each
square preserves K since H has size at most 142. Every conjugate
of the Sylow group consists of squares in the normal subgroup.
The Frattini argument now forces its normalizer to be transitive.
-/

namespace Book.PageParity.Half
open Subgroup MulAction
local instance halfPrime : Fact (Nat.Prime 71) := ⟨by decide⟩
variable {G X : Type} [Group G] [MulAction G X]

private def fixes (G : Type) [Group G] [MulAction G X] (B : Set X) : Subgroup G where
  carrier := {g | ∀ y, g • y ∈ B ↔ y ∈ B}
  one_mem' := fun y => by rw [one_smul]
  mul_mem' := fun {g h} hg hh y => by rw [mul_smul]; exact (hg _).trans (hh _)
  inv_mem' := fun {g} hg y => by simpa using (hg (g⁻¹ • y)).symm

private theorem preimage (g : G) (B : Set X) :
    ((MulAction.toPerm g) ⁻¹' B).ncard=B.ncard := by
  rw [Set.ncard_preimage_of_injective_subset_range (MulAction.toPerm g).injective
    (by rw [(MulAction.toPerm g).surjective.range_eq]; exact Set.subset_univ _)]

private theorem square [Fintype X] (H B : Set X) (sub : B ⊆ H)
    (n : B.ncard=71) (half : H.ncard ≤ 142) (g : G)
    (stable : ∀ y, g • y ∈ H ↔ y ∈ H)
    (whole : ∀ z ∈ B, ∀ w ∈ B, g • z ∈ B → g • w ∈ B) :
    g*g ∈ fixes G B := by
  let T := (MulAction.toPerm g) ⁻¹' B
  have ht : T.ncard=71 := (preimage g B).trans n
  have stay : B ⊆ (MulAction.toPerm (g*g)) ⁻¹' B := by
    intro y hy
    change (g*g) • y ∈ B
    rw [mul_smul]
    by_cases seen : ∃ z ∈ B, g • z ∈ B
    · obtain ⟨z,hz,q⟩ := seen
      exact whole z hz _ (whole z hz y hy q) q
    have disj : Disjoint B T := Set.disjoint_left.mpr (fun {z} h hz => seen ⟨z,h,hz⟩)
    have un : B ∪ T=H := by
      apply Set.eq_of_subset_of_ncard_le
        (Set.union_subset sub (fun y hy => (stable y).mp (sub hy)))
      rw [Set.ncard_union_eq disj,n,ht]
      exact half
    have inU : g • y ∈ B ∪ T := un.symm ▸ (stable y).mpr (sub hy)
    exact inU.resolve_left (fun h => seen ⟨y,hy,h⟩)
  have eq := Set.eq_of_subset_of_ncard_le stay (preimage (g*g) B).le
  intro y
  change y ∈ (MulAction.toPerm (g*g)) ⁻¹' B ↔ y ∈ B
  rw [← eq]

theorem orbit_stable (D : Subgroup G) (x y : X) (d : D) :
    d • y ∈ orbit D x ↔ y ∈ orbit D x := by
  refine ⟨fun h => ?_,fun h => mapsTo_smul_orbit d x h⟩
  simpa only [inv_smul_smul] using mapsTo_smul_orbit d⁻¹ x h

theorem orbit_incl {P D : Subgroup G} (le : P ≤ D) (x : X) :
    orbit P x ⊆ orbit D x := by
  rintro y ⟨⟨s,hs⟩,rfl⟩
  exact ⟨⟨s,le hs⟩,rfl⟩

variable [Finite G] [IsPretransitive G X] [Fintype X]

private theorem divisor (sz : Fintype.card X=284) (D : Subgroup G) [D.Normal]
    (x : X) : (orbit D x).ncard ∣ 284 := by
  let H := stabilizer G x
  have eq : D.relIndex H * H.index = H.relIndex D * D.index := by
    rw [← index_inf,← index_inf,inf_comm]
  obtain ⟨k,hk⟩ := relIndex_dvd_index_of_normal D H
  rw [hk,mul_left_comm (H.relIndex D)] at eq
  have div : H.relIndex D ∣ H.index :=
    ⟨k,Nat.eq_of_mul_eq_mul_left (D.subgroupOf H).index_pos eq⟩
  change ((stabilizer G x).subgroupOf D).index ∣ (stabilizer G x).index at div
  rwa [stabilizer_subgroupOf,index_stabilizer,index_stabilizer_of_transitive,
    Nat.card_eq_fintype_card,sz] at div

variable [FaithfulSMul G X] {c : X → X → Bool}

theorem splits (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (S : Sylow 71 G) (D : Subgroup G) [D.Normal]
    (le : (S : Subgroup G) ≤ D) (x : X) (half : (orbit D x).ncard ≤ 142) :
    ∃ g : D, ∃ z ∈ orbit S x, ∃ w ∈ orbit S x,
      g • z ∈ orbit S x ∧ g • w ∉ orbit S x := by
  by_contra! whole
  let N := normalizer (S : Set G)
  let B := orbit S x
  let K := fixes G B
  have card := (necessary_284 sz hs red blue inv).1 S
  have n : B.ncard=71 := Small.prime_orbit sz hs red blue inv S card x
  have core : (S : Subgroup G) ≤ K.normalCore := by
    intro s ht g
    let u := g*s^36*g⁻¹
    have hu : u ∈ D := (inferInstance : D.Normal).conj_mem _ (D.pow_mem (le ht) _) g
    have o : s^71=1 := by
      have p : (⟨s,ht⟩ : S)^Nat.card S=1 := pow_card_eq_one'
      rw [card] at p
      exact congrArg Subtype.val p
    have eq : u*u=g*s*g⁻¹ := by
      unfold u
      rw [show g*s^36*g⁻¹*(g*s^36*g⁻¹)=g*(s^36*s^36)*g⁻¹ by group,
        ← pow_add,show 36+36=71+1 from rfl,pow_succ,o,one_mul]
    rw [← eq]
    exact square (orbit D x) B (orbit_incl le x) n half u
      (fun y => orbit_stable D x y ⟨u,hu⟩) (whole ⟨u,hu⟩)
  have full : orbit N x=Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x y
    have h : g ∈ N ⊔ K.normalCore := by
      rw [show N=normalizer (S : Set G) from rfl,S.normalizer_sup_eq_top' core]
      exact mem_top _
    obtain ⟨t,ht,d,hd,rfl⟩ := mem_sup_of_normal_right.mp h
    have f : d • x ∈ B := ((K.normalCore_le hd) x).mpr (mem_orbit_self x)
    obtain ⟨⟨k,hk⟩,e⟩ := f
    change k • x=d • x at e
    exact ⟨⟨t*k,N.mul_mem ht (le_normalizer hk)⟩,by
      change (t*k) • x=(t*d) • x
      rw [mul_smul,mul_smul,e]⟩
  have small := Small.not_full sz hs red blue inv S N card le_normalizer
    (show ((S : Subgroup G).subgroupOf N).Normal from
      (inferInstance : ((S : Subgroup G).subgroupOf (normalizer (S : Subgroup G))).Normal)) x
  rw [full,Set.ncard_univ,Nat.card_eq_fintype_card,sz] at small
  omega

theorem half_size (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (S : Sylow 71 G) (D : Subgroup G) [D.Normal]
    (le : (S : Subgroup G) ≤ D) (x : X) (nt : ¬ IsPretransitive D X) :
    (orbit D x).ncard=142 := by
  obtain ⟨k,hk⟩ := divisor sz D x
  have big : 2 ≤ k := by
    by_contra! lt
    rcases show k=0 ∨ k=1 by omega with h|h
    · rw [h,mul_zero] at hk; omega
    rw [h,mul_one] at hk
    exact nt (Small.transitive_of_full_orbit D x (by rw [Nat.card_eq_fintype_card,sz,hk]))
  have half : (orbit D x).ncard ≤ 142 := by
    have u := Nat.mul_le_mul_left (orbit D x).ncard big
    omega
  obtain ⟨g,_,_,w,hw,_,gw⟩ := splits sz hs red blue inv S D le x half
  have large : 71 < (orbit D x).ncard := by
    by_contra! h
    have n := Small.prime_orbit sz hs red blue inv S ((necessary_284 sz hs red blue inv).1 S) x
    have eq := Set.eq_of_subset_of_ncard_le (orbit_incl le x) (by omega)
    exact gw (eq.symm ▸ mapsTo_smul_orbit g x ((orbit_incl le x) hw))
  have upper : k < 4 := by
    by_contra! h
    have u := Nat.mul_le_mul_left (orbit D x).ncard h
    omega
  rcases show k=2 ∨ k=3 by omega with h|h <;> rw [h] at hk <;> omega

end Book.PageParity.Half

/-! ## PageHalfFrame -/

/-!
# Coordinates on two normal orbits
-/

namespace Book.PageParity.Half
open Subgroup MulAction PrimeCycle
local instance panelPrime : Fact (Nat.Prime 71) := ⟨by decide⟩
variable {G X : Type} [Group G] [MulAction G X]

abbrev Space := Bool × Vert 71

structure Panel (D : Subgroup G) (x : X) where
  e : Space ≃ X
  first : ∀ i, e i ∈ orbit D x ↔ i.1=false
  rotate : ∀ t, ∃ g : G, ∀ b i, g • e (b,i)=e (b,shift t i)
  mixed : ∃ (g : D) (u v : ZMod 71),
    (e.symm (g • e (false,false,u))).2.1 ≠ (e.symm (g • e (false,false,v))).2.1

variable [Finite G]

private theorem generator (P : Subgroup G) (cp : Nat.card P=71) :
    ∃ r : ZMod 71 → G, (∀ u v, r (u+v)=r u*r v) ∧
      (∀ y, y ∈ P ↔ ∃ x, r x=y) := by
  obtain ⟨a,oa⟩ := exists_prime_orderOf_dvd_card' (G := P) 71 (by rw [cp])
  have o : orderOf a.val=71 := by simpa using oa
  have ne : a ≠ 1 := by intro h; rw [h,orderOf_one] at oa; omega
  let r (i : ZMod 71) := a.val^i.val
  refine ⟨r,?_,?_⟩
  · intro u v
    unfold r
    rw [← pow_add,pow_eq_pow_iff_modEq,o,← ZMod.natCast_eq_natCast_iff]
    simp
  intro y
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := mem_powers_of_prime_card (g' := (⟨y,hy⟩ : P)) cp ne
    refine ⟨k,?_⟩
    unfold r
    rw [ZMod.val_natCast,← o,pow_mod_orderOf]
    exact congrArg Subtype.val hk
  rintro ⟨i,rfl⟩
  exact P.pow_mem a.property i.val

variable [Fintype X] [FaithfulSMul G X] [IsPretransitive G X] {c : X → X → Bool}

theorem panel (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (S : Sylow 71 G) (D : Subgroup G) [D.Normal]
    (le : (S : Subgroup G) ≤ D) (x : X) (nt : ¬ IsPretransitive D X) :
    Nonempty (Panel D x) := by
  classical
  have half (v : X) := half_size sz hs red blue inv S D le v nt
  have cp := (necessary_284 sz hs red blue inv).1 S
  have size (v : X) := Small.prime_orbit sz hs red blue inv S cp v
  obtain ⟨r,add,ran⟩ := generator (S : Subgroup G) cp
  obtain ⟨y,hy⟩ : ∃ y, y ∉ orbit D x := by
    by_contra! bad
    exact nt (Small.transitive_of_full_orbit D x (by rw [Set.eq_univ_of_forall bad,Set.ncard_univ]))
  have complement : orbit D y=(orbit D x)ᶜ := by
    have sub : orbit D y ⊆ (orbit D x)ᶜ := by
      intro u hu h
      exact hy ((orbit_eq_iff.mpr hu).symm.trans (orbit_eq_iff.mpr h) |>.le (mem_orbit_self y))
    apply Set.eq_of_subset_of_ncard_le sub
    rw [Set.ncard_compl,Nat.card_eq_fintype_card,sz,half,half]
  let start (i : Bool) := if i then y else x
  choose g z hz w hw stay leave using fun i : Bool =>
    splits sz hs red blue inv S D le (start i) (half (start i)).le
  let next (i : Bool) := g i • w i
  have inD (i : Bool) : next i ∈ orbit D (start i) :=
    mapsTo_smul_orbit (g i) _ ((orbit_incl le _) (hw i))
  have disj (i : Bool) : Disjoint (orbit S (start i)) (orbit S (next i)) := by
    apply Set.disjoint_left.mpr
    intro u a b
    exact leave i ((orbit_eq_iff.mpr b).symm.trans (orbit_eq_iff.mpr a) |>.le
      (mem_orbit_self (next i)))
  have both (i : Bool) : orbit S (start i) ∪ orbit S (next i)=orbit D (start i) := by
    apply Set.eq_of_subset_of_ncard_le
      (Set.union_subset (orbit_incl le _) ((orbit_incl le _).trans (orbit_eq_iff.mpr (inD i)).le))
    rw [Set.ncard_union_eq (disj i),size,size,half]
  let head (i b : Bool) := if b then next i else start i
  let f : Space → X := fun a => r a.2.2 • head a.1 a.2.1
  have cover (i b : Bool) (v : X) : v ∈ orbit S (head i b) ↔ ∃ t, f (i,b,t)=v := by
    constructor
    · rintro ⟨⟨k,hk⟩,rfl⟩
      obtain ⟨t,rfl⟩ := (ran _).mp hk
      exact ⟨t,rfl⟩
    rintro ⟨t,rfl⟩
    exact ⟨⟨_,(ran (r t)).mpr ⟨t,rfl⟩⟩,rfl⟩
  have side (i : Bool) (v : X) : v ∈ orbit D (start i) ↔ ∃ b t, f (i,b,t)=v := by
    rw [← both]
    constructor
    · rintro (h|h)
      · exact ⟨false,(cover i false v).mp h⟩
      exact ⟨true,(cover i true v).mp h⟩
    rintro ⟨b,t,rfl⟩
    cases b
    · exact Or.inl ((cover i false _).mpr ⟨t,rfl⟩)
    exact Or.inr ((cover i true _).mpr ⟨t,rfl⟩)
  have surj : Function.Surjective f := by
    intro v
    by_cases l : v ∈ orbit D x
    · obtain ⟨b,t,a⟩ := (side false v).mp l
      exact ⟨(false,b,t),a⟩
    have m : v ∈ orbit D y := by rw [complement]; exact l
    obtain ⟨b,t,a⟩ := (side true v).mp m
    exact ⟨(true,b,t),a⟩
  have card : Fintype.card Space=Fintype.card X := by simp [Space,Vert,ZMod.card,sz]
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,card⟩)
  have first (a : Space) : E a ∈ orbit D x ↔ a.1=false := by
    rcases a with ⟨i,b,t⟩
    cases i
    · exact iff_of_true ((side false _).mpr ⟨b,t,rfl⟩) rfl
    have o : E (true,b,t) ∈ orbit D y := (side true _).mpr ⟨b,t,rfl⟩
    rw [complement] at o
    exact iff_of_false o (by simp)
  refine ⟨⟨E,first,?_,?_⟩⟩
  · intro t
    refine ⟨r t,fun b i => ?_⟩
    change r t • f (b,i)=f (b,shift t i)
    simp [f,shift,add_comm i.2 t,add,← mul_smul]
  obtain ⟨u,hu⟩ := (cover false false _).mp (hz false)
  obtain ⟨v,hv⟩ := (cover false false _).mp (hw false)
  obtain ⟨a,ha⟩ := (cover false false _).mp (stay false)
  change E (false,false,u)=_ at hu
  change E (false,false,v)=_ at hv
  change E (false,false,a)=_ at ha
  refine ⟨g false,u,v,?_⟩
  rw [hu,hv,← ha,E.symm_apply_apply]
  intro eq
  have fy := (first (E.symm (next false))).mp (by rw [E.apply_symm_apply]; exact inD false)
  have rep : E (false,false,(E.symm (next false)).2.2)=next false := by
    change false=(E.symm (next false)).2.1 at eq
    refine Eq.trans ?_ (E.apply_symm_apply (next false))
    exact congrArg E (Prod.ext fy.symm (Prod.ext eq rfl))
  exact leave false ((cover false false _).mpr ⟨_,rep⟩)

end Book.PageParity.Half

/-! ## PageQuasi -/

/-!
# Every transitive symmetry group of a counterexample is quasiprimitive

No nontrivial normal subgroup can be intransitive. Its orbits
would be two halves of size 142, interlaced by a mixing element
on the 71-point cycles in the first half. Apply the arithmetic
bound for the Gram matrix of that half.
-/

namespace Book.PageParity
open Subgroup MulAction PrimeCycle Finset
local instance quasiPrime : Fact (Nat.Prime 71) := ⟨by decide⟩
variable {G X : Type} [Group G] [MulAction G X]

namespace Half.Panel
variable {D : Subgroup G} {x : X} (F : Panel D x)

def label (g : D) (i : Vert 71) := (F.e.symm (g • F.e (false,i))).2

theorem act (g : D) (i : Vert 71) :
    F.e (false,F.label g i) = g • F.e (false,i) := by
  let t := F.e.symm (g • F.e (false,i))
  have h : t.1=false := (F.first t).mp (by
    unfold t
    rw [F.e.apply_symm_apply,orbit_stable,F.first])
  change F.e (false,t.2)=_
  refine Eq.trans ?_ (F.e.apply_symm_apply (g • F.e (false,i)))
  exact congrArg F.e (Prod.ext h.symm rfl)

private theorem cancel (g : D) (i : Vert 71) : F.label g⁻¹ (F.label g i)=i := by
  have eq : F.e (false,F.label g⁻¹ (F.label g i))=F.e (false,i) := by
    rw [F.act,F.act,inv_smul_smul]
  exact congrArg Prod.snd (F.e.injective eq)

def induced (g : D) : Equiv.Perm (Vert 71) where
  toFun := F.label g
  invFun := F.label g⁻¹
  left_inv := F.cancel g
  right_inv := fun i => by simpa only [inv_inv] using F.cancel g⁻¹ i

theorem trans (i j : Vert 71) : ∃ g : D, F.induced g i=j := by
  obtain ⟨s,hs⟩ := (F.first (false,i)).mpr rfl
  obtain ⟨t,ht⟩ := (F.first (false,j)).mpr rfl
  have eq : F.e (false,F.label (t*s⁻¹) i)=F.e (false,j) := by
    rw [F.act,← hs,mul_smul,inv_smul_smul]
    exact ht
  exact ⟨t*s⁻¹,congrArg Prod.snd (F.e.injective eq)⟩

theorem mixes : ∃ g : D, PrimeCycle.Mix (F.induced g) := by
  obtain ⟨g,u,v,h⟩ := F.mixed
  refine ⟨g,fun eq => ?_⟩
  have q := (eq u).trans (eq v).symm
  have inj : Function.Injective spin := by
    intro a b t
    cases a <;> cases b <;> simp_all [spin]
  exact h (inj q)

variable [Fintype X] [DecidableEq X] [IsPretransitive G X] {c : X → X → Bool}

private theorem same (inv : Preserves G c) (g : G) (i j : X) :
    shifted c (g • i) (g • j) = shifted c i j := by
  rw [shifted,shifted,Small.cost_uniform inv (g • i) i]
  by_cases e : i=j
  · subst j; simp [diag]
  rw [ite_eq_right ((MulAction.injective g).ne e),ite_eq_right e,
    off _ _ ((MulAction.injective g).ne e),off _ _ e,inv _ _ _ e]

private theorem same_dot (inv : Preserves G c) (g : G) (i j : X) :
    dot (shifted c) (g • i) (g • j) = dot (shifted c) i j :=
  preserves.dot_eq (e := MulAction.toPerm g) (r := shifted c) (same inv g) i j

set_option maxHeartbeats 600000 in
theorem impossible (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (F : Panel D x) : False := by
  let a (i : Vert 71) := F.e (false,i)
  let b (i : Vert 71) := F.e (true,i)
  let A : Rel 71 := fun i j => shifted c (a i) (a j)
  let B : Rel 71 := fun i j => shifted c (a i) (b j)
  let R : Rel 71 := fun i j => dot (shifted c) (a i) (a j)
  have keep (g : D) : preserves A (F.induced g) ∧ preserves R (F.induced g) := by
    constructor
    · intro i j
      change shifted c (F.e (false,F.label g i)) (F.e (false,F.label g j))=_
      rw [F.act,F.act]
      exact same inv g.val _ _
    intro i j
    change dot (shifted c) (F.e (false,F.label g i)) (F.e (false,F.label g j))=_
    rw [F.act,F.act]
    exact same_dot inv g.val _ _
  have transitive (i j : Vert 71) :
      ∃ g : Equiv.Perm (Vert 71), preserves A g ∧ preserves R g ∧ g i=j := by
    obtain ⟨g,h⟩ := F.trans i j
    exact ⟨F.induced g,(keep g).1,(keep g).2,h⟩
  have ha : homogeneous A := by
    intro i j
    obtain ⟨g,h⟩ := F.trans i j
    exact ⟨F.induced g,(keep g).1,h⟩
  have rows (i : Vert 71) : row B i+row A i=2*cost c x+2 := by
    have q : (∑ z : Space, shifted c (a i) (F.e z))=row (shifted c) (a i) :=
      Fintype.sum_equiv F.e _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_bool,shifted_row,Small.cost_uniform inv (a i) x] at q
    exact q
  have ne (i j : Vert 71) (h : i ≠ j) : a i ≠ a j :=
    F.e.injective.ne (by simp [h])
  have sign (v w : X) (h : v ≠ w) : shifted c v w=1 ∨ shifted c v w= -1 := by
    rw [shifted,ite_eq_right h,add_zero]
    rcases (valid hs).2 v w h with u|u <;> omega
  have nonpos := shifted_nonpos (n := 72) (by omega) hs red blue
  have est := cost_bound hs nonpos
  simp_rw [fun z => Small.cost_uniform inv z x] at est
  rw [sum_const,card_univ,sz,nsmul_eq_mul] at est
  have bound : cost c x^2 ≤ 147 := by omega
  obtain ⟨g,m⟩ := F.mixes
  refine Mix.half_impossible (A := A) (B := B) (R := R) m ?_ ?_ (fun i j => shifted_sym hs (a i) (a j))
    ?_ ?_ ?_ ?_ (keep g) transitive bound ?_
    (fun i j h => sign _ _ (ne i j h)) ?_ (fun i j h => nonpos _ _ (ne i j h))
  · intro t i j
    obtain ⟨u,h⟩ := F.rotate t
    unfold B a b
    rw [← h,← h,same inv]
  · intro t i j
    obtain ⟨u,h⟩ := F.rotate t
    unfold A a
    rw [← h,← h,same inv]
  · intro t i j
    obtain ⟨u,h⟩ := F.rotate t
    unfold R a
    rw [← h,← h,same_dot inv]
  · intro i j
    have q : R i j=∑ z : Space, shifted c (a i) (F.e z)*shifted c (a j) (F.e z) :=
      (Fintype.sum_equiv F.e _ _ (fun _ => rfl)).symm
    rw [q,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
    rfl
  · intro i j
    exact add_right_cancel ((rows i).trans ((rows j).symm.trans (by rw [ha.regular i j])))
  · exact fun i j => sign _ _ (F.e.injective.ne (by simp))
  · intro i
    unfold A
    rw [shifted,diag,ite_eq_left rfl,zero_add,Small.cost_uniform inv (a i) x]
  intro i
  unfold R
  rw [shifted_diag hs,sz,Small.cost_uniform inv (a i) x]
  rfl

end Half.Panel

variable [Fintype X] [Finite G] [FaithfulSMul G X] [IsPretransitive G X]
    {c : X → X → Bool}

theorem quasiprimitive_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (D : Subgroup G) [D.Normal] (non : D ≠ ⊥) :
    IsPretransitive D X := by
  classical
  let S : Sylow 71 G := Classical.arbitrary _
  have yes : 71 ∣ Nat.card D := by
    by_contra h
    exact non (normal_trivial_284 sz hs red blue inv D h)
  have le := Small.sylow_le S ((necessary_284 sz hs red blue inv).1 S) D yes
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card X by omega)
  by_contra nt
  obtain ⟨F⟩ := Half.panel sz hs red blue inv S D le x nt
  exact Half.Panel.impossible sz hs red blue inv F

end Book.PageParity
