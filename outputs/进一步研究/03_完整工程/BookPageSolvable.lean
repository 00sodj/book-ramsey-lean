import BookRamsey
import BookPageAction
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Solvable

/-! ## PageCommutator -/

/-!
# Conjugation on a family of patterns

Let A be normal and let P have order 71. A predicate on A closed
under multiplication, containing the stabilizer of a point of
small A-orbit, must contain the commutators with P whenever two
of its P-conjugates coincide.
-/

namespace Book.PageParity.Small
open MulAction Subgroup
variable {G X : Type} [Group G] [MulAction G X]
variable {A P : Subgroup G} [A.Normal]

def act (u : P) (s : A) : A :=
  ⟨u.val*s.val*u.val⁻¹,(inferInstance : A.Normal).conj_mem _ s.property _⟩

theorem act_one (s : A) : act (1:P) s = s := by
  apply Subtype.ext
  simp [act]

theorem act_mul (u v : P) (s : A) : act (u*v) s = act u (act v s) := by
  apply Subtype.ext
  simp [act,mul_assoc]

theorem transport (u : P) (s : A) (x : X) :
    act u s • (u • x) = u • (s • x) := by
  change (u.val*s.val*u.val⁻¹) • (u.val • x) = u.val • (s.val • x)
  rw [mul_smul,inv_smul_smul,mul_smul]

private theorem stable (cp : Nat.card P=71) (B : A → Prop)
    {u v : P} (ne : u ≠ v) (eq : ∀ s, B (act u s) ↔ B (act v s)) :
    ∀ w : P, ∀ s, B (act w s) ↔ B s := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  let q := v*u⁻¹
  have nq : q ≠ 1 := fun e => ne (mul_inv_eq_one.mp e).symm
  have step (s : A) : B (act q s) ↔ B s := by
    have h := eq (act u⁻¹ s)
    rw [← act_mul,mul_inv_cancel,act_one,← act_mul] at h
    exact h.symm
  intro w s
  obtain ⟨k,rfl⟩ := mem_powers_of_prime_card (g' := w) cp nq
  change B (act (q^k) s) ↔ B s
  induction k with
  | zero => rw [pow_zero,act_one]
  | succ k ih => rw [pow_succ',act_mul,step,ih]

theorem commutator [Finite X] (cp : Nat.card P=71) (z : X)
    (few : (orbit A z).ncard ≤ 4) (B : A → Prop)
    (fix : ∀ s : A, s • z=z → B s)
    (mul : ∀ s t, B s → B t → B (s*t))
    {u v : P} (ne : u ≠ v) (eq : ∀ s, B (act u s) ↔ B (act v s))
    (a : P) (b : A) : B (b⁻¹ * act a b) := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  let _ : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have st := stable cp B ne eq
  have dup : ∃ i j : P, i ≠ j ∧ act i b • z = act j b • z := by
    by_contra! no
    let f : P → orbit A z := fun i => ⟨act i b • z,act i b,rfl⟩
    have inj : Function.Injective f := by
      intro i j e
      exact of_not_not fun h => no i j h (congrArg Subtype.val e)
    have d := Nat.card_le_card_of_injective f inj
    rw [cp,Nat.card_coe_set_eq] at d
    omega
  obtain ⟨i,j,hij,e⟩ := dup
  have d := fix ((act i b)⁻¹ * act j b) (by rw [mul_smul,← e,inv_smul_smul])
  let q := i⁻¹*j
  have nq : q ≠ 1 := fun h => hij (inv_mul_eq_one.mp h)
  have base : B (b⁻¹ * act q b) := by
    apply (st i _).mp
    rw [show act i (b⁻¹*act q b) = (act i b)⁻¹ * act j b by
      apply Subtype.ext
      simp only [act,q,coe_mul,coe_inv]
      group]
    exact d
  obtain ⟨k,rfl⟩ := mem_powers_of_prime_card (g' := a) cp nq
  change B (b⁻¹ * act (q^k) b)
  induction k with
  | zero => rw [pow_zero,act_one,inv_mul_cancel]; exact fix 1 (one_smul _ _)
  | succ k ih =>
    have step := mul _ _ base ((st q _).mpr ih)
    rw [show b⁻¹ * act (q^(k+1)) b =
        (b⁻¹ * act q b) * act q (b⁻¹ * act (q^k) b) by
      rw [pow_succ',act_mul]
      apply Subtype.ext
      simp only [act,coe_mul,coe_inv]
      group]
    exact step

end Book.PageParity.Small

/-! ## PageDistance -/

/-!
# Distinct rows separate more than 64 columns at order 284
-/

namespace Book.PageParity.Small
open MulAction Finset
variable {G X : Type} [Group G] [MulAction G X] [DecidableEq X]
variable {c : X → X → Bool}

def dye (c : X → X → Bool) (i j : X) := if i=j then false else c i j

theorem dye_inv (inv : Preserves G c) (g : G) (i j : X) :
    dye c (g • i) (g • j) = dye c i j := by
  by_cases e : i=j
  · simp [dye,e]
  simp [dye,(MulAction.injective g).ne e,e,inv _ _ _ e]

variable [Fintype X] [IsPretransitive G X]

theorem cost_uniform (inv : Preserves G c) (x y : X) :
    cost c x=cost c y := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x y
  unfold cost row
  congr 1
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro z
  change matrix c x z = matrix c (g • x) (g • z)
  by_cases e : x=z
  · simp [e,diag]
  rw [off _ _ e,off _ _ ((MulAction.injective g).ne e),inv _ _ _ e]

theorem distance (sz : Fintype.card X=284)
    (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (i j : X) (ne : i ≠ j) :
    64 < (univ.filter fun z => dye c i z ≠ dye c j z).card := by
  have nonpos := shifted_nonpos (n := 72) (by omega) hs red blue
  have e := cost_bound hs nonpos
  simp_rw [fun x => cost_uniform inv x i] at e
  rw [sum_const,card_univ,sz,nsmul_eq_mul] at e
  have bound : cost c i^2 ≤ 147 := by omega
  let C := univ.filter fun z => dye c i z = dye c j z
  let R := (C.erase i).erase j
  let f (z : X) := (shifted c i z + shifted c j z)^2
  have h (z : X) (hz : z ∈ R) : f z=4 := by
    obtain ⟨nj,ni,eq⟩ := (show z ≠ j ∧ z ≠ i ∧ dye c i z = dye c j z by
      simpa [R,C] using hz)
    rw [dye,dye,ite_eq_right (Ne.symm ni),ite_eq_right (Ne.symm nj)] at eq
    unfold f shifted
    rw [ite_eq_right (Ne.symm nj),ite_eq_right (Ne.symm ni),off _ _ (Ne.symm ni),
      off _ _ (Ne.symm nj),eq]
    cases c j z <;> decide
  have lower : (∑ z ∈ R, f z) ≤ ∑ z, f z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _)
  have all : (∑ z, f z) = dot (shifted c) i i + dot (shifted c) j j +
      2 * dot (shifted c) i j := by
    unfold dot f
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,all,shifted_diag hs,shifted_diag hs,
    cost_uniform inv j i,sz] at lower
  have n := nonpos _ _ ne
  have a : R.card ≤ 215 := by omega
  have b := pred_card_le_card_erase (s := C) (a := i)
  have d := pred_card_le_card_erase (s := C.erase i) (a := j)
  have t := card_filter_add_card_filter_not (s := (univ : Finset X))
    (fun z => dye c i z = dye c j z)
  rw [card_univ,sz] at t
  unfold R at a
  unfold C at a b d
  rw [show (univ.filter fun z => dye c i z ≠ dye c j z) =
      univ.filter fun z => ¬ dye c i z = dye c j z by ext z; simp]
  omega

end Book.PageParity.Small

/-! ## PagePattern -/

/-!
# Column patterns on orbits of at most four vertices

The footprint of a column records where its colour agrees with
the colour at the first row. This identifies complementary columns
because their stabilizers are identical. The set of matching in a
second orbit uses exact equality, including the choice of colour.
-/

namespace Book.PageParity.Small
open Finset MulAction
open scoped Classical
variable {G X : Type} [Group G] [MulAction G X] [DecidableEq X] [Fintype X]
variable (A : Subgroup G) {P : Subgroup G} {c : X → X → Bool} {i y : X}

noncomputable def footprint (c : X → X → Bool) (i z : X) : Finset X :=
  (orbit A i).toFinset.filter fun x => dye c x z = dye c i z

noncomputable def matching (c : X → X → Bool) (i y : X) (u : P) : Finset X :=
  (orbit A y).toFinset.filter fun v =>
    ∀ x ∈ orbit A i, dye c x (u • v) = dye c x (u • y)

variable {A}

omit [Fintype X] [DecidableEq X] in
private theorem in_orbit (s : A) (x : X) (hx : x ∈ orbit A i) : s • x ∈ orbit A i := by
  obtain ⟨t,rfl⟩ := hx
  exact ⟨s*t,mul_smul s t i⟩

private theorem mem_footprint (z x : X) : x ∈ footprint A c i z ↔
    x ∈ orbit A i ∧ dye c x z = dye c i z := by
  simp [footprint]

theorem mem_matching (u : P) (v : X) : v ∈ matching A c i y u ↔
    v ∈ orbit A y ∧ ∀ x ∈ orbit A i, dye c x (u • v) = dye c x (u • y) := by
  simp [matching]

theorem mem_self (A : Subgroup G) (c : X → X → Bool) (i y : X) (u : P) :
    y ∈ matching A c i y u := (mem_matching _ _).mpr ⟨mem_orbit_self _,fun _ _ => rfl⟩

private def keeps (W : Finset X) (s : A) : Prop :=
  ∀ x ∈ orbit A i, s • x ∈ W ↔ x ∈ W

private theorem keeps_iff (s : A) (z : X) :
    keeps (i := i) (footprint A c i z) s ↔
      ∀ x ∈ orbit A i, dye c (s • x) z = dye c x z := by
  have same (u v w : Bool) : (u=w ↔ v=w) ↔ u=v := by decide +revert
  unfold keeps
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [mem_footprint,mem_footprint,and_iff_right hx,and_iff_right (in_orbit s x hx),same]

variable [A.Normal]

private theorem keeps_act (inv : Preserves G c) (u : P) (i y : X) (s : A) :
    keeps (i := i) (footprint A c i (u • y)) (act u s) ↔
      s • y ∈ matching A c i y u := by
  let r := act u s
  have equiv (x : X) : dye c (r • x) (u • (s • y)) = dye c x (u • y) := by
    rw [← transport]
    exact dye_inv inv r.val _ _
  rw [keeps_iff,mem_matching,and_iff_right (show s • y ∈ orbit A y from ⟨s,rfl⟩)]
  constructor
  · intro h x hx
    have w := equiv (r⁻¹ • x)
    rw [smul_inv_smul] at w
    have w' := h _ (in_orbit r⁻¹ x hx)
    change dye c (r • (r⁻¹ • x)) _ = _ at w'
    rw [smul_inv_smul] at w'
    exact w.trans w'.symm
  · intro h x hx
    exact (h _ (in_orbit r x hx)).symm.trans (equiv x)

theorem separate (inv : Preserves G c) (cp : Nat.card P=71)
    (few : ∀ z : X, (orbit A z).ncard ≤ 4)
    (a : P) (b : A) {u v : P}
    (diff : dye c i (u • y) ≠ dye c ((b⁻¹ * act a b) • i) (u • y))
    (same : footprint A c i (u • y) = footprint A c i (v • y))
    (m : matching A c i y u = matching A c i y v) : u=v := by
  by_contra ne
  let W := footprint A c i (u • y)
  let B : A → Prop := keeps (i := i) W
  have fix (s : A) (h : s • (u • y)=u • y) : B s := by
    apply (keeps_iff _ _).mpr
    intro x _
    have e := dye_inv inv s.val x (u • y)
    change dye c (s • x) (s • (u • y)) = _ at e
    rwa [h] at e
  have mul (s t : A) (bs : B s) (bt : B t) : B (s*t) := by
    intro x hx
    rw [mul_smul]
    exact (bs _ (in_orbit t x hx)).trans (bt _ hx)
  have eq (s : A) : B (act u s) ↔ B (act v s) := by
    unfold B W
    rw [keeps_act inv,m,same,keeps_act inv]
  have e := commutator cp (u • y) (few _) B fix mul ne eq a b
  exact diff ((keeps_iff _ _).mp e i (mem_orbit_self i)).symm

theorem at_most_two (inv : Preserves G c) (u : P) (t : A)
    (few : (orbit A y).ncard ≤ 4)
    (diff : dye c i (u • y) ≠ dye c (t • i) (u • y)) :
    (matching A c i y u).card ≤ 2 := by
  let D := matching A c i y u
  let r := act u⁻¹ t
  let f : X → X := fun z => r • z
  have no (z : X) (h : z ∈ D) : f z ∉ D := by
    intro h'
    have e := ((mem_matching _ _).mp h).2 i (mem_orbit_self i)
    have e' := ((mem_matching _ _).mp h').2 (t • i) (show t • i ∈ orbit A i from ⟨t,rfl⟩)
    have eq : u • f z = t • (u • z) := by
      unfold f r
      rw [← transport,← act_mul,mul_inv_cancel,act_one]
    rw [eq] at e'
    have w := dye_inv inv t.val i (u • z)
    exact diff (e.symm.trans (w.symm.trans e'))
  have dis : Disjoint D (D.image f) := by
    rw [Finset.disjoint_left]
    intro x h h'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h'
    exact no z hz h
  have sub : D ∪ D.image f ⊆ (orbit A y).toFinset := by
    intro x h
    apply Set.mem_toFinset.mpr
    rcases mem_union.mp h with l|l
    · exact ((mem_matching _ _).mp l).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp l
    exact in_orbit r z ((mem_matching _ _).mp hz).1
  have b := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective D (MulAction.injective r),
    ← Set.ncard_eq_toFinset_card'] at b
  change D.card ≤ 2
  omega

end Book.PageParity.Small

/-! ## PagePatternCount -/

/-!
# At most sixteen distinguishing columns per prime orbit
-/

namespace Book.PageParity.Small
open Finset MulAction
open scoped Classical
variable {G X : Type} [Group G] [MulAction G X] [DecidableEq X] [Fintype X]
variable {A P : Subgroup G} [A.Normal] {c : X → X → Bool} {i y : X}

private noncomputable def second (y : X) (L : Finset X) : X :=
  if h : ∃ x ∈ L, x ≠ y then h.choose else y

omit [Fintype X] in
private theorem second_mem {L : Finset X} (hy : y ∈ L) : second y L ∈ L := by
  unfold second
  split
  · next h => exact h.choose_spec.1
  exact hy

omit [Fintype X] in
private theorem recover {L : Finset X} (hy : y ∈ L) (small : L.card ≤ 2) :
    L = {y,second y L} := by
  unfold second
  split
  · next h =>
      have hx := h.choose_spec
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact insert_subset hy (singleton_subset_iff.mpr hx.1)
      rw [card_insert_of_notMem (by simpa using hx.2.symm),card_singleton]
      exact small
  next h =>
    ext z
    constructor
    · intro hz
      have e : z=y := of_not_not fun ne => h ⟨z,hz,ne⟩
      simp [e]
    · intro hz
      simpa only [show z=y by simpa using hz] using hy

theorem sixteen [Fintype P] (inv : Preserves G c) (cp : Nat.card P=71)
    (few : ∀ z : X, (orbit A z).ncard ≤ 4)
    (a : P) (b : A) (i y : X) (ne : i ≠ (b⁻¹*act a b) • i) :
    (univ.filter fun u : P => dye c i (u • y) ≠
      dye c ((b⁻¹*act a b) • i) (u • y)).card ≤ 16 := by
  let t := b⁻¹*act a b
  let j := t • i
  let O := (orbit A i).toFinset
  let W := (O.erase i).erase j
  let Y := (orbit A y).toFinset
  let D := univ.filter fun u : P => dye c i (u • y) ≠ dye c j (u • y)
  let L (u : P) := matching A c i y u
  let F (u : P) := footprint A c i (u • y)
  let code (u : P) := ((F u).erase i,second y (L u))
  have mem (u : P) : i ∈ F u :=
    mem_filter.mpr ⟨Set.mem_toFinset.mpr (mem_orbit_self i),rfl⟩
  have sm (u : P) (hu : u ∈ D) : (L u).card ≤ 2 :=
    at_most_two inv u t (few y) (mem_filter.mp hu).2
  have hi : i ∈ O := Set.mem_toFinset.mpr (mem_orbit_self i)
  have hj : j ∈ O.erase i :=
    mem_erase.mpr ⟨ne.symm,Set.mem_toFinset.mpr (show t • i ∈ orbit A i from ⟨t,rfl⟩)⟩
  have w : W.card ≤ 2 := by
    have q : O.card ≤ 4 := by unfold O; rw [← Set.ncard_eq_toFinset_card']; exact few i
    unfold W
    rw [card_erase_of_mem hj,card_erase_of_mem hi]
    omega
  have maps : Set.MapsTo code D (↑(W.powerset ×ˢ Y : Finset (Finset X × X))) := by
    intro u hu
    apply mem_product.mpr
    constructor
    · apply mem_powerset.mpr
      intro x hx
      obtain ⟨nx,hx⟩ := mem_erase.mp hx
      obtain ⟨xo,e⟩ := mem_filter.mp hx
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨nx,xo⟩⟩
      rintro rfl
      exact (mem_filter.mp hu).2 e.symm
    · exact Set.mem_toFinset.mpr ((mem_matching u _).mp
        (second_mem (mem_self A c i y u))).1
  have inj : Set.InjOn code D := by
    intro u hu v hv h
    have h1 : (F u).erase i=(F v).erase i := congrArg Prod.fst h
    have h2 : second y (L u)=second y (L v) := congrArg Prod.snd h
    have p : F u=F v := by rw [← insert_erase (mem u),h1,insert_erase (mem v)]
    have q : L u=L v := by
      rw [recover (L := L u) (mem_self A c i y u) (sm u hu),h2,
        ← recover (L := L v) (mem_self A c i y v) (sm v hv)]
    exact separate inv cp few a b (mem_filter.mp hu).2 p q
  have h := card_le_card_of_injOn code maps inj
  rw [card_product,card_powerset] at h
  have y4 : Y.card ≤ 4 := by unfold Y; rw [← Set.ncard_eq_toFinset_card']; exact few y
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) w) y4)

theorem commutes [Finite P] [IsPretransitive G X] [FaithfulSMul G X]
    (sz : Fintype.card X=284)
    (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (cp : Nat.card P=71)
    (few : ∀ z : X, (orbit A z).ncard ≤ 4)
    (a : P) (b : A) : Commute a.val b.val := by
  let _ := Fintype.ofFinite P
  let t := b⁻¹*act a b
  have tr : t.val=1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro i
    rw [one_smul]
    by_contra ne
    let j := t • i
    have d : i ≠ j := Ne.symm ne
    have far := distance sz hs red blue inv i j d
    let f (z : X) : ℕ := if dye c i z ≠ dye c j z then 1 else 0
    have h (y : X) : (∑ u : P, f (u • y)) ≤ 16 := by
      have h := sixteen inv cp few a b i y d
      rw [card_filter] at h
      exact h
    have bound := sum_le_sum (s := univ) (fun y _ => h y)
    have same (u : P) : (∑ y : X, f (u • y)) = ∑ y : X, f y :=
      Fintype.sum_equiv (MulAction.toPerm u) _ _ (fun _ => rfl)
    rw [sum_comm] at bound
    simp_rw [same] at bound
    rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul,sz,
      ← Nat.card_eq_fintype_card (α := P),cp] at bound
    rw [card_filter] at far
    change 64 < ∑ z, f z at far
    omega
  have e : act a b=b := (inv_mul_eq_one.mp (show t=1 from Subtype.ext tr)).symm
  exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e)

end Book.PageParity.Small

/-! ## PageSolvable -/

/-!
# Solvable transitive automorphism groups at 284 vertices

Let S be a Sylow 71-subgroup of a transitive automorphism group.
At the two-page endpoint S has order 71. Every normal subgroup of
order prime to 71 has orbits of size at most four. The column-pattern
argument forces that normal subgroup to commute with S.

If the order of a term of the derived series is divisible by 71
but that of its successor is not, then the term centralizes S.
The Frattini argument makes S normal in the entire group, contrary
to the obstruction for transitive actions with a normal prime subgroup.
-/

namespace Book.PageParity
open Subgroup MulAction
open scoped commutatorElement
variable {G X : Type} [Group G] [Finite G]

namespace Small

private theorem divides (H A : Subgroup G) [A.Normal] :
    H.relIndex A ∣ H.index := by
  have h : H.relIndex A * A.index = A.relIndex H * H.index := by
    rw [← index_inf,← index_inf,inf_comm]
  have t := relIndex_mul_index (show A ≤ H ⊔ A from le_sup_right)
  rw [relIndex_sup_right] at t
  rw [← t,mul_left_comm] at h
  exact dvd_of_mul_right_eq _ (Nat.eq_of_mul_eq_mul_left (A.subgroupOf H).index_pos h)

theorem few_orbits [MulAction G X] [IsPretransitive G X] [Fintype X]
    (sz : Fintype.card X=284) (A : Subgroup G) [A.Normal] (no : ¬71 ∣ Nat.card A)
    (x : X) : (orbit A x).ncard ≤ 4 := by
  let H := stabilizer G x
  have div := divides H A
  have ix : H.index=284 := by
    rw [show H=stabilizer G x from rfl,index_stabilizer_of_transitive,Nat.card_eq_fintype_card,sz]
  have nd : ¬71 ∣ H.relIndex A := fun d => no (d.trans (relIndex_dvd_card _ _))
  have co : Nat.Coprime (H.relIndex A) 71 :=
    ((show (71:ℕ).Prime by decide).coprime_iff_not_dvd.mpr nd).symm
  rw [ix] at div
  have m := Nat.le_of_dvd (show 0<4 by decide)
    (co.dvd_of_dvd_mul_left (show H.relIndex A ∣ 71*4 from div))
  change ((stabilizer G x).subgroupOf A).index ≤ 4 at m
  rwa [stabilizer_subgroupOf,index_stabilizer] at m

theorem sylow_le (S : Sylow 71 G) (card : Nat.card S=71)
    (D : Subgroup G) [D.Normal] (yes : 71 ∣ Nat.card D) : (S : Subgroup G) ≤ D := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have no : ¬71 ∣ (S : Subgroup G).relIndex D :=
    fun d => S.not_dvd_index (d.trans (divides _ _))
  rw [← relIndex_mul_card (S : Subgroup G) D] at yes
  have d := ((show Nat.Prime 71 by decide).dvd_mul.mp yes).resolve_left no
  apply inf_eq_left.mp
  apply Subgroup.eq_of_le_of_card_ge inf_le_left
  rw [card]
  exact Nat.le_of_dvd Nat.card_pos d

private theorem raised (S : Sylow 71 G) (card : Nat.card S=71)
    (D : Subgroup G) [D.Normal] (le : (S : Subgroup G) ≤ D)
    (A : Subgroup G) (no : ¬71 ∣ Nat.card A)
    (comm : ∀ a : S, ∀ b : A, Commute a.val b.val)
    (sub : ⁅D,D⁆ ≤ A) : (S : Subgroup G).Normal := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have central : D ≤ centralizer (S : Set G) := by
    intro x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    let t := x*y*x⁻¹*y⁻¹
    have ht : t ∈ A := sub (commutator_mem_commutator hx (le hy))
    have cm := comm ⟨y,hy⟩ ⟨t,ht⟩
    change Commute y t at cm
    have yp : y^71=1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      have h := orderOf_dvd_natCard (⟨y,hy⟩ : S)
      change orderOf (⟨y,hy⟩ : (S : Subgroup G)) ∣ Nat.card (S : Subgroup G) at h
      rw [card] at h
      simpa using h
    have tp : t^71=1 := by
      have h : (t*y)^71=1 := by
        rw [show t*y=MulAut.conj x y by rw [MulAut.conj_apply]; unfold t; group,
          ← map_pow,yp,map_one]
      rwa [cm.symm.mul_pow,yp,mul_one] at h
    have one : t=1 := by
      have d : orderOf t ∣ Nat.card A := by simpa using orderOf_dvd_natCard (⟨t,ht⟩ : A)
      have e := orderOf_dvd_iff_pow_eq_one.mpr tp
      apply orderOf_eq_one_iff.mp
      exact ((show Nat.Prime 71 by decide).eq_one_or_self_of_dvd _ e).resolve_right
        (fun k => no (k ▸ d))
    calc
      y*x = t*(y*x) := by rw [one,one_mul]
      _ = x*y := by unfold t; group
  have incl := central.trans (centralizer_le_normalizer _)
  have h := S.normalizer_sup_eq_top' le
  rw [sup_eq_left.mpr incl] at h
  exact normalizer_eq_top_iff.mp h

theorem persists (S : Sylow 71 G) (card : Nat.card S=71)
    (non : ¬ (S : Subgroup G).Normal)
    (central : ∀ A : Subgroup G, A.Normal → ¬71 ∣ Nat.card A →
      ∀ a : S, ∀ b : A, Commute a.val b.val) :
    ∀ n, 71 ∣ Nat.card (Subgroup.derivedSeries G n) := by
  intro n
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    have h := Subgroup.card_dvd_of_le (show (S : Subgroup G) ≤ ⊤ from le_top)
    rwa [card] at h
  | succ n ih =>
    by_contra no
    let D := Subgroup.derivedSeries G n
    let A := Subgroup.derivedSeries G (n+1)
    exact non (raised S card D (sylow_le S card D ih) A no
      (central A inferInstance no) (by rw [show A=⁅D,D⁆ from rfl]))

end Small

variable [MulAction G X] [FaithfulSMul G X] [Fintype X] [IsPretransitive G X]
    {c : X → X → Bool}

theorem derived_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) :
    ∀ n, 71 ∣ Nat.card (Subgroup.derivedSeries G n) := by
  classical
  let S : Sylow 71 G := Classical.arbitrary _
  have card := (necessary_284 sz hs red blue inv).1 S
  have non : ¬ (S : Subgroup G).Normal := by
    intro h
    exact (normal_prime_284 sz hs inv S card).elim red blue
  refine Small.persists S card non (fun A ha no => ?_)
  exact Small.commutes sz hs red blue inv card (Small.few_orbits sz A no)

theorem solvable_284 [Group.IsSolvable G] (sz : Fintype.card X=284)
    (hs : ∀ i j, c i j=c j i) (inv : Preserves G c) :
    Contains c false 70 ∨ Contains c true 72 := by
  by_contra! bad
  obtain ⟨n,hn⟩ := (Group.isSolvable_def G).mp inferInstance
  have d := derived_284 sz hs bad.1 bad.2 inv n
  rw [hn] at d
  simp at d

end Book.PageParity
