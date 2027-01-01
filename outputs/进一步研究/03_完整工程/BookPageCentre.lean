import BookRamsey
import BookPageNormal
import BookPrimeCycles
import BookPageMix

/-! ## PageOrbitMix -/

/-!
# The normalizer must fail to preserve two halves

If a subgroup of the Sylow normalizer containing the Sylow group
has an orbit of size 142, some automorphism splits that orbit.
Otherwise the kernel of the induced action on two halves contains
the Sylow group. The Frattini argument forces its normalizer to act
transitively, which is already impossible.
-/

namespace Book.PageParity.Small
open Subgroup MulAction
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

private def fixesSet (G : Type) [Group G] [MulAction G X] (B : Set X) : Subgroup G where
  carrier := {g | ∀ y, g • y ∈ B ↔ y ∈ B}
  one_mem' := fun y => by rw [one_smul]
  mul_mem' := fun {g h} hg hh y => by rw [mul_smul]; exact (hg _).trans (hh _)
  inv_mem' := fun {g} hg y => by simpa using (hg (g⁻¹ • y)).symm

private theorem same_half (sz : Fintype.card X=284) (B : Set X)
    (half : B.ncard=142) (x : X) (hx : x ∈ B) (g : G)
    (whole : ∀ z ∈ B, ∀ w ∈ B, g • z ∈ B → g • w ∈ B)
    (y z : X) (eq : y ∈ B ↔ z ∈ B) : g • y ∈ B ↔ g • z ∈ B := by
  let T := (MulAction.toPerm g) ⁻¹' B
  have n : T.ncard=142 := by
    unfold T
    rw [Set.ncard_preimage_of_injective_subset_range (MulAction.toPerm g).injective
      (by rw [(MulAction.toPerm g).surjective.range_eq]; exact Set.subset_univ _),half]
  change y ∈ T ↔ z ∈ T
  by_cases b : g • x ∈ B
  · have sub : B ⊆ T := fun z hz => whole x hx z hz b
    have h := Set.eq_of_subset_of_ncard_le sub (by omega)
    rwa [← h]
  have sub : B ⊆ Tᶜ := fun z hz h => b (whole z hz x hx h)
  have nt := Set.ncard_add_ncard_compl T
  rw [Nat.card_eq_fintype_card,sz] at nt
  have h := Set.eq_of_subset_of_ncard_le sub (by omega)
  rw [h,Set.mem_compl_iff,Set.mem_compl_iff] at eq
  exact not_iff_not.mp eq

variable [Finite G] [FaithfulSMul G X] [IsPretransitive G X] {c : X → X → Bool}

theorem mix_half (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (S : Sylow 71 G) (K : Subgroup G)
    (le : (S : Subgroup G) ≤ K) (norm : K ≤ normalizer (S : Set G))
    (x : X) (half : (orbit K x).ncard=142) :
    ∃ g : G, ∃ z ∈ orbit K x, ∃ w ∈ orbit K x,
      g • z ∈ orbit K x ∧ g • w ∉ orbit K x := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  by_contra! whole
  let N := normalizer (S : Set G)
  let B := orbit K x
  let D := fixesSet G B
  have bx : x ∈ B := mem_orbit_self x
  have stay (s : G) (h : s ∈ K) (y : X) : s • y ∈ B ↔ y ∈ B := by
    constructor
    · rintro ⟨⟨t,ht⟩,e⟩
      change t • x=s • y at e
      exact ⟨⟨s⁻¹*t,K.mul_mem (K.inv_mem h) ht⟩,by
        change (s⁻¹*t) • x=_
        rw [mul_smul,e,inv_smul_smul]⟩
    rintro ⟨⟨t,ht⟩,rfl⟩
    exact ⟨⟨s*t,K.mul_mem h ht⟩,mul_smul s t x⟩
  have core : (S : Subgroup G) ≤ D.normalCore := by
    intro s ht g y
    have q := same_half sz B half x bx g (whole g)
      (s • (g⁻¹ • y)) (g⁻¹ • y) (stay s (le ht) _)
    rw [smul_inv_smul] at q
    rw [mul_smul,mul_smul]
    exact q
  have full : (orbit N x)=Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x y
    have h : g ∈ N ⊔ D.normalCore := by
      rw [show N=normalizer (S : Set G) from rfl,S.normalizer_sup_eq_top' core]
      exact mem_top _
    obtain ⟨n,hn,d,hd,rfl⟩ := mem_sup_of_normal_right.mp h
    have f : d • x ∈ B := ((D.normalCore_le hd) x).mpr bx
    obtain ⟨⟨k,hk⟩,e⟩ := f
    change k • x=d • x at e
    exact ⟨⟨n*k,N.mul_mem hn (norm hk)⟩,by
      change (n*k) • x=(n*d) • x
      rw [mul_smul,mul_smul,e]⟩
  have card := (necessary_284 sz hs red blue inv).1 S
  have small := not_full sz hs red blue inv S N card le_normalizer
    (show ((S : Subgroup G).subgroupOf N).Normal from
      (inferInstance : ((S : Subgroup G).subgroupOf (normalizer (S : Subgroup G))).Normal)) x
  rw [full,Set.ncard_univ,Nat.card_eq_fintype_card,sz] at small
  omega

end Book.PageParity.Small

/-! ## PageFrame -/

/-!
# Coordinates for a central involution at order 284

Each of the two halves is an orbit of a cyclic group of order 71
times the involution. The coordinates separate the cyclic shift
from the involution, and an automorphism mixes the halves.
-/

namespace Book.PageParity.Mix
open Subgroup MulAction PrimeCycle
local instance chartPrime : Fact (Nat.Prime 71) := ⟨by decide⟩

structure Chart (G X : Type) [Group G] [MulAction G X] where
  e : Vert 71 × Bool ≃ X
  z : G
  central : ∀ g : G, Commute g z
  flip : ∀ i b, z • e (i,b) = e (i,!b)
  rotate : ∀ t, ∃ g : G, ∀ i b, g • e (i,b) = e (shift t i,b)
  mixed : ∃ (g : G) (i j : Vert 71 × Bool), i.1.1=false ∧ j.1.1=false ∧
    (e.symm (g • e i)).1.1 ≠ (e.symm (g • e j)).1.1

variable {G X : Type} [Group G] [MulAction G X] [Finite G]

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

omit [Finite G] in
private theorem central (A : Subgroup G) [A.Normal] (ca : Nat.card A=2) :
    ∃ z : G, z ∈ A ∧ z*z=1 ∧ (∀ g : G, Commute g z) ∧ ∀ a ∈ A, a=1 ∨ a=z := by
  obtain ⟨u,ne,unique⟩ := (Nat.card_eq_two_iff' (1:A)).mp ca
  let z := u.val
  have nz : z ≠ 1 := fun h => ne (Subtype.ext h)
  have either (a : G) (ha : a ∈ A) : a=1 ∨ a=z := by
    by_cases h : a=1
    · exact Or.inl h
    exact Or.inr (congrArg Subtype.val (unique ⟨a,ha⟩ (fun e => h (congrArg Subtype.val e))))
  have hz : z ∈ A := u.property
  have sq := (either _ (A.mul_mem hz hz)).resolve_right (fun e =>
    nz (mul_right_cancel (e.trans (one_mul z).symm)))
  refine ⟨z,hz,sq,?_,either⟩
  intro g
  have d := either _ ((inferInstance : A.Normal).conj_mem z hz g)
  exact mul_inv_eq_iff_eq_mul.mp (d.resolve_left (fun h => nz
    (mul_left_cancel ((mul_inv_eq_one.mp h).trans (mul_one g).symm))))

variable [Fintype X] [FaithfulSMul G X] [IsPretransitive G X] {c : X → X → Bool}

theorem chart (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (A : Subgroup G) [A.Normal] (ca : Nat.card A=2) :
    Nonempty (Chart G X) := by
  classical
  let S : Sylow 71 G := Classical.arbitrary _
  let P : Subgroup G := S
  let K := A ⊔ P
  have cp : Nat.card P=71 := (necessary_284 sz hs red blue inv).1 S
  have non : A ≠ ⊥ := by intro h; rw [h] at ca; simp at ca
  have half (x : X) : (orbit K x).ncard=142 :=
    (Small.orbit_sizes sz hs red blue inv P cp A (by rw [ca];decide) non x).2
  obtain ⟨z,hz,sq,cen,either⟩ := central A ca
  obtain ⟨r,add,ran⟩ := generator P cp
  have n : K ≤ normalizer (S : Set G) := by
    apply sup_le _ le_normalizer
    apply le_trans _ (centralizer_le_normalizer _)
    intro a ha
    apply mem_centralizer_iff.mpr
    intro b _
    rcases either a ha with h|h
    · rw [h,one_mul,mul_one]
    rw [h,(cen b).eq]
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card X by omega)
  obtain ⟨g,v,hv,w,hw,gv,gw⟩ := Small.mix_half sz hs red blue inv S K le_sup_right n x (half x)
  let y := g • w
  have out : y ∉ orbit K x := gw
  have complement : orbit K y=(orbit K x)ᶜ := by
    have sub : orbit K y ⊆ (orbit K x)ᶜ := by
      intro u hu hy
      exact out ((orbit_eq_iff.mpr hu).symm.trans (orbit_eq_iff.mpr hy) |>.le (mem_orbit_self y))
    apply Set.eq_of_subset_of_ncard_le sub
    rw [Set.ncard_compl,Nat.card_eq_fintype_card,sz,half,half]
  let start (i : Bool) := if i then y else x
  let f : Vert 71 × Bool → X := fun a =>
    ((if a.2 then z else 1) * r a.1.2) • start a.1.1
  have cover (i : Bool) (d : X) : d ∈ orbit K (start i) ↔
      ∃ t : ZMod 71, ∃ b, f ((i,t),b)=d := by
    constructor
    · rintro ⟨⟨k,hk⟩,rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hk
      obtain ⟨t,rfl⟩ := (ran _).mp hb
      rcases either a ha with rfl|rfl
      · exact ⟨t,false,rfl⟩
      exact ⟨t,true,rfl⟩
    rintro ⟨t,b,rfl⟩
    have a : (if b then z else 1) ∈ A := by cases b; exact A.one_mem; exact hz
    have k := mul_mem_sup a ((ran (r t)).mpr ⟨t,rfl⟩)
    exact ⟨⟨_,k⟩,rfl⟩
  have surj : Function.Surjective f := by
    intro d
    by_cases l : d ∈ orbit K x
    · obtain ⟨t,b,e⟩ := (cover false d).mp l
      exact ⟨((false,t),b),e⟩
    have m : d ∈ orbit K y := by rw [complement]; exact l
    obtain ⟨t,b,e⟩ := (cover true d).mp m
    exact ⟨((true,t),b),e⟩
  have card : Fintype.card (Vert 71 × Bool)=Fintype.card X := by
    simp [Vert,ZMod.card,sz]
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,card⟩)
  have side (a : Vert 71 × Bool) : E a ∈ orbit K x ↔ a.1.1=false := by
    rcases a with ⟨⟨i,t⟩,b⟩
    cases i
    · exact iff_of_true ((cover false _).mpr ⟨t,b,rfl⟩) rfl
    have o : E ((true,t),b) ∈ orbit K y := (cover true _).mpr ⟨t,b,rfl⟩
    rw [complement] at o
    exact iff_of_false o (by simp)
  refine ⟨⟨E,z,cen,?_,?_,?_⟩⟩
  · intro i b
    change z • f (i,b)=f (i,!b)
    cases b <;> simp [f,← mul_smul,← mul_assoc,sq]
  · intro t
    refine ⟨r t,fun i b => ?_⟩
    change r t • f (i,b)=f (shift t i,b)
    cases b
    · simp [f,shift,add_comm i.2 t,add,← mul_smul]
    simp [f,shift,add_comm i.2 t,add,← mul_smul,← mul_assoc,(cen (r t)).eq]
  · have m (u : X) : u ∈ orbit K x ↔ (E.symm u).1.1=false := by
      simpa only [Equiv.apply_symm_apply] using side (E.symm u)
    refine ⟨g,E.symm v,E.symm w,(m v).mp hv,(m w).mp hw,?_⟩
    rw [E.apply_symm_apply,E.apply_symm_apply,(m _).mp gv]
    exact fun eq => gw ((m _).mpr eq.symm)

end Book.PageParity.Mix

/-! ## PageCentre -/

/-!
# The normal 71'-subgroup obstruction at order 284

A nontrivial normal subgroup of order prime to 71 would supply
a central involution. Its action gives two projections. The
symmetric projection inherits a mixing automorphism of the two
prime cycles. The two-square obstruction rules this out.
-/

namespace Book.PageParity
open Subgroup MulAction PrimeCycle
local instance centralPrime : Fact (Nat.Prime 71) := ⟨by decide⟩
variable {G X : Type} [Group G] [MulAction G X]

namespace Mix.Chart
variable (F : Chart G X)

def image (g : G) (i : Point) : Point := F.e.symm (g • F.e i)

def label (g : G) (i : Site) := (F.image g (i,false)).1

theorem image_other (g : G) (i : Site) :
    F.image g (i,true)=((F.image g (i,false)).1,!(F.image g (i,false)).2) := by
  apply F.e.injective
  rw [← F.flip,image,image,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    ← mul_smul,← (F.central g).eq,mul_smul,F.flip]
  rfl

theorem first (g : G) (i : Point) : (F.image g i).1=F.label g i.1 := by
  rcases i with ⟨i,b⟩
  cases b
  · rfl
  rw [F.image_other]
  rfl

private theorem cancel (g : G) (i : Site) : F.label g⁻¹ (F.label g i)=i := by
  have h := F.first g⁻¹ (F.image g (i,false))
  rw [← show (F.image g (i,false)).1 = F.label g i from rfl]
  rw [← h]
  simp [image]

def induced (g : G) : Equiv.Perm Site where
  toFun := F.label g
  invFun := F.label g⁻¹
  left_inv := F.cancel g
  right_inv := fun i => by simpa only [inv_inv] using F.cancel g⁻¹ i

theorem trans (i j : Site) [IsPretransitive G X] : ∃ g : G, F.induced g i=j := by
  obtain ⟨g,h⟩ := MulAction.exists_smul_eq G (F.e (i,false)) (F.e (j,false))
  refine ⟨g,?_⟩
  change (F.e.symm (g • F.e (i,false))).1=j
  rw [h,Equiv.symm_apply_apply]

theorem mixes : ∃ g : G, PrimeCycle.Mix (F.induced g) := by
  obtain ⟨g,⟨⟨i,u⟩,a⟩,⟨⟨j,v⟩,b⟩,hi,hj,h⟩ := F.mixed
  change i=false at hi
  change j=false at hj
  subst i j
  change (F.image g ((false,u),a)).1.1 ≠ (F.image g ((false,v),b)).1.1 at h
  rw [F.first,F.first] at h
  refine ⟨g,fun eq => ?_⟩
  have q := (eq u).trans (eq v).symm
  change spin (F.label g (false,u)).1 = spin (F.label g (false,v)).1 at q
  have inj : Function.Injective spin := by
    intro x y t
    cases x <;> cases y <;> simp_all [spin]
  exact h (inj q)

variable [Fintype X] [DecidableEq X] [IsPretransitive G X] {c : X → X → Bool}

def pull (c : X → X → Bool) : Mat := fun i j => shifted c (F.e i) (F.e j)

omit [IsPretransitive G X] in
private theorem pull_dot (i j : Point) :
    dot (F.pull c) i j = dot (shifted c) (F.e i) (F.e j) :=
  Fintype.sum_equiv F.e _ _ (fun _ => rfl)

private theorem same (inv : Preserves G c) (g : G) (i j : X) :
    shifted c (g • i) (g • j) = shifted c i j := by
  rw [shifted,shifted,Small.cost_uniform inv (g • i) i]
  by_cases e : i=j
  · subst j; simp [diag]
  rw [ite_eq_right ((MulAction.injective g).ne e),ite_eq_right e,
    off _ _ ((MulAction.injective g).ne e),off _ _ e,inv _ _ _ e]

private theorem paired (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) :
    Paired (F.pull c) (cost c (F.e (base,false))) := by
  let d := cost c (F.e (base,false))
  have costEq (i : Point) : cost c (F.e i)=d := Small.cost_uniform inv _ _
  refine ⟨fun i j => shifted_sym hs (F.e i) (F.e j),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [pull,shifted,diag,ite_eq_left rfl,zero_add]
    exact costEq _
  · intro i j ne
    rw [pull,shifted,ite_eq_right (F.e.injective.ne ne),add_zero]
    exact (valid hs).2 _ _ (F.e.injective.ne ne)
  · intro i
    have h : row (F.pull c) i = row (shifted c) (F.e i) :=
      Fintype.sum_equiv F.e _ _ (fun _ => rfl)
    rw [h,shifted_row,costEq]
  · intro i
    rw [F.pull_dot,shifted_diag hs,costEq,sz]
    rfl
  · intro i j ne
    rw [F.pull_dot]
    exact shifted_nonpos (n := 72) (by omega) hs red blue _ _ (F.e.injective.ne ne)
  · intro i j u v
    rw [pull,pull,← F.flip,← F.flip]
    exact same inv _ _ _
  intro t i j u v
  obtain ⟨g,h⟩ := F.rotate t
  rw [pull,pull,← h,← h]
  exact same inv g _ _

private theorem invariant (inv : Preserves G c)
    {d : ℤ} (pair : Paired (F.pull c) d) (g : G) :
    preserves (plus (F.pull c)) (F.induced g) := by
  let M := F.pull c
  have edge (i j : Point) : M (F.image g i) (F.image g j)=M i j := by
    unfold M image pull
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact same inv _ _ _
  have eq (i j : Site) (a b : Bool) :
      M (i,a) (j,b) + M (i,a) (j,!b)=plus M i j := by
    have x : M (i,true) (j,true)=M (i,false) (j,false) := pair.flip i j false false
    have y : M (i,true) (j,false)=M (i,false) (j,true) := pair.flip i j false true
    cases a <;> cases b <;> simp only [plus,Bool.not_true,Bool.not_false,x,y] <;> ring
  intro i j
  change plus M (F.image g (i,false)).1 (F.image g (j,false)).1=plus M i j
  rw [← eq _ _ (F.image g (i,false)).2 (F.image g (j,false)).2,
    Prod.mk.eta,Prod.mk.eta,← F.image_other,edge,edge]
  rfl

theorem contradiction (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (F : Chart G X) : False := by
  have pair := F.paired sz hs red blue inv
  obtain ⟨g,m⟩ := F.mixes
  refine no_mix pair ?_ (F.invariant inv pair g) m
  intro i j
  obtain ⟨u,hu⟩ := F.trans i j
  exact ⟨F.induced u,F.invariant inv pair u,hu⟩

end Mix.Chart

variable [Fintype X] [Finite G] [FaithfulSMul G X] [IsPretransitive G X]
    {c : X → X → Bool}

theorem normal_trivial_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (A : Subgroup G) [A.Normal] (no : ¬71 ∣ Nat.card A) :
    A=⊥ := by
  classical
  have upper := normal_size_284 sz hs red blue inv A no
  have pos := Nat.card_pos (α := A)
  by_contra non
  have neq : Nat.card A ≠ 1 := fun h => non (card_eq_one.mp h)
  obtain ⟨F⟩ := Mix.chart sz hs red blue inv A (by omega)
  exact Mix.Chart.contradiction sz hs red blue inv F

end Book.PageParity
