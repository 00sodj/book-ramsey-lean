import BookRamsey
import BookFourPrime
import BookPageParity

/-! ## PageFourOrbit -/

/-!
# Orbits for a transitive action of degree 4p

For a point stabilizer H, one can choose a Sylow 2-subgroup S
with an orbit of length four through the given point. If a
normal cyclic group P of order p is present, the product PS
is already transitive, and the action of S by conjugation on P
has order at most two when p ≡ 3 (mod 4).
-/

namespace Book.PageParity.Four
open Subgroup MulAction
variable {G X : Type} [Group G] [Finite G] [MulAction G X]
variable {p : ℕ} [hp : Fact p.Prime]

omit [Finite G] in
private theorem cross (H K : Subgroup G) :
    H.relIndex K * K.index = K.relIndex H * H.index := by
  rw [← index_inf,← index_inf,inf_comm]

omit [Finite G] hp in
private theorem four_dvd (H K : Subgroup G) (ix : H.index=4*p)
    (odd : ¬2 ∣ K.index) : 4 ∣ H.relIndex K := by
  have co : Nat.Coprime (2^2) K.index :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left 2
  apply co.dvd_of_dvd_mul_right
  rw [cross,ix]
  exact dvd_mul_of_dvd_right (dvd_mul_right 4 p) _

omit hp in
theorem choose_sylow (H : Subgroup G) (ix : H.index=4*p)
    (res : p%4=3) : ∃ S : Sylow 2 G, H.relIndex S=4 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let R : Sylow 2 H := Classical.arbitrary _
  obtain ⟨S,hS⟩ := R.exists_comap_subtype_eq
  have four := four_dvd _ _ ix S.not_dvd_index
  have odd : ¬2 ∣ (S : Subgroup G).relIndex H := by
    change ¬2 ∣ (S.comap H.subtype).index
    rw [hS]
    exact R.not_dvd_index
  have odd' : ¬2 ∣ (S : Subgroup G).relIndex H * p :=
    Nat.prime_two.not_dvd_mul odd (by omega)
  obtain ⟨k,hk⟩ := S.isPGroup.index (H.subgroupOf S)
  change H.relIndex S = 2^k at hk
  have small : H.relIndex S ∣ 4 := by
    rw [hk]
    apply ((Nat.prime_two.coprime_iff_not_dvd.mpr odd').pow_left k).dvd_of_dvd_mul_left
    rw [show (S : Subgroup G).relIndex H * p * 4 =
        (S : Subgroup G).relIndex H * H.index by rw [ix]; ring,← cross,← hk]
    exact dvd_mul_right _ _
  exact ⟨S,Nat.dvd_antisymm small four⟩

theorem span_index (H P : Subgroup G) [P.Normal] (S : Sylow 2 G)
    (ix : H.index=4*p) (oh : H.relIndex P=p) (large : 4<p) :
    H.relIndex (P ⊔ (S : Subgroup G)) = 4*p := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := P ⊔ (S : Subgroup G)
  have four := four_dvd H K ix (fun d =>
    S.not_dvd_index (d.trans (index_dvd_of_le (show (S : Subgroup G) ≤ K from le_sup_right))))
  have pd : p ∣ (H ⊓ P).relIndex K := by
    rw [← relIndex_inf_mul_relIndex,inf_of_le_left (show P ≤ K from le_sup_left),oh]
    exact dvd_mul_right _ _
  rw [inf_comm,← relIndex_inf_mul_relIndex] at pd
  have div : P.relIndex (H ⊓ K) ∣ P.relIndex K := by
    have a : P ⊔ (H ⊓ K) ≤ K := sup_le le_sup_left inf_le_right
    have h := relIndex_mul_relIndex P _ K le_sup_left a
    rw [relIndex_sup_left] at h
    exact dvd_of_mul_right_eq _ h
  have no : ¬ p ∣ P.relIndex (H ⊓ K) := by
    intro d
    have b := (d.trans div)
    unfold K at b
    rw [relIndex_sup_left] at b
    obtain ⟨m,hm⟩ := S.isPGroup.index (P.subgroupOf S)
    change P.relIndex S = 2^m at hm
    rw [hm] at b
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p) (hp.out.dvd_of_dvd_pow b)
  have co : Nat.Coprime 4 p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)).symm
  have d := co.mul_dvd_of_dvd_of_dvd four ((hp.out.dvd_mul.mp pd).resolve_left no)
  apply le_antisymm _ (Nat.le_of_dvd (H.subgroupOf K).index_pos d)
  rw [← ix,← relIndex_top_right H]
  exact relIndex_le_of_le_right le_top (H.subgroupOf ⊤).index_pos.ne'

theorem span (P : Subgroup G) [P.Normal] (S : Sylow 2 G) (x : X)
    [Finite X] (sz : Nat.card X=4*p)
    (ix : (stabilizer G x).index=4*p)
    (oh : (stabilizer G x).relIndex P=p) (large : 4<p) :
    ∀ y : X, ∃ b ∈ P, ∃ s ∈ (S : Subgroup G), b • (s • x) = y := by
  let K := P ⊔ (S : Subgroup G)
  have h := span_index _ _ S ix oh large
  change ((stabilizer G x).subgroupOf K).index = _ at h
  rw [stabilizer_subgroupOf,index_stabilizer,← sz] at h
  have all : orbit K x = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,h]
  intro y
  have m : y ∈ orbit K x := all.symm ▸ Set.mem_univ y
  obtain ⟨⟨g,hg⟩,e⟩ := m
  obtain ⟨b,hb,s,hs,rfl⟩ := mem_sup_of_normal_left.mp hg
  exact ⟨b,hb,s,hs,by rw [← mul_smul]; exact e⟩

omit [Finite G] in
private theorem conjugate_pow (t a : G) {q : ℕ} (act : t*a*t⁻¹=a^q) (m : ℕ) :
    t^m*a*(t^m)⁻¹=a^(q^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' t,show t*t^m*a*(t*t^m)⁻¹=t*(t^m*a*(t^m)⁻¹)*t⁻¹ by group,ih]
    change MulAut.conj t (a^(q^m)) = _
    rw [map_pow,MulAut.conj_apply,act,← pow_mul,pow_succ' q]

theorem sign_action (a : G) [(zpowers a).Normal] (oa : orderOf a=p)
    (res : p%4=3) (S : Sylow 2 G) (t : G) (ht : t ∈ S) :
    t*a*t⁻¹=a ∨ t*a*t⁻¹=a⁻¹ := by
  have act : t*a*t⁻¹ ∈ zpowers a :=
    (inferInstance : (zpowers a).Normal).conj_mem _ (mem_zpowers a) t
  obtain ⟨q,hq⟩ := mem_powers_iff_mem_zpowers.mpr act
  obtain ⟨k,hk⟩ := S.isPGroup.exists_pow_pow_eq_one ⟨t,ht⟩
  have e : t^(2^k) = 1 := congrArg Subtype.val hk
  have eq : a^(q^(2^k)) = a^1 := by
    rw [← conjugate_pow t a hq.symm _,e]
    simp
  have mo := pow_eq_pow_iff_modEq.mp eq
  rw [oa,← ZMod.natCast_eq_natCast_iff] at mo
  push_cast at mo
  have nz : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at mo
    exact zero_ne_one mo
  have fer : (q : ZMod p)^(p-1)=1 := by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (q : ZMod p) nz
  have odd : Nat.Coprime 2 ((p-1)/2) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have co : (orderOf (q : ZMod p)).Coprime ((p-1)/2) :=
    (odd.pow_left k).coprime_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr mo)
  have sq : (q : ZMod p)^2=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply co.dvd_of_dvd_mul_right
    rw [show 2*((p-1)/2)=p-1 by omega]
    exact orderOf_dvd_iff_pow_eq_one.mpr fer
  rw [← hq]
  rcases sq_eq_one_iff.mp sq with e|e
  · left
    have j : q ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using e)
    rw [← oa] at j
    exact (pow_eq_pow_iff_modEq.mpr j).trans (pow_one a)
  · right
    have j : p ∣ q+1 := (ZMod.natCast_eq_zero_iff _ p).mp (by simp [e])
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_succ]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rwa [oa])

end Book.PageParity.Four

/-! ## PageFourRegular -/

/-!
# A regular subgroup of order 4p

Given a normal subgroup of prime order p, the four points of a
suitable 2-group orbit determine the action on all 4p vertices.
If a square moves the base point, its generator supplies a 4-cycle.
Otherwise the induced group on those four points has exponent two.
In that case one can retain just the elements centralizing the
p-subgroup if a point stabilizer acts on it by inversion.
-/

namespace Book.PageParity.Four
open Subgroup MulAction
variable {G X : Type} [Group G] [MulAction G X] {x : X}

private theorem orbit_le {T S : Subgroup G} (le : T ≤ S) (x : X) :
    orbit T x ⊆ orbit S x := by
  rintro _ ⟨⟨s,hs⟩,rfl⟩
  exact ⟨⟨s,le hs⟩,rfl⟩

private theorem orbit_card (T : Subgroup G)
    (free : ∀ g ∈ T, g • x = x → g=1) :
    (orbit T x).ncard = Nat.card T := by
  apply Set.ncard_range_of_injective
  intro g h eq
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply free _ (T.mul_mem (T.inv_mem g.property) h.property)
  change g.val • x = h.val • x at eq
  rw [mul_smul,← eq,inv_smul_smul]

variable [Finite G] [Finite X] [FaithfulSMul G X] {a : G} {S : Subgroup G}

omit [Finite X] in
private theorem trivial
    (cover : ∀ y : X, ∃ b ∈ zpowers a, ∃ s ∈ S, b • (s • x) = y)
    {g : G} (com : Commute g a)
    (fix : ∀ s ∈ S, g • (s • x) = s • x) : g=1 := by
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨b,hb,s,hs,rfl⟩ := cover y
  obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hb
  rw [← mul_smul,(com.pow_right k).eq,mul_smul,fix s hs,one_smul]

omit [FaithfulSMul G X] [Finite G] in
private theorem four_cycle
    (pg : IsPGroup 2 S)
    (four : (orbit S x).ncard = 4)
    (s : G) (hs : s ∈ S) (moves : s^2 • x ≠ x) :
    orbit (zpowers s) x = orbit S x ∧ s^4 • x = x := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let T := zpowers s
  have inc := orbit_le (show T ≤ S from zpowers_le.mpr hs) x
  let H := stabilizer T x
  have h : H.index ≤ 4 := by
    change (stabilizer T x).index ≤ _
    rw [index_stabilizer,← four]
    exact Set.ncard_le_ncard inc
  have d := H.index_dvd_card
  obtain ⟨n,hn⟩ := pg.exists_orderOf_eq_pow ⟨s,hs⟩
  have e : Nat.card T=2^n := by
    rw [show T=zpowers s from rfl,Nat.card_zpowers]
    simpa using hn
  rw [e] at d
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have ht : s ∈ T := mem_zpowers s
  have ge : 2 ≤ k := by
    by_contra! l
    have sq : (⟨s,ht⟩ : T)^2 ∈ H := by
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · rw [index_eq_one.mp hk]; exact mem_top _
      · exact sq_mem_of_index_two hk _
    exact moves (mem_stabilizer_iff.mp sq)
  have h4 : H.index = 4 := le_antisymm h (by rw [hk]; exact Nat.pow_le_pow_right (by decide : 0<2) ge)
  constructor
  · apply Set.eq_of_subset_of_ncard_le inc
    change (stabilizer T x).index = 4 at h4
    rw [index_stabilizer] at h4
    rw [four]
    exact h4.ge
  · have q := H.pow_index_mem ⟨s,ht⟩
    rw [h4] at q
    exact mem_stabilizer_iff.mp q

omit [Finite X] [Finite G] [FaithfulSMul G X] in
private theorem square_trivial
    (sq : ∀ s ∈ S, s^2 • x = x)
    (g : G) (hg : g ∈ S) (fix : g • x = x) :
    ∀ s ∈ S, g • (s • x) = s • x := by
  intro s hs
  have h := sq (s*g) (S.mul_mem hs hg)
  rw [pow_two,mul_smul,mul_smul,mul_smul,fix] at h
  have j := sq s hs
  rw [pow_two,mul_smul] at j
  exact (MulAction.injective s) (h.trans j.symm)

omit [Finite X] in
private theorem involutive_case
    (cover : ∀ y : X, ∃ b ∈ zpowers a, ∃ s ∈ S, b • (s • x) = y)
    (four : (orbit S x).ncard=4)
    (sign : ∀ s ∈ S, s*a*s⁻¹=a ∨ s*a*s⁻¹=a⁻¹)
    (sq : ∀ s ∈ S, s^2 • x = x) :
    ∃ T : Subgroup G, Nat.card T=4 ∧ orbit T x=orbit S x := by
  have free (g : G) (hg : g ∈ S) (fix : g • x = x) (com : Commute g a) :
      g=1 := trivial cover com (square_trivial sq g hg fix)
  by_cases good : ∀ g ∈ S, g • x = x → Commute g a
  · exact ⟨S,(orbit_card S (fun g hg h => free g hg h (good g hg h))).symm.trans four,rfl⟩
  push Not at good
  obtain ⟨g,hg,fix,nc⟩ := good
  have inv : g*a*g⁻¹=a⁻¹ :=
    (sign g hg).resolve_left (fun e => nc (mul_inv_eq_iff_eq_mul.mp e))
  let T := S ⊓ centralizer ({a} : Set G)
  have eq : orbit T x=orbit S x := by
    apply Set.Subset.antisymm (orbit_le (show T ≤ S from inf_le_left) x)
    rintro _ ⟨⟨s,hs⟩,rfl⟩
    rcases sign s hs with h|h
    · exact ⟨⟨s,hs,mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h)⟩,rfl⟩
    · have h' : (s*g)*a*(s*g)⁻¹ = a := by
        rw [show (s*g)*a*(s*g)⁻¹=s*(g*a*g⁻¹)*s⁻¹ by group,inv,
          show s*a⁻¹*s⁻¹=(s*a*s⁻¹)⁻¹ by group,h,inv_inv]
      refine ⟨⟨s*g,S.mul_mem hs hg,
        mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h')⟩,?_⟩
      change (s*g) • x = s • x
      rw [mul_smul,fix]
  have inj : ∀ t ∈ T, t • x = x → t=1 := fun t ht h =>
    free t ht.1 h (mem_centralizer_singleton_iff.mp ht.2)
  exact ⟨T,by rw [← orbit_card T inj,eq,four],eq⟩

theorem regular_four
    (cover : ∀ y : X, ∃ b ∈ zpowers a, ∃ s ∈ S, b • (s • x) = y)
    (pg : IsPGroup 2 S) (four : (orbit S x).ncard=4)
    (sign : ∀ s ∈ S, s*a*s⁻¹=a ∨ s*a*s⁻¹=a⁻¹) :
    ∃ T : Subgroup G, Nat.card T=4 ∧ orbit T x=orbit S x := by
  by_cases sq : ∀ s ∈ S, s^2 • x = x
  · exact involutive_case cover four sign sq
  push Not at sq
  obtain ⟨s,hs,moves⟩ := sq
  obtain ⟨eq,fix⟩ := four_cycle pg four s hs moves
  have com : Commute (s^2) a := by
    change s^2*a=a*s^2
    apply mul_inv_eq_iff_eq_mul.mp
    rw [show s^2*a*(s^2)⁻¹=s*(s*a*s⁻¹)*s⁻¹ by rw [pow_two]; group]
    rcases sign s hs with h|h
    · rw [h,h]
    · rw [h,show s*a⁻¹*s⁻¹=(s*a*s⁻¹)⁻¹ by group,h,inv_inv]
  have h4 : s^4=1 := by
    apply trivial cover (show Commute (s^4) a by rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact com.pow_left 2)
    intro t ht
    have m : t • x ∈ orbit (zpowers s) x := by rw [eq]; exact ⟨⟨t,ht⟩,rfl⟩
    obtain ⟨⟨u,hu⟩,e⟩ := m
    obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hu
    change s^k • x = t • x at e
    rw [← e,← mul_smul,((Commute.refl s).pow_pow 4 k).eq,mul_smul,fix]
  have d := orderOf_dvd_iff_pow_eq_one.mpr h4
  refine ⟨zpowers s,?_,eq⟩
  rw [Nat.card_zpowers]
  apply le_antisymm (Nat.le_of_dvd (by decide) d)
  have h := (stabilizer (zpowers s) x).index_dvd_card
  rw [index_stabilizer,eq,four,Nat.card_zpowers] at h
  exact Nat.le_of_dvd (orderOf_pos _) h

end Book.PageParity.Four

/-! ## PageFourAction -/

/-!
# Transitive groups with a normal subgroup of order p

The proof constructs a regular subgroup directly. No classification
of permutation groups is required. It applies, in particular, to a
transitive group for which a Sylow p-subgroup has order p and an
odd number of conjugates.
-/

namespace Book.PageParity
open Subgroup MulAction
variable {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
variable {p : ℕ} [hp : Fact p.Prime]

section Regular
variable [Finite X] [IsPretransitive G X]

theorem regular_subgroup (sz : Nat.card X=4*p)
    (large : 4<p) (res : p%4=3)
    (a : G) (oa : orderOf a=p) [(zpowers a).Normal] :
    ∃ K : Subgroup G, ∃ x : X, Function.Bijective (fun k : K => k • x) := by
  have moved : ∃ x : X, a • x ≠ x := by
    by_contra! h
    have id : a=1 := eq_of_smul_eq_smul (α := X) (fun y => by rw [h y,one_smul])
    rw [id,orderOf_one] at oa
    omega
  obtain ⟨x,hx⟩ := moved
  let P := zpowers a
  let H := stabilizer G x
  have ix : H.index=4*p := (index_stabilizer_of_transitive G x).trans sz
  have sizeP : Nat.card P=p := (Nat.card_zpowers a).trans oa
  have oh : H.relIndex P=p := by
    have d := H.relIndex_dvd_card P
    rw [sizeP] at d
    exact (hp.out.eq_one_or_self_of_dvd _ d).resolve_left (fun e =>
      hx (mem_stabilizer_iff.mp (relIndex_eq_one.mp e (mem_zpowers a))))
  obtain ⟨S,os⟩ := Four.choose_sylow H ix res
  have four : (orbit S x).ncard=4 := by
    change ((stabilizer G x).subgroupOf S).index=4 at os
    rwa [stabilizer_subgroupOf,index_stabilizer] at os
  have cover := Four.span P S x sz ix oh large
  obtain ⟨T,ct,eq⟩ := Four.regular_four cover S.isPGroup four (Four.sign_action a oa res S)
  let K := P ⊔ T
  have onto : Function.Surjective (fun k : K => k • x) := by
    intro y
    obtain ⟨b,hb,s,hs,e⟩ := cover y
    have u : s • x ∈ orbit T x := by rw [eq]; exact ⟨⟨s,hs⟩,rfl⟩
    obtain ⟨⟨t,ht⟩,et⟩ := u
    refine ⟨⟨b*t,mem_sup_of_normal_left.mpr ⟨b,hb,t,ht,rfl⟩⟩,?_⟩
    change (b*t) • x=y
    change t • x=s • x at et
    rw [mul_smul,et,e]
  have h := P.relIndex_mul_card K
  rw [inf_of_le_left (show P ≤ K from le_sup_left),sizeP] at h
  have d : P.relIndex K ∣ 4 := by
    unfold K
    rw [relIndex_sup_left,← ct]
    exact relIndex_dvd_card _ _
  exact ⟨K,x,onto.bijective_of_nat_card_le (by
    rw [sz,← h]
    exact Nat.mul_le_mul_right p (Nat.le_of_dvd (by decide) d))⟩

theorem regular_of_normal (sz : Nat.card X=4*p)
    (large : 4<p) (res : p%4=3)
    (P : Subgroup G) (cp : Nat.card P=p) [P.Normal] :
    ∃ K : Subgroup G, ∃ x : X, Function.Bijective (fun k : K => k • x) := by
  obtain ⟨a,oa⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [cp])
  have h : orderOf a.val=p := by simpa using oa
  have eq : zpowers a.val = P := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    rw [Nat.card_zpowers,h,cp]
  let _ : (zpowers a.val).Normal := eq.symm ▸ (inferInstance : P.Normal)
  exact regular_subgroup sz large res a.val h

end Regular

section Books
variable [Fintype X] {c : X → X → Bool}

/-- The offending diagonal is never inspected. -/
def Preserves (G : Type) [Group G] [MulAction G X] (c : X → X → Bool) : Prop :=
  ∀ (g : G) (i j : X), i ≠ j → c (g • i) (g • j) = c i j

omit [FaithfulSMul G X] in
theorem regular_action (sz : Fintype.card X = 4*p)
    (large : 4<p) (res : p%4=3) (hs : ∀ i j, c i j = c j i)
    (inv : Preserves G c) (x : X) (reg : Function.Bijective (fun g : G => g • x)) :
    Contains c false (p-1) ∨ Contains c true (p+1) := by
  let _ := Fintype.ofFinite G
  let e : G ↪ X := ⟨_,reg.1⟩
  have size : Fintype.card G = 4*p :=
    (Fintype.card_congr (Equiv.ofBijective _ reg)).trans sz
  let d : G → G → Bool := fun i j => c (e i) (e j)
  have h : LeftInvariant d := by
    intro g i j ne
    change c ((g*i) • x) ((g*j) • x) = c (i • x) (j • x)
    rw [mul_smul,mul_smul]
    exact inv g _ _ (e.injective.ne ne)
  exact (four_prime size large res (c := d) (fun i j => hs (e i) (e j)) h).imp
    (Contains.map e) (Contains.map e)

theorem normal_prime [IsPretransitive G X] (sz : Fintype.card X=4*p)
    (large : 4<p) (res : p%4=3) (hs : ∀ i j, c i j = c j i)
    (inv : Preserves G c) (P : Subgroup G) (cp : Nat.card P=p) [P.Normal] :
    Contains c false (p-1) ∨ Contains c true (p+1) := by
  obtain ⟨K,x,h⟩ := regular_of_normal ((Nat.card_eq_fintype_card (α := X)).trans sz)
    large res P cp
  exact regular_action sz large res hs (G := K) (fun g => inv g.val) x h

theorem normal_prime_284 [IsPretransitive G X] (sz : Fintype.card X=284)
    (hs : ∀ i j, c i j = c j i) (inv : Preserves G c)
    (P : Subgroup G) (cp : Nat.card P=71) [P.Normal] :
    Contains c false 70 ∨ Contains c true 72 := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  exact normal_prime (p := 71) sz (by decide) (by decide) hs inv P cp

omit [FaithfulSMul G X] in
theorem transitive_of_coprime_index [IsPretransitive G X] (K : Subgroup G)
    (co : (Fintype.card X).Coprime K.index) : IsPretransitive K X := by
  constructor
  intro x y
  let H := stabilizer G x
  have div : Fintype.card X ∣ H.relIndex K := by
    apply co.dvd_of_dvd_mul_right
    rw [← index_inf,inf_comm,index_inf,show H.index = Fintype.card X by
      rw [show H=stabilizer G x from rfl,index_stabilizer_of_transitive,Nat.card_eq_fintype_card]]
    exact dvd_mul_left _ _
  have h := Nat.le_of_dvd (H.subgroupOf K).index_pos div
  change Fintype.card X ≤ ((stabilizer G x).subgroupOf K).index at h
  rw [stabilizer_subgroupOf,index_stabilizer] at h
  have all : orbit K x = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    exact h
  exact (mem_orbit_iff.mp (show y ∈ orbit K x from all.symm ▸ Set.mem_univ y))

theorem odd_sylow_prime [IsPretransitive G X] (sz : Fintype.card X=4*p)
    (large : 4<p) (res : p%4=3) (hs : ∀ i j, c i j = c j i)
    (inv : Preserves G c) (P : Sylow p G) (cp : Nat.card P=p)
    (odd : ¬ 2 ∣ Nat.card (Sylow p G)) :
    Contains c false (p-1) ∨ Contains c true (p+1) := by
  let K := normalizer (P : Set G)
  let Q : Subgroup G := P
  have co : (Fintype.card X).Coprime K.index := by
    rw [sz,show K=normalizer (P : Set G) from rfl,← P.card_eq_index_normalizer]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left 2).mul_left
      (hp.out.coprime_iff_not_dvd.mpr (not_dvd_card_sylow p G))
  let _ : IsPretransitive K X := transitive_of_coprime_index K co
  have h : Nat.card (Q.subgroupOf K)=p :=
    (Nat.card_congr (subgroupOfEquivOfLe (show Q ≤ K from le_normalizer)).toEquiv).trans cp
  let _ : (Q.subgroupOf K).Normal :=
    (show (Q.subgroupOf (normalizer Q)).Normal from inferInstance)
  exact normal_prime sz large res hs (G := K) (fun g => inv g.val) (Q.subgroupOf K) h

end Books
end Book.PageParity

/-! ## PageGram -/

/-!
# A bound on rectangles with identical rows

At the two-page endpoint, put the signed degree minus two on
each diagonal entry. This choice makes all scalar products
between distinct rows nonpositive, even for irregular graphs.
The total cost of the variable diagonal is controlled by the
sums of the new rows.
-/

namespace Book.PageParity
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
variable {c : X → X → Bool} {n : ℕ}

def cost (c : X → X → Bool) (i : X) : ℤ := row (matrix c) i - 2

def shifted (c : X → X → Bool) (i j : X) : ℤ :=
  matrix c i j + if i=j then cost c i else 0

theorem shifted_sym (hs : ∀ i j, c i j = c j i) (i j : X) :
    shifted c i j = shifted c j i := by
  by_cases ne : i=j
  · rw [ne]
  simp [shifted,ne,Ne.symm ne,(valid hs).1 i j]

theorem shifted_row (c : X → X → Bool) (i : X) :
    row (shifted c) i = 2*cost c i + 2 := by
  unfold row shifted cost
  rw [sum_add_distrib,sum_ite_eq]
  simp only [mem_univ,ite_true,row]
  ring

private theorem shifted_dot (c : X → X → Bool) (i j : X) :
    dot (shifted c) i j = dot (matrix c) i j + cost c i * matrix c j i +
      cost c j * matrix c i j + if i=j then cost c i ^ 2 else 0 := by
  have term (k : X) : shifted c i k * shifted c j k =
      matrix c i k * matrix c j k + (if i=k then cost c i * matrix c j k else 0) +
      (if j=k then cost c j * matrix c i k else 0) +
      (if i=k then if i=j then cost c i ^ 2 else 0 else 0) := by
    by_cases h : i=k
    · subst k
      by_cases w : i=j
      · subst j
        simp [shifted,diag,pow_two]
      simp [shifted,w,Ne.symm w,diag]
    by_cases w : j=k
    · subst k
      simp [shifted,h,diag,mul_comm]
    simp [shifted,h,w]
  unfold dot
  simp_rw [term]
  simp [sum_add_distrib]

theorem shifted_diag (hs : ∀ i j, c i j = c j i) (i : X) :
    dot (shifted c) i i = Fintype.card X - 1 + cost c i ^ 2 := by
  rw [shifted_dot,square_diag (valid hs) (diag c)]
  simp [diag]

theorem shifted_nonpos (sz : Fintype.card X+4=4*n)
    (hs : ∀ i j, c i j = c j i)
    (red : ¬ Contains c false (n-2)) (blue : ¬ Contains c true n)
    (i j : X) (ne : i ≠ j) : dot (shifted c) i j ≤ 0 := by
  have v := valid hs
  have e := four_pages v ne (rfl : matrix c i j = _)
  rw [diag,diag] at e
  rw [shifted_dot,v.1 j i,ite_eq_right ne]
  unfold cost
  rcases v.2 i j ne with k|k
  · have h : (pages (matrix c) (-1) i j).card < n-2 := by
      by_contra! b
      exact red ((contains_iff (off (c := c)) false (n-2)).mpr ⟨i,j,ne,k,b⟩)
    rw [k] at e ⊢
    omega
  · have h : (pages (matrix c) 1 i j).card < n := by
      by_contra! b
      exact blue ((contains_iff (off (c := c)) true n).mpr ⟨i,j,ne,k,b⟩)
    rw [k] at e ⊢
    omega

private theorem norm_upper (hs : ∀ i j, c i j = c j i)
    (nonpos : ∀ i j, i ≠ j → dot (shifted c) i j ≤ 0) (R : Finset X) :
    (∑ i ∈ R, ∑ j ∈ R, dot (shifted c) i j) ≤
      R.card * ((Fintype.card X:ℤ)-1) + ∑ i ∈ R, cost c i ^ 2 := by
  have each (i : X) (hi : i ∈ R) : (∑ j ∈ R, dot (shifted c) i j) ≤
      (Fintype.card X:ℤ)-1+cost c i^2 := by
    have h := sum_le_sum (s := R) (f := fun j => dot (shifted c) i j)
      (g := fun j => if i=j then dot (shifted c) i i else 0) (fun j _ => by
        by_cases ne : i=j
        · subst j; simp
        · simpa only [ite_eq_right ne] using nonpos i j ne)
    rwa [sum_ite_eq,ite_eq_left hi,shifted_diag hs] at h
  have e := sum_le_sum each
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul] at e

theorem cost_bound (hs : ∀ i j, c i j = c j i)
    (nonpos : ∀ i j, i ≠ j → dot (shifted c) i j ≤ 0) :
    2 * (∑ i, cost c i ^ 2) ≤ (Fintype.card X:ℤ) * (Fintype.card X + 11) := by
  have upper := norm_upper hs nonpos univ
  rw [sum_dot _ (shifted_sym hs),card_univ] at upper
  have low := sum_le_sum (s := univ)
    (f := fun i => 3 * cost c i ^ 2 - 12)
    (g := fun i => row (shifted c) i * row (shifted c) i)
    (fun i _ => by rw [shifted_row]; nlinarith [sq_nonneg (cost c i + 4)])
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at low
  linarith

omit [DecidableEq X] in
private theorem square_sum (K : X → X → ℤ) (R : Finset X) :
    (∑ i ∈ R, ∑ j ∈ R, dot K i j) =
      ∑ z, (∑ i ∈ R, K i z)^2 := by
  have h (i : X) : (∑ j ∈ R, dot K i j) =
      ∑ z, K i z * (∑ j ∈ R, K j z) := by
    simp only [dot,mul_sum]
    rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp only [← sum_mul,pow_two]

/-- Every column in C is constant on R, with its own choice of sign. -/
theorem repeated_rectangle (sz : Fintype.card X+4=4*n)
    (hs : ∀ i j, c i j = c j i)
    (red : ¬ Contains c false (n-2)) (blue : ¬ Contains c true n)
    (R C : Finset X) (dis : ∀ i ∈ R, ∀ z ∈ C, i ≠ z)
    (agree : ∀ z ∈ C, ∃ t : Bool, ∀ i ∈ R, c i z=t) :
    2*C.card*(R.card : ℤ)^2 ≤ 2*R.card*((Fintype.card X:ℤ)-1) +
      (Fintype.card X : ℤ)*(Fintype.card X+11) := by
  have nonpos := shifted_nonpos sz hs red blue
  have upper := norm_upper hs nonpos R
  rw [square_sum] at upper
  have low : C.card * (R.card : ℤ)^2 ≤ ∑ z, (∑ i ∈ R, shifted c i z)^2 := by
    have h : (∑ z ∈ C, (∑ i ∈ R, shifted c i z)^2) = C.card * (R.card : ℤ)^2 := by
      have each (z : X) (hz : z ∈ C) : (∑ i ∈ R, shifted c i z)^2 = (R.card : ℤ)^2 := by
        obtain ⟨t,ht⟩ := agree z hz
        have e := sum_congr (s₁ := R) rfl (f := fun i => shifted c i z)
          (g := fun _ => val t) (fun i hi => by
            rw [shifted,off _ _ (dis i hi z hz),ite_eq_right (dis i hi z hz),ht i hi,add_zero])
        rw [e,sum_const,nsmul_eq_mul]
        cases t <;> simp [val]
      rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _ => sq_nonneg _)
  have e : (∑ i ∈ R, cost c i ^ 2) ≤ ∑ i, cost c i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _)
  linarith [cost_bound hs nonpos]

end Book.PageParity

/-! ## PagePrimeFree -/

/-!
# Prime subgroups and point stabilizers at the two-page endpoint

In a colouring on 4p vertices avoiding the target books, a nontrivial
p-group of automorphisms cannot fix a point when p ≥ 14 is prime.
Otherwise its moved orbit and its fixed points would contain two
p-sets violating the bound for repeated rectangles.

Consequently any transitive automorphism group at the 284-vertex
endpoint has Sylow 71-subgroups of order 71 and an even number of them.
-/

namespace Book.PageParity
open Finset MulAction
variable {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
variable [Fintype X] {c : X → X → Bool} {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem square_forbidden (sz : Fintype.card X=4*p) (large : 14 ≤ p)
    (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false (p-1)) (blue : ¬ Contains c true (p+1))
    (R C : Finset X) (rows : p ≤ R.card) (cols : p ≤ C.card)
    (dis : ∀ i ∈ R, ∀ z ∈ C, i ≠ z)
    (agree : ∀ z ∈ C, ∃ t : Bool, ∀ i ∈ R, c i z=t) : False := by
  classical
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq rows
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq cols
  have r : ¬ Contains c false (p+1-2) := by rwa [show p+1-2=p-1 by omega]
  have bound := repeated_rectangle (n := p+1) (by omega) hs r blue A B
    (fun i hi z hz => dis i (ha hi) z (hb hz)) (fun z hz => by
      obtain ⟨t,e⟩ := agree z (hb hz)
      exact ⟨t,fun i hi => e i (ha hi)⟩)
  rw [ca,cb,sz] at bound
  push_cast at bound
  have pos : 0 < (p : ℤ) := by omega
  have h : 0 < (p:ℤ)^2-12*p-21 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ p-14 by omega) (show (0:ℤ) ≤ p+2 by omega)]
  linarith [mul_pos pos h]

theorem pgroup_fixed (sz : Fintype.card X=4*p) (large : 14 ≤ p)
    (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false (p-1)) (blue : ¬ Contains c true (p+1))
    (inv : Preserves G c) (pg : IsPGroup p G)
    (x : X) (fix : ∀ g : G, g • x=x) : ∀ g : G, g=1 := by
  classical
  let F := fixedPoints G X
  have fixed : x ∈ F := mem_fixedPoints.mpr fix
  have cols : p ≤ F.ncard := by
    have d := pg.card_modEq_card_fixedPoints X
    rw [Nat.card_eq_fintype_card,sz] at d
    have a : p ∣ Nat.card F := Nat.modEq_zero_iff_dvd.mp
      (d.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p 4)))
    rw [← Nat.card_coe_set_eq]
    let _ : Nonempty F := ⟨⟨x,fixed⟩⟩
    exact Nat.le_of_dvd Nat.card_pos a
  intro g
  apply eq_of_smul_eq_smul (α := X)
  intro y
  rw [one_smul]
  by_contra ne
  let T := orbit G y
  have rows : p ≤ T.ncard := by
    have no : Nat.card T ≠ 1 := by
      intro e
      let _ : Subsingleton T := (Nat.card_eq_one_iff_unique.mp e).1
      exact ne (congrArg Subtype.val (Subsingleton.elim (⟨g • y,g,rfl⟩ : T)
        (⟨y,mem_orbit_self y⟩ : T)))
    obtain ⟨n,hn⟩ := pg.card_orbit y
    change Nat.card T=p^n at hn
    have pos : 1≤n := Nat.pos_of_ne_zero fun z => no (by rw [hn,z,pow_zero])
    rw [← Nat.card_coe_set_eq,hn]
    exact le_self_pow₀ hp.out.one_le (by omega)
  have dis (i : X) (hi : i ∈ T) (z : X) (hz : z ∈ F) : i ≠ z := by
    rintro rfl
    obtain ⟨t,rfl⟩ := hi
    have e := mem_fixedPoints.mp hz t⁻¹
    rw [inv_smul_smul] at e
    exact ne (mem_fixedPoints.mp (show y ∈ F from e.symm ▸ hz) g)
  rw [Set.ncard_eq_toFinset_card'] at rows cols
  apply square_forbidden sz large hs red blue _ _ rows cols
  · exact fun i hi z hz => dis i (Set.mem_toFinset.mp hi) z (Set.mem_toFinset.mp hz)
  · intro z hz
    have hf : z ∈ F := Set.mem_toFinset.mp hz
    refine ⟨c y z,fun i hi => ?_⟩
    obtain ⟨t,rfl⟩ := (show i ∈ orbit G y from Set.mem_toFinset.mp hi)
    have e := inv t y z (dis y (mem_orbit_self y) z hf)
    rwa [mem_fixedPoints.mp hf t] at e

variable [Finite G] [IsPretransitive G X]

theorem sylow_size (sz : Fintype.card X=4*p) (large : 14 ≤ p)
    (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false (p-1)) (blue : ¬ Contains c true (p+1))
    (inv : Preserves G c) (S : Sylow p G) : Nat.card S=p := by
  have pos : 0 < Fintype.card X := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  let H := stabilizer S x
  have fixed := pgroup_fixed sz large hs red blue (G := H)
    (fun g => inv g.val.val) (S.isPGroup.to_subgroup H) x
    (fun g => mem_stabilizer_iff.mp g.property)
  have bot : H=⊥ := by
    apply bot_unique
    intro g hg
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (fixed ⟨g,hg⟩))
  have upper : Nat.card S ≤ 4*p := by
    have b := Set.ncard_le_ncard (Set.subset_univ (orbit S x))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,sz,← index_stabilizer] at b
    change H.index ≤ 4*p at b
    rw [bot,Subgroup.index_bot] at b
    exact b
  have lower : p ∣ Nat.card S := by
    apply S.dvd_card_of_dvd_card
    have h := (stabilizer G x).index_dvd_card
    rw [index_stabilizer_of_transitive,Nat.card_eq_fintype_card (α := X),sz] at h
    exact (dvd_mul_left _ _).trans h
  obtain ⟨k,hk⟩ := S.isPGroup.exists_card_eq
  have small : k < 2 := by
    by_contra! bad
    have e := Nat.pow_le_pow_right hp.out.pos bad
    rw [← hk] at e
    nlinarith
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [hk,pow_zero] at lower
    exact (hp.out.not_dvd_one lower).elim
  exact hk.trans (pow_one p)

/-- Any counterexample in this range has an even number of Sylow p-subgroups
in each transitive group of automorphisms. -/
theorem even_sylows (sz : Fintype.card X=4*p) (large : 14 ≤ p) (res : p%4=3)
    (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false (p-1)) (blue : ¬ Contains c true (p+1))
    (inv : Preserves G c) : 2 ∣ Nat.card (Sylow p G) := by
  let S : Sylow p G := Classical.arbitrary _
  have size := sylow_size sz large hs red blue inv S
  by_contra odd
  exact (odd_sylow_prime sz (by omega) res hs inv S size odd).elim red blue

theorem necessary_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) :
    (∀ S : Sylow 71 G, Nat.card S=71) ∧
      2 ∣ Nat.card (Sylow 71 G) ∧ 72 ≤ Nat.card (Sylow 71 G) := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have m := card_sylow_modEq_one 71 G
  have ev := even_sylows (p := 71) sz (by decide) (by decide) hs red blue inv
  refine ⟨sylow_size (p := 71) sz (by decide) hs red blue inv,ev,?_⟩
  unfold Nat.ModEq at m
  omega

end Book.PageParity
