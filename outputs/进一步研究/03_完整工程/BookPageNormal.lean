import BookRamsey
import BookPageSolvable

/-! ## PageHalves -/

/-!
# Two independent involutions on complementary halves

Two involutions cannot each fix exactly the vertices moved by
the other when both halves have size 142. The scalar products
between paired rows force the two partial row sums to have the
same sign. The involution on the other half rules out zero by
parity. Summing all cross scalar products gives a contradiction.
-/

namespace Book.PageParity.Halves
open Finset MulAction Book.PageParity.Small
variable {G X : Type} [Group G] [MulAction G X] [IsPretransitive G X]
variable [Fintype X] [DecidableEq X]
variable {c : X → X → Bool} {B C : Finset X}

omit [IsPretransitive G X] in
private theorem exterior (hs : ∀ i j, c i j=c j i)
    (inv : Preserves G c) (hC : C.card=142) (g : G)
    (sq : ∀ z : X, g • (g • z)=z) (moved : ∀ z, z ∈ C ↔ g • z ≠ z)
    (i : X) (fix : g • i=i) :
    (∑ z ∈ C, shifted c i z) % 4 = 2 := by
  let q (z : X) : ℤ := if z ∈ C ∧ shifted c i z=1 then 1 else 0
  let e := Fintype.equivFin X
  let b (z : X) := if e z < e (g • z) then q z else 0
  have same (z : X) : q (g • z)=q z := by
    by_cases hz : g • z=z
    · rw [hz]
    have iz : i ≠ z := fun h => hz (h ▸ fix)
    have igz : i ≠ g • z := by rw [← fix]; exact (MulAction.injective g).ne iz
    have t := inv g i z iz
    rw [fix] at t
    have cl : g • z ∈ C := (moved _).mpr (by rw [sq]; exact Ne.symm hz)
    simp [q,cl,(moved z).mpr hz,shifted,igz,iz,off _ _ igz,off _ _ iz,t]
  have parts (z : X) : q z = b z + b (g • z) := by
    unfold b
    rw [sq,same]
    rcases lt_trichotomy (e z) (e (g • z)) with l|eq|l
    · simp [l,not_lt_of_ge l.le]
    · have hz := e.injective eq
      have out : z ∉ C := fun h => (moved z).mp h hz.symm
      simp [q,out,eq]
    simp [l,not_lt_of_ge l.le]
  have pair : ∑ z, q z = 2*(∑ z, b z) := by
    have eq : (∑ z, b (g • z)) = ∑ z, b z :=
      Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)
    rw [sum_congr rfl (fun z _ => parts z),sum_add_distrib,eq,two_mul]
  have term (z : X) : 2*q z = if z ∈ C then shifted c i z+1 else 0 := by
    by_cases hz : z ∈ C
    · have iz : i ≠ z := fun h => (moved z).mp hz (h ▸ fix)
      have sign : Sign (shifted c i z) := by
        rw [shifted,ite_eq_right iz,add_zero]
        exact (valid hs).2 _ _ iz
      rcases sign with h|h <;> simp [q,hz,h]
    simp [q,hz]
  have h := sum_congr (s₁ := univ) rfl (fun z _ => term z)
  rw [← mul_sum,pair] at h
  conv_rhs at h =>
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_const,hC]
  norm_num at h
  omega

omit [IsPretransitive G X] in
private theorem agreements
    (inv : Preserves G c) (g : G) {i j : X} (move : g • i=j)
    (fix : ∀ k ∈ C, g • k=k) (out : i ∉ C) (out' : j ∉ C)
    (k : X) (hk : k ∈ C) :
    shifted c i k = shifted c j k ∧ shifted c i k * shifted c j k=1 := by
  have ik : i ≠ k := fun e => out (e.symm ▸ hk)
  have jk : j ≠ k := fun e => out' (e.symm ▸ hk)
  have h := inv g _ _ ik
  rw [move,fix k hk] at h
  rw [shifted,shifted,ite_eq_right ik,ite_eq_right jk,off _ _ ik,off _ _ jk,h]
  cases c i k <;> norm_num [val]

private theorem partial_bound (hs : ∀ i j, c i j=c j i)
    (inv : Preserves G c) (hB : B.card=142) (hC : C.card=142) (split : C=Bᶜ)
    {i j : X} (ne : i ≠ j) (hi : i ∈ B) (hj : j ∈ B)
    (agree : ∀ k ∈ C, shifted c i k = shifted c j k ∧ shifted c i k * shifted c j k=1)
    (neg : dot (shifted c) i j ≤ 0) (s : ℤ) (sign : Sign s) :
    s * (∑ k ∈ B, shifted c i k) ≤
      s * (cost c i + shifted c i j) - 1 - cost c i * shifted c i j := by
  let M := shifted c
  let r := s * (cost c i + M i j) - 1 - cost c i * M i j
  have term (k : X) : s * (M i k + M j k) ≤ 1 + M i k*M j k +
      (if k=i then r else 0) + (if k=j then r else 0) := by
    have d (x : X) : M x x = cost c x := by simp [M,shifted,diag]
    have rev : M j i = M i j := shifted_sym hs j i
    by_cases h : k=i
    · subst k
      rw [d,rev,ite_eq_left rfl,ite_eq_right ne]
      unfold r
      linarith
    by_cases h' : k=j
    · subst k
      rw [d,cost_uniform inv j i,ite_eq_right ne.symm,ite_eq_left rfl]
      unfold r
      linarith
    have si : Sign (M i k) := by
      rw [show M=shifted c from rfl,shifted,ite_eq_right (Ne.symm h),add_zero]
      exact (valid hs).2 _ _ (Ne.symm h)
    have sj : Sign (M j k) := by
      rw [show M=shifted c from rfl,shifted,ite_eq_right (Ne.symm h'),add_zero]
      exact (valid hs).2 _ _ (Ne.symm h')
    rw [ite_eq_right h,ite_eq_right h']
    rcases sign with l|l <;> rcases si with a|a <;> rcases sj with b|b <;> norm_num [l,a,b]
  have same : (∑ k ∈ B, M j k) = ∑ k ∈ B, M i k := by
    have e : (∑ k ∈ B, M j k) + (∑ k ∈ C, M j k) = row M j := by
      rw [split,sum_add_sum_compl]; rfl
    have f : (∑ k ∈ B, M i k) + (∑ k ∈ C, M i k) = row M i := by
      rw [split,sum_add_sum_compl]; rfl
    have a : (∑ k ∈ C, M j k) = ∑ k ∈ C, M i k := sum_congr rfl fun k hk => (agree k hk).1.symm
    have u : row M j = row M i := by unfold M; rw [shifted_row,shifted_row,cost_uniform inv j i]
    rw [a,u,← f] at e
    exact add_right_cancel e
  have prod : (∑ k ∈ B, M i k*M j k) + (∑ k ∈ C, M i k*M j k) ≤ 0 := by
    rw [split,sum_add_sum_compl]; exact neg
  rw [sum_congr rfl (fun k hk => (agree k hk).2),sum_const,hC] at prod
  have q := sum_le_sum (s := B) (fun k _ => term k)
  rw [← mul_sum,sum_add_distrib,same,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,hB,sum_ite_eq',sum_ite_eq',ite_eq_left hi,ite_eq_left hj] at q
  norm_num at q prod
  change s * (∑ k ∈ B, M i k) ≤ r
  linarith

private theorem positive (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (inv : Preserves G c) (hB : B.card=142) (hC : C.card=142) (split : C=Bᶜ)
    (nonpos : ∀ i j, i ≠ j → dot (shifted c) i j ≤ 0)
    (g h : G) (sg : ∀ z : X, g • (g • z)=z) (sh : ∀ z : X, h • (h • z)=z)
    (mg : ∀ z, z ∈ B ↔ g • z ≠ z) (mh : ∀ z, z ∈ C ↔ h • z ≠ z)
    (i : X) (hi : i ∈ B) :
    0 < (∑ k ∈ B, shifted c i k) * (∑ k ∈ C, shifted c i k) := by
  let j := g • i
  have ne : i ≠ j := ((mg i).mp hi).symm
  have hj : j ∈ B := (mg j).mpr (by unfold j; rw [sg]; exact ne)
  have offB : ∀ k ∈ C, g • k=k := by
    intro k hk
    rw [split,mem_compl,mg] at hk
    exact of_not_not hk
  have fix : h • i=i := by
    by_contra e
    have hc := (mh i).mpr e
    rw [split,mem_compl] at hc
    exact hc hi
  have agree := agreements inv g (j := j) rfl offB
    (by rw [split,mem_compl];exact not_not.mpr hi)
    (by rw [split,mem_compl];exact not_not.mpr hj)
  have a := partial_bound hs inv hB hC split ne hi hj agree (nonpos i j ne) 1 (.inr rfl)
  have b := partial_bound hs inv hB hC split ne hi hj agree (nonpos i j ne) (-1) (.inl rfl)
  let u := ∑ k ∈ B, shifted c i k
  let v := ∑ k ∈ C, shifted c i k
  have sum : u+v=2*cost c i+2 := by
    unfold u v
    rw [split,sum_add_sum_compl,← shifted_row]; rfl
  have even : v%4=2 := exterior hs inv hC h sh mh i fix
  have odd : cost c i%2=1 := by
    have d := degree_eq (valid hs) (diag c) i
    unfold cost
    rw [sz] at d
    omega
  have sign : Sign (shifted c i j) := by
    rw [shifted,ite_eq_right ne,add_zero]
    exact (valid hs).2 _ _ ne
  change 0 < u*v
  change 1*u ≤ _ at a
  change (-1)*u ≤ _ at b
  rcases sign with e|e
  · rw [e] at a b
    exact mul_pos (by omega) (by omega)
  rw [e] at a b
  exact mul_pos_of_neg_of_neg (by omega) (by omega)

omit [DecidableEq X] in
private theorem cross (M : X → X → ℤ) (B C : Finset X) (sym : ∀ i j, M i j=M j i) :
    (∑ i ∈ B, ∑ j ∈ C, dot M i j) =
      ∑ k, (∑ i ∈ B, M k i)*(∑ j ∈ C, M k j) := by
  have h (i : X) : (∑ j ∈ C, dot M i j) = ∑ k, M k i * (∑ j ∈ C, M k j) := by
    unfold dot
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by rw [sym i k,sym j k])
  simp_rw [h]
  rw [sum_comm]
  simp only [← sum_mul]

theorem independent (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (inv : Preserves G c) (hB : B.card=142) (hC : C.card=142) (split : C=Bᶜ)
    (g h : G) (sg : ∀ z : X, g • (g • z)=z) (sh : ∀ z : X, h • (h • z)=z)
    (mg : ∀ z, z ∈ B ↔ g • z ≠ z) (mh : ∀ z, z ∈ C ↔ h • z ≠ z) :
    Contains c false 70 ∨ Contains c true 72 := by
  by_contra! bad
  have nonpos := shifted_nonpos (n := 72) (by omega) hs bad.1 bad.2
  have neg : (∑ i ∈ B, ∑ j ∈ C, dot (shifted c) i j) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    apply sum_nonpos
    intro j hj
    exact nonpos i j (fun e => by subst j; rw [split,mem_compl] at hj; exact hj hi)
  rw [cross _ _ _ (shifted_sym hs)] at neg
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  apply neg.not_gt
  apply sum_pos _ univ_nonempty
  intro i _
  by_cases hi : i ∈ B
  · exact positive sz hs inv hB hC split nonpos g h sg sh mg mh i hi
  rw [mul_comm]
  exact positive sz hs inv hC hB (by rw [split,compl_compl]) nonpos h g sh sg mh mg i
    (by rw [split,mem_compl]; exact hi)

end Book.PageParity.Halves

/-! ## PageOrbits284 -/

/-!
# Orbits of normal subgroups of order prime to 71

If A is such a subgroup then A commutes with P, where P has
order 71. The product AP cannot act transitively because P is
normal in AP. Hence a nontrivial A has orbits of size two, and
AP has two orbits of size 142.
-/

namespace Book.PageParity.Small
open Subgroup MulAction
variable {G X : Type} [Group G] [Finite G] [MulAction G X]

private theorem normal_divisor (H A : Subgroup G) [A.Normal] :
    H.relIndex A ∣ H.index := by
  have eq : A.relIndex H * H.index = H.relIndex A * A.index := by
    rw [← index_inf,← index_inf,inf_comm]
  obtain ⟨k,hk⟩ := relIndex_dvd_index_of_normal A H
  rw [hk,mul_left_comm (H.relIndex A)] at eq
  exact ⟨k,Nat.eq_of_mul_eq_mul_left (A.subgroupOf H).index_pos eq⟩

theorem orbit_divisor (A K : Subgroup G) (le : A ≤ K)
    (norm : (A.subgroupOf K).Normal) (x : X) :
    (orbit A x).ncard ∣ (orbit K x).ncard := by
  have d := normal_divisor ((stabilizer G x).subgroupOf K) (A.subgroupOf K)
  rw [relIndex_subgroupOf le] at d
  change ((stabilizer G x).subgroupOf A).index ∣ ((stabilizer G x).subgroupOf K).index at d
  rwa [stabilizer_subgroupOf,stabilizer_subgroupOf,index_stabilizer,index_stabilizer] at d

omit [Finite G] in
theorem transitive_of_full_orbit [Finite X] (K : Subgroup G) (x : X)
    (full : (orbit K x).ncard=Nat.card X) : IsPretransitive K X := by
  have h : orbit K x=Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ,full])
  constructor
  intro i j
  obtain ⟨s,hs⟩ := (show i ∈ orbit K x from h.symm ▸ Set.mem_univ i)
  obtain ⟨t,ht⟩ := (show j ∈ orbit K x from h.symm ▸ Set.mem_univ j)
  exact ⟨t*s⁻¹,by rw [mul_smul,← hs,inv_smul_smul]; exact ht⟩

variable [Fintype X] [FaithfulSMul G X] {c : X → X → Bool}

omit [Finite G] in
theorem prime_orbit (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (P : Subgroup G) (cp : Nat.card P=71) (x : X) :
    (orbit P x).ncard=71 := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have d := (stabilizer P x).index_dvd_card
  rw [index_stabilizer,cp] at d
  apply ((show Nat.Prime 71 by decide).eq_one_or_self_of_dvd _ d).resolve_left
  intro e
  rw [← index_stabilizer] at e
  have fix : ∀ g : P, g • x=x := by
    intro g
    exact mem_stabilizer_iff.mp (show g ∈ stabilizer P x by rw [index_eq_one.mp e]; exact mem_top _)
  have trivial := pgroup_fixed (p := 71) sz (by decide) hs red blue (G := P)
    (fun g => inv g.val) (IsPGroup.of_card (cp.trans (pow_one _).symm)) x fix
  have bot : P=⊥ := by
    apply bot_unique
    intro g hg
    exact mem_bot.mpr (congrArg Subtype.val (trivial ⟨g,hg⟩))
  rw [bot] at cp
  simp at cp

theorem not_full (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (P K : Subgroup G) (cp : Nat.card P=71)
    (le : P ≤ K) (norm : (P.subgroupOf K).Normal) (x : X) :
    (orbit K x).ncard < 284 := by
  have bound := Set.ncard_le_ncard (Set.subset_univ (orbit K x))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,sz] at bound
  refine lt_of_le_of_ne bound (fun eq => ?_)
  let _ := transitive_of_full_orbit K x (by rw [Nat.card_eq_fintype_card,sz,eq])
  have h : Nat.card (P.subgroupOf K)=71 :=
    (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans cp
  exact (normal_prime_284 sz hs (G := K) (fun g => inv g.val) (P.subgroupOf K) h).elim red blue

variable [IsPretransitive G X]

theorem orbit_sizes (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (P : Subgroup G) (cp : Nat.card P=71)
    (A : Subgroup G) [A.Normal] (no : ¬71 ∣ Nat.card A) (non : A ≠ ⊥)
    (x : X) : (orbit A x).ncard=2 ∧ (orbit (A ⊔ P : Subgroup G) x).ncard=142 := by
  classical
  let K := A ⊔ P
  have few := few_orbits sz A no
  have le : P ≤ K := le_sup_right
  have incl : A ≤ centralizer (P : Set G) := by
    intro b hb
    exact mem_centralizer_iff.mpr (fun a ha =>
      (commutes sz hs red blue inv cp few ⟨a,ha⟩ ⟨b,hb⟩).eq)
  have norm : (P.subgroupOf K).Normal :=
    (normal_subgroupOf_iff_le_normalizer le).mpr
      (sup_le (incl.trans (centralizer_le_normalizer _)) le_normalizer)
  have small := not_full sz hs red blue inv P K cp le norm x
  have pdiv := orbit_divisor P K le norm x
  rw [prime_orbit sz hs red blue inv P cp] at pdiv
  have adiv := orbit_divisor A K le_sup_left inferInstance x
  have all := normal_divisor (stabilizer G x) A
  change ((stabilizer G x).subgroupOf A).index ∣ _ at all
  rw [stabilizer_subgroupOf,index_stabilizer,index_stabilizer_of_transitive,
    Nat.card_eq_fintype_card,sz] at all
  have lower : 1 < (orbit A x).ncard := by
    by_contra! b
    have one : (orbit A x).ncard = 1 := by
      rw [← index_stabilizer] at b ⊢
      have p := (stabilizer A x).index_pos
      omega
    rw [← index_stabilizer] at one
    have fix (a : G) (ha : a ∈ A) : a • x=x :=
      mem_stabilizer_iff.mp (show (⟨a,ha⟩ : A) ∈ stabilizer A x by
        rw [index_eq_one.mp one];exact mem_top _)
    apply non
    apply bot_unique
    intro a ha
    apply mem_bot.mpr
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x y
    have h := fix (g⁻¹*a*g) ((inferInstance : A.Normal).conj_mem' a ha g)
    rw [one_smul,show a • (g • x)=g • ((g⁻¹*a*g) • x) by
      rw [← mul_smul,← mul_smul]; congr 1; group,h]
  have ub := few x
  have pos := (stabilizer K x).index_pos
  rw [index_stabilizer] at pos
  have disj : (orbit A x).ncard=2 ∨ (orbit A x).ncard=3 ∨ (orbit A x).ncard=4 := by omega
  change _ ∧ (orbit K x).ncard=142
  rcases disj with e|e|e <;> rw [e] at adiv all ⊢ <;> omega

end Book.PageParity.Small

/-! ## PageNormalSize -/

/-!
# The normal subgroups of order prime to 71

In a hypothetical transitive witness on 284 vertices, every such
subgroup has order at most two. On the two orbits of the product
with a Sylow subgroup, a permutation that moves one point moves all
points of that orbit. A nontrivial point stabilizer would therefore
produce two independent involutions on complementary halves.
-/

namespace Book.PageParity
open Subgroup MulAction Finset
variable {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
variable [Fintype X] {A P : Subgroup G}

namespace Small

omit [FaithfulSMul G X] in
private theorem involution (two : ∀ z : X, (orbit A z).ncard=2)
    (a : G) (ha : a ∈ A) (x : X) : a • (a • x)=x := by
  by_cases e : a • x=x
  · rw [e,e]
  have eq : ({a • x,x} : Set X) = orbit A x := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset ⟨⟨a,ha⟩,rfl⟩ (Set.singleton_subset_iff.mpr (mem_orbit_self x))
    rw [Set.ncard_pair e,two]
  have m : a • (a • x) ∈ orbit A x :=
    ⟨⟨a*a,A.mul_mem ha ha⟩,mul_smul a a x⟩
  rw [← eq,Set.mem_insert_iff,Set.mem_singleton_iff] at m
  exact m.resolve_left (fun h => e (MulAction.injective a h))

private theorem central_action (two : ∀ z : X, (orbit A z).ncard=2)
    (com : ∀ a : P, ∀ b : A, Commute a.val b.val)
    (a : G) (ha : a ∈ A) : A ⊔ P ≤ centralizer ({a} : Set G) := by
  have inv (t : G) (ht : t ∈ A) : t⁻¹=t := by
    have e : t*t=1 := eq_of_smul_eq_smul (α := X)
      (fun x => by rw [mul_smul,one_smul,involution two t ht x])
    exact (mul_eq_one_iff_eq_inv.mp e).symm
  apply sup_le
  · intro b hb
    apply mem_centralizer_singleton_iff.mpr
    have h := inv (a*b) (A.mul_mem ha hb)
    rw [mul_inv_rev,inv _ hb,inv _ ha] at h
    exact h
  intro u hu
  exact mem_centralizer_singleton_iff.mpr (com ⟨u,hu⟩ ⟨a,ha⟩)

omit [FaithfulSMul G X] [Fintype X] in
private theorem prop_fixed {K : Subgroup G} {a : G}
    (cen : K ≤ centralizer ({a} : Set G)) {x y : X} (orb : y ∈ orbit K x) :
    a • y=y ↔ a • x=x := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := orb
  have h := mem_centralizer_singleton_iff.mp (cen hk)
  change a • (k • x)=k • x ↔ _
  rw [← mul_smul,← h.eq,mul_smul]
  exact (MulAction.injective k).eq_iff

variable [IsPretransitive G X] {c : X → X → Bool}

private theorem no_fix (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) [A.Normal]
    (two : ∀ z : X, (orbit A z).ncard=2)
    (half : ∀ z : X, (orbit (A ⊔ P : Subgroup G) z).ncard=142)
    (com : ∀ a : P, ∀ b : A, Commute a.val b.val)
    (a : G) (ha : a ∈ A) (x : X) (fix : a • x=x) : a=1 := by
  classical
  apply eq_of_smul_eq_smul (α := X)
  intro y
  rw [one_smul]
  by_contra move
  let K := A ⊔ P
  let B := (orbit K y).toFinset
  let C := (orbit K x).toFinset
  have hb : B.card=142 := by unfold B; rw [← Set.ncard_eq_toFinset_card']; exact half y
  have hc : C.card=142 := by unfold C; rw [← Set.ncard_eq_toFinset_card']; exact half x
  have cen := central_action two com a ha
  have bm (z : X) (h : z ∈ B) : a • z ≠ z :=
    fun e => move ((prop_fixed cen (Set.mem_toFinset.mp h)).mp e)
  have cf (z : X) (h : z ∈ C) : a • z = z :=
    (prop_fixed cen (Set.mem_toFinset.mp h)).mpr fix
  have split : C=Bᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun z hz => mem_compl.mpr (fun h => bm z h (cf z hz))
    rw [card_compl,hc,hb,sz]
  have mg (z : X) : z ∈ B ↔ a • z ≠ z := by
    refine ⟨bm z,fun d => of_not_not (fun h => d (cf _ ?_))⟩
    rw [split,mem_compl]
    exact h
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G y x
  let b := g*a*g⁻¹
  have bh : b ∈ A := (inferInstance : A.Normal).conj_mem _ ha g
  have equiv (z : X) : b • (g • z)=g • z ↔ a • z=z := by
    unfold b
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact (MulAction.injective g).eq_iff
  have bmove : b • x ≠ x := by rw [← hg]; exact fun e => move ((equiv y).mp e)
  have bfix : b • (g • x)=g • x := (equiv x).mpr fix
  have cent := central_action two com b bh
  have cm (z : X) (hz : z ∈ C) : b • z ≠ z :=
    fun e => bmove ((prop_fixed cent (Set.mem_toFinset.mp hz)).mp e)
  have gx : g • x ∈ B := by
    by_contra h
    exact cm _ (by rw [split,mem_compl]; exact h) bfix
  have yf : b • y=y := (prop_fixed cent (Set.mem_toFinset.mp gx)).mp bfix
  have mh (z : X) : z ∈ C ↔ b • z ≠ z := by
    refine ⟨cm z,fun d => ?_⟩
    rw [split,mem_compl]
    exact fun h => d ((prop_fixed cent (Set.mem_toFinset.mp h)).mpr yf)
  exact (Halves.independent sz hs inv hb hc split a b
    (involution two a ha) (involution two b bh) mg mh).elim red blue

end Small

variable [Finite G] [IsPretransitive G X] {c : X → X → Bool}

theorem normal_size_284 (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (A : Subgroup G) [A.Normal] (no : ¬71 ∣ Nat.card A) :
    Nat.card A ≤ 2 := by
  classical
  by_cases trivial : A=⊥
  · rw [trivial]; simp
  let S : Sylow 71 G := Classical.arbitrary _
  let P : Subgroup G := S
  have cp : Nat.card P=71 := (necessary_284 sz hs red blue inv).1 S
  have sizes := Small.orbit_sizes sz hs red blue inv P cp A no trivial
  have two (z : X) := (sizes z).1
  have half (z : X) := (sizes z).2
  have com := Small.commutes sz hs red blue inv cp (Small.few_orbits sz A no)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card X by omega)
  let f : A → orbit A x := fun a => ⟨a • x,a,rfl⟩
  have inj : Function.Injective f := by
    intro a b h
    have eq : a.val • x=b.val • x := congrArg Subtype.val h
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    exact Small.no_fix sz hs red blue inv two half com _
      (A.mul_mem (A.inv_mem a.property) b.property) x (by rw [mul_smul,← eq,inv_smul_smul])
  have e := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_coe_set_eq,two] at e

end Book.PageParity
