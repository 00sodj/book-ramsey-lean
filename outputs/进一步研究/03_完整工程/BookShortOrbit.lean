import BookRamsey
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! ## OrbitTwo -/

/-!
# Two fixed points and an orbit of size at most two

For a finite group of permutations in which each nonidentity element
has exactly two fixed points, a point fixed by an element of order at
least seven belongs to an orbit of size at most two. Only points with
a nontrivial stabilizer take part in the count.
-/

namespace Book.ShortOrbit
open Finset MulAction

private theorem arithmetic {I : Type} [Fintype I] (s : I → ℕ) (M : ℕ) (a : I)
    (count : (∑ i, s i) + 2*M = Fintype.card I*M + 2)
    (sizes : ∀ i, 2*s i=M ∨ 3*s i ≤ M) (high : 7*s a ≤ M) : s a ≤ 2 := by
  classical
  by_contra! bad
  have bound (u : Finset I) : 2*(∑ i ∈ u, s i) ≤ u.card*M := by
    rw [mul_sum]
    have h : ∑ i ∈ u, 2*s i ≤ ∑ _ ∈ u, M :=
      sum_le_sum fun i _ => by have := sizes i; omega
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h
  have c : Fintype.card I = 3 := by
    have h := bound univ
    rw [card_univ] at h
    have ea : s a ≤ ∑ i, s i := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ a)
    by_cases lt : Fintype.card I ≤ 2
    · have t := Nat.mul_le_mul_right M lt
      omega
    by_contra ne
    have v := Nat.mul_le_mul_right M (show 4 ≤ Fintype.card I by omega)
    omega
  let T := univ.erase a
  have ct : T.card=2 := by simp [T,c]
  have split : (∑ i ∈ T, s i) + s a = ∑ i, s i := sum_erase_add univ s (mem_univ a)
  rw [c] at count
  have full (j : I) (mem : j ∈ T) : 2*s j=M := by
    rcases sizes j with r|r
    · exact r
    have t := bound (T.erase j)
    rw [card_erase_of_mem mem,ct] at t
    have z := sum_erase_add T s mem
    omega
  have b : 2*(∑ i ∈ T, s i) = 2*M := by
    rw [mul_sum,sum_congr rfl full,sum_const,ct,nsmul_eq_mul,Nat.cast_id]
  omega

section Finite
variable {G X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]

private theorem fixed_count (two : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) :
    Fintype.card X + 2*Fintype.card G =
      Nat.card (orbitRel.Quotient G X)*Fintype.card G + 2 := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  have b := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have a (g : G) (m : g ∈ univ.erase 1) : Fintype.card (fixedBy X g)=2 := by
    rw [← Nat.card_eq_fintype_card,two g (mem_erase.mp m).1]
  have t : Fintype.card (fixedBy X (1:G))=Fintype.card X := by
    simp [fixedBy]
  rw [← sum_erase_add _ _ (mem_univ (1:G)),sum_congr rfl a,t,sum_const,
    card_erase_of_mem (mem_univ (1:G)),card_univ,nsmul_eq_mul,Nat.cast_id] at b
  rw [Nat.card_eq_fintype_card]
  have := Fintype.card_pos (α := G)
  rw [← b]
  omega

theorem small (two : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (moved : ∀ x : X, ∃ g : G, g ≠ 1 ∧ g • x = x)
    {g : G} (big : 7 ≤ orderOf g) {x : X} (fix : g • x = x) :
    Nat.card (orbit G x) ≤ 2 := by
  classical
  let I := orbitRel.Quotient G X
  let _ := Fintype.ofFinite I
  let s (i : I) := Nat.card i.orbit
  have sum : (∑ i, s i) = Fintype.card X := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits' G X),Fintype.card_sigma]
    exact sum_congr rfl fun _ _ => Nat.card_eq_fintype_card
  have c := fixed_count two
  rw [Nat.card_eq_fintype_card,← sum] at c
  have st (y : X) : Nat.card (orbit G y) * Nat.card (stabilizer G y) = Fintype.card G := by
    simp only [Nat.card_eq_fintype_card,card_orbit_mul_card_stabilizer_eq_card_group]
  have low (i : I) : 2*s i=Fintype.card G ∨ 3*s i ≤ Fintype.card G := by
    induction i using Quotient.inductionOn with
    | _ y =>
      change 2*Nat.card (orbit G y)=_ ∨ 3*Nat.card (orbit G y) ≤ _
      obtain ⟨u,ne,hy⟩ := moved y
      let p : stabilizer G y := ⟨u,hy⟩
      have np : p ≠ 1 := fun e => ne (congrArg Subtype.val e)
      have pos : 1 < Nat.card (stabilizer G y) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr ⟨p,1,np⟩
      rw [← st y,mul_comm (Nat.card _)]
      by_cases e : Nat.card (stabilizer G y)=2
      · exact Or.inl (by rw [e])
      exact Or.inr (Nat.mul_le_mul_right _ (by omega))
  have top : 7*Nat.card (orbit G x) ≤ Fintype.card G := by
    let p : stabilizer G x := ⟨g,fix⟩
    have ord : orderOf p = orderOf g := (Subgroup.orderOf_coe p).symm
    have dv := orderOf_dvd_natCard p
    rw [ord] at dv
    rw [← st x,mul_comm (Nat.card _)]
    exact Nat.mul_le_mul_right _ (big.trans (Nat.le_of_dvd Nat.card_pos dv))
  exact arithmetic s (Fintype.card G) (Quotient.mk'' x) c low top
end Finite
end Book.ShortOrbit

/-! ## OrbitShare -/

namespace Book.ShortOrbit
open Finset MulAction
variable {G X : Type} [Group G] [Fintype G] [MulAction G X]

def TwoFixed (G X : Type) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ a b : X, a ≠ b ∧ ∀ x, g • x = x ↔ x=a ∨ x=b

omit [Fintype G] in
private theorem forced {Y : Type} [MulAction G Y] [Fintype Y] {y : Y}
    (h : Nat.card (orbit G y) ≤ 2) {b : G} (p : b^29=1) : b • y = y := by
  classical
  by_contra ne
  have n : b • (b • y) ≠ y := by
    intro eq
    have q (i : ℕ) : (b^(2*i)) • y = y := by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.mul_succ,add_comm,pow_add,mul_smul,ih,pow_two,mul_smul,eq]
    apply ne
    calc
      b • y = b^29 • y := by rw [show 29=1+2*14 by decide,pow_add,mul_smul,q,pow_one]
      _ = y := by rw [p,one_smul]
  have v : b • (b • y) ≠ b • y := fun e => ne ((MulAction.injective b) e)
  let S : Finset Y := {b • (b • y), b • y, y}
  have card : S.card = 3 := by simp [S,ne,n,v]
  have le : S ⊆ (orbit G y).toFinset := by
    intro i hi
    rw [Set.mem_toFinset]
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨b*b,mul_smul _ _ _⟩
    · exact ⟨b,rfl⟩
    · exact mem_orbit_self _
  have c := card_le_card le
  rw [card,Set.toFinset_card] at c
  rw [Nat.card_eq_fintype_card] at h
  omega

theorem shares (two : TwoFixed G X) {a b : G} (big : 7 ≤ orderOf a) (p : b^29=1)
    {x : X} (f : a • x = x) : b • x = x := by
  classical
  let S : Set X := {y | ∃ g : G, g ≠ 1 ∧ g • y = y}
  have stable (g : G) {y : X} (hy : y ∈ S) : g • y ∈ S := by
    obtain ⟨h,ne,e⟩ := hy
    exact ⟨g*h*g⁻¹,by simpa using ne,by rw [mul_smul,inv_smul_smul,mul_smul,e]⟩
  let _ : MulAction G S := {
    smul := fun g y => ⟨g • y.val,stable g y.property⟩
    one_smul := fun y => Subtype.ext (one_smul G y.val)
    mul_smul := fun g h y => Subtype.ext (mul_smul g h y.val)
  }
  have finite : S.Finite := by
    let I := {g : G // g ≠ 1}
    have fin (g : I) : {y : X | g.val • y = y}.Finite := by
      obtain ⟨u,v,_,uv⟩ := two g.val g.property
      exact (Set.finite_singleton v).insert u |>.subset (fun y h => (uv y).mp h)
    refine (Set.finite_iUnion fin).subset ?_
    rintro y ⟨g,ne,e⟩
    exact Set.mem_iUnion.mpr ⟨⟨g,ne⟩,e⟩
  let _ := finite.fintype
  have moved (y : S) : ∃ g : G, g ≠ 1 ∧ g • y = y := by
    obtain ⟨g,ne,e⟩ := y.property
    exact ⟨g,ne,Subtype.ext e⟩
  have card (g : G) (ne : g ≠ 1) : Nat.card (fixedBy S g) = 2 := by
    obtain ⟨u,v,d,h⟩ := two g ne
    let e : S := ⟨u,g,ne,(h u).mpr (Or.inl rfl)⟩
    let l : S := ⟨v,g,ne,(h v).mpr (Or.inr rfl)⟩
    have el : e ≠ l := fun q => d (congrArg Subtype.val q)
    have eq : (fixedBy S g).toFinset = {e,l} := by
      ext y
      rw [Set.mem_toFinset,mem_insert,mem_singleton,← Subtype.val_inj,← Subtype.val_inj]
      change (g • y = y) ↔ _
      rw [← Subtype.val_inj]
      exact h y.val
    rw [Nat.card_eq_fintype_card,← Set.toFinset_card,eq]
    simp [el]
  have ne : a ≠ 1 := by intro e; rw [e,orderOf_one] at big; omega
  let y : S := ⟨x,a,ne,f⟩
  have fy : a • y = y := Subtype.ext f
  exact congrArg Subtype.val (forced (small card moved big fy) p)
end Book.ShortOrbit

/-! ## OrbitRoots -/

/-!
# Finite order operators over an algebraically closed field

For a cyclic action we sum the eigenvectors obtained with every n-th
root of unity. This argument does not require a finite-dimensional
ambient space, an analytic norm or a preferred generator of the roots.
-/

namespace Book.ShortOrbit
open Finset Polynomial
variable {K V : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] {n : ℕ}

theorem root_count (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (hn : 0 < n) :
    (nthRootsFinset n (1 : K)).card = n := by
  classical
  have nn : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have p : Separable ((X : K[X])^n-C 1) := separable_X_pow_sub_C 1 nn one_ne_zero
  rw [nthRootsFinset_def,nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots p),
    IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]

theorem root_sum (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (hn : 0 < n)
    (i : Fin n) : (∑ z ∈ nthRootsFinset n (1:K), z^i.val) = if i.val=0 then (n:K) else 0 := by
  classical
  let S := nthRootsFinset n (1:K)
  split
  next e => simp [e,root_count K hn]
  next e =>
    have pos : 0 < i.val := Nat.pos_of_ne_zero e
    obtain ⟨a,ha,ne⟩ : ∃ a ∈ S, a^i.val ≠ 1 := by
      by_contra! bad
      have sub : S ⊆ nthRootsFinset i.val (1:K) :=
        fun _ h => (mem_nthRootsFinset pos 1).mpr (bad _ h)
      have u := card_le_card sub
      rw [root_count K pos] at u
      exact i.isLt.not_ge ((root_count K hn).symm.le.trans u)
    have nz := ne_zero_of_mem_nthRootsFinset one_ne_zero ha
    have p : a^n=1 := (mem_nthRootsFinset hn _).mp ha
    have u : a^i.val*(∑ z ∈ S, z^i.val) = ∑ z ∈ S, z^i.val := by
      rw [mul_sum]
      apply sum_bij (fun x _ => a*x)
      · intro x hx
        exact (mem_nthRootsFinset hn _).mpr (by rw [mul_pow,p,(mem_nthRootsFinset hn _).mp hx,one_mul])
      · exact fun _ _ _ _ => mul_left_cancel₀ nz
      · intro y hy
        exact ⟨a⁻¹*y,(mem_nthRootsFinset hn _).mpr
          (by rw [mul_pow,inv_pow,p,(mem_nthRootsFinset hn _).mp hy,inv_one,one_mul]),
          mul_inv_cancel_left₀ nz _⟩
      · exact fun x _ => (mul_pow a x _).symm
    apply (mul_eq_zero.mp (show (a^i.val-1)*(∑ z ∈ S, z^i.val) = 0 by
      rw [sub_mul,one_mul,u,sub_self])).resolve_left (sub_ne_zero.mpr ne)

omit [CharZero K] [IsAlgClosed K] in
theorem root_vector (T : Module.End K V) (hn : 0 < n) (pow : T^n=1)
    {z : K} (hz : z ∈ nthRootsFinset n 1) (x : V) :
    let v := ∑ i : Fin n, (z^i.val) • ((T^i.val) x)
    T v = z⁻¹ • v := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have a := (mem_nthRootsFinset hn 1).mp hz
  have nz := ne_zero_of_mem_nthRootsFinset one_ne_zero hz
  dsimp only
  rw [map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1:Fin n)) _ _ ?_
  intro i
  have w : (Equiv.addRight (1:Fin n) i).val = (i.val+1)%n := by
    change (i.val + (1:Fin n).val)%n = _
    rw [Fin.val_one',Nat.add_mod_mod]
  rw [w,← pow_eq_pow_mod _ a,← pow_eq_pow_mod _ pow,pow_succ' z,pow_succ' T,
    smul_smul,inv_mul_cancel_left₀ nz,map_smul]
  rfl

/-- A linear identity on every eigenvector holds on the whole invariant space. -/
theorem eigen_ext (T : Module.End K V) (hn : 0 < n) (pow : T^n=1)
    (W : Submodule K V) (closed : ∀ x ∈ W, T x ∈ W)
    (U : Submodule K V) (h : ∀ x ∈ W, ∀ z : K, T x = z • x → x ∈ U) :
    W ≤ U := by
  intro x hx
  have on (j : ℕ) : (T^j) x ∈ W := by
    induction j with
    | zero => simpa
    | succ j ih => rw [pow_succ']; exact closed _ ih
  let S := nthRootsFinset n (1:K)
  have inU : (∑ z ∈ S, ∑ i : Fin n, (z^i.val) • ((T^i.val) x)) ∈ U := by
    refine U.sum_mem fun z hz => h _ ?_ _ (root_vector T hn pow hz x)
    exact W.sum_mem fun i _ => W.smul_mem _ (on i.val)
  have e : (∑ z ∈ S, ∑ i : Fin n, (z^i.val) • ((T^i.val) x)) = (n:K) • x := by
    rw [sum_comm]
    simp_rw [← Finset.sum_smul, show S = nthRootsFinset n (1:K) from rfl, root_sum K hn]
    rw [sum_eq_single (⟨0,hn⟩:Fin n)]
    · simp
    · intro i _ ne
      have d : i.val ≠ 0 := fun z => ne (Fin.ext z)
      simp [d]
    · simp
  rw [e] at inU
  have u := U.smul_mem ((n:K)⁻¹) inU
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at u
  exact u

end Book.ShortOrbit

/-! ## OrbitPlane -/

/-!
# Eigenlines in an invariant plane

Every nonscalar finite-order operator on a two-dimensional space over
an algebraically closed field of characteristic zero has exactly two
invariant lines. Everything is expressed inside the ambient space.
-/

namespace Book.ShortOrbit
open Submodule Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Ray (W : Submodule K V) :=
  {D : Submodule K V // ∃ x ∈ W, x ≠ 0 ∧ D = K ∙ x}

variable {W : Submodule K V}

theorem pair_span (W : Submodule K V) [FiniteDimensional K W]
    (bound : finrank K W ≤ 2) {x y : V} (hx : x ∈ W) (hy : y ∈ W)
    (nz : x ≠ 0) (out : y ∉ K ∙ x) : W = span K {x,y} := by
  let _ : FiniteDimensional K (span K {x,y}) := Module.Finite.span_of_finite K ((Set.finite_singleton y).insert x)
  have l : K ∙ x ≤ span K {x,y} :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span (by simp))
  have low : 1 < finrank K (span K {x,y}) := by
    have ne : ¬span K {x,y} ≤ K ∙ x := fun e => out (e (subset_span (by simp)))
    have h := lt_of_le_not_ge l ne
    by_contra! c
    apply h.ne
    exact Submodule.eq_of_le_of_finrank_le l (by rw [finrank_span_singleton nz]; exact c)
  exact (Submodule.eq_of_le_of_finrank_le
    (show span K {x,y} ≤ W by
      rw [span_le]
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl|e
      · exact hx
      · rw [Set.mem_singleton_iff.mp e]; exact hy) (by omega)).symm

theorem generated_by_pair (x y : V) : finrank K (span K {x,y}) ≤ 2 := by
  classical
  apply le_trans (finrank_span_le_card _)
  by_cases e : x=y <;> simp [e]

private theorem proportional {x y : V} (h : x ∈ K ∙ y) (hx : x ≠ 0) : K ∙ x = K ∙ y := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h
  have n : a ≠ 0 := by intro e; rw [e,zero_smul] at hx; contradiction
  exact span_singleton_smul_eq (isUnit_iff_ne_zero.mpr n) y

theorem ray_fixed (T : Module.End K V) (inj : Function.Injective T) {x : V} (nz : x ≠ 0) :
    map T (K ∙ x) = K ∙ x ↔ ∃ a : K, T x = a • x := by
  rw [map_span, Set.image_singleton]
  constructor
  · intro e
    have m : T x ∈ K ∙ x := e ▸ mem_span_singleton_self (T x)
    obtain ⟨a,h⟩ := mem_span_singleton.mp m
    exact ⟨a,h.symm⟩
  rintro ⟨a,h⟩
  exact proportional (mem_span_singleton.mpr ⟨a,h.symm⟩)
    (fun e => nz (inj (e.trans (map_zero T).symm)))

private theorem along (T : Module.End K V) {x y v : V} {a b c : K}
    (hx : T x = a • x) (hy : T y = b • y) (hv : T v = c • v) (nv : v ≠ 0)
    (ne : c ≠ a) (m : v ∈ span K {x,y}) : K ∙ v = K ∙ y := by
  obtain ⟨r,s,j⟩ := mem_span_pair.mp m
  have e : (c-a) • v = ((b-a)*s) • y := by
    rw [sub_smul,← hv,← j,map_add,map_smul,map_smul,hx,hy]
    module
  have n := sub_ne_zero.mpr ne
  apply proportional _ nv
  exact mem_span_singleton.mpr ⟨(c-a)⁻¹*((b-a)*s), by rw [mul_smul,← e,inv_smul_smul₀ n]⟩

variable [CharZero K] [IsAlgClosed K]

private theorem outside (T : Module.End K V) (closed : ∀ v ∈ W, T v ∈ W)
    {n : ℕ} (hn : 0 < n) (hp : T^n=1)
    (U : Submodule K V) (ne : ¬ W ≤ U) :
    ∃ x ∈ W, x ∉ U ∧ ∃ a : K, T x = a • x := by
  by_contra! none
  apply ne
  exact eigen_ext T hn hp W closed U fun x h z f => Classical.byContradiction
    (fun e => none x h e z f)

theorem two_rays [FiniteDimensional K W] (bound : finrank K W ≤ 2)
    (T : Module.End K V) (inj : Function.Injective T) (closed : ∀ v ∈ W, T v ∈ W)
    {n : ℕ} (hn : 0 < n) (hp : T^n=1)
    (moved : ∃ D : Ray W, D.val.map T ≠ D.val) :
    ∃ A B : Ray W, A ≠ B ∧ ∀ D : Ray W, D.val.map T = D.val ↔ D=A ∨ D=B := by
  obtain ⟨D,hd⟩ := moved
  obtain ⟨d,md,nd,ed⟩ := D.property
  rw [ed,ne_eq,ray_fixed T inj nd] at hd
  have bot : ¬ W ≤ ⊥ := fun bl => nd (by simpa using bl md)
  obtain ⟨x,hx,nx,a,tx⟩ := outside T closed hn hp ⊥ bot
  have ax : x ≠ 0 := fun z => nx (by simpa using z)
  have no : ¬ W ≤ K ∙ x := by
    intro le
    obtain ⟨b,e⟩ := mem_span_singleton.mp (le md)
    exact hd ⟨a, by rw [← e,map_smul,tx,smul_comm]⟩
  obtain ⟨y,hy,ny,b,ty⟩ := outside T closed hn hp _ no
  have ay : y ≠ 0 := by intro e; simp [e] at ny
  have basis := pair_span W bound hx hy ax ny
  have ne : a ≠ b := by
    rintro rfl
    rw [basis] at md
    obtain ⟨r,s,e⟩ := mem_span_pair.mp md
    exact hd ⟨a,by rw [← e,map_add,map_smul,map_smul,tx,ty]; module⟩
  let A : Ray W := ⟨K ∙ x,x,hx,ax,rfl⟩
  let B : Ray W := ⟨K ∙ y,y,hy,ay,rfl⟩
  have neq : A ≠ B := by
    intro e
    have u : K ∙ x = K ∙ y := congrArg Subtype.val e
    exact ny (u.symm ▸ mem_span_singleton_self y)
  refine ⟨A,B,neq,fun R => ?_⟩
  constructor
  · intro e
    obtain ⟨v,mv,nv,ev⟩ := R.property
    rw [ev,ray_fixed T inj nv] at e
    obtain ⟨c,tv⟩ := e
    rw [basis] at mv
    by_cases u : c=a
    · rw [Set.pair_comm] at mv
      exact Or.inl (Subtype.ext (ev.trans (along T ty tx tv nv (u ▸ ne) mv)))
    exact Or.inr (Subtype.ext (ev.trans (along T tx ty tv nv u mv)))
  · rintro (rfl|rfl)
    · exact (ray_fixed T inj ax).mpr ⟨_,tx⟩
    · exact (ray_fixed T inj ay).mpr ⟨_,ty⟩

end Book.ShortOrbit

/-! ## OrbitAct -/

/-!
# Odd rotations in a common invariant plane

The group acting on the set of lines can have a kernel. We work with
its finite permutation image when applying the two-fixed-point count.
-/

namespace Book.ShortOrbit
open Module Submodule
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
  (ρ : G →* Module.End K V) (W : Submodule K V)

def Keeps (g : G) := ∀ x ∈ W, ρ g x ∈ W

theorem keeps_prod {g h : G} (a : Keeps ρ W g) (b : Keeps ρ W h) : Keeps ρ W (g*h) := by
  intro x hx
  rw [map_mul]
  exact a _ (b _ hx)

def stabilizes : Subgroup G where
  carrier := {g | Keeps ρ W g ∧ Keeps ρ W g⁻¹}
  one_mem' := by
    have h : Keeps ρ W 1 := fun x hx => by simpa using hx
    exact ⟨h,by rw [inv_one];exact h⟩
  mul_mem' {g h} a b := ⟨keeps_prod ρ W a.1 b.1,by rw [mul_inv_rev];exact keeps_prod ρ W b.2 a.2⟩
  inv_mem' {g} a := ⟨a.2,by rw [inv_inv];exact a.1⟩

theorem rho_inj (g : G) : Function.Injective (ρ g) := by
  have k (x : V) : ρ (g⁻¹) (ρ g x) = x := by
    change (ρ (g⁻¹) * ρ g) x = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  intro x y e
  exact (k x).symm.trans ((congrArg (ρ (g⁻¹)) e).trans (k y))

def act (g : stabilizes ρ W) (D : Ray W) : Ray W := by
  refine ⟨D.val.map (ρ g.val),?_⟩
  obtain ⟨x,hx,nx,e⟩ := D.property
  have ne : ρ g.val x ≠ 0 :=
    fun a => nx (rho_inj ρ g.val (a.trans (map_zero _).symm))
  exact ⟨ρ g.val x,g.property.1 _ hx,ne,by rw [e,map_span,Set.image_singleton]⟩

theorem act_one (D : Ray W) : act ρ W 1 D = D := by
  apply Subtype.ext
  change D.val.map (ρ 1) = D.val
  rw [map_one]
  exact Submodule.map_id D.val

theorem act_mul (g h : stabilizes ρ W) (D : Ray W) :
    act ρ W (g*h) D = act ρ W g (act ρ W h D) := by
  apply Subtype.ext
  change D.val.map (ρ (g.val*h.val)) = (D.val.map (ρ h.val)).map (ρ g.val)
  rw [map_mul]
  exact Submodule.map_comp (ρ h.val) (ρ g.val) D.val

def action : stabilizes ρ W →* Equiv.Perm (Ray W) where
  toFun g := {
    toFun := act ρ W g
    invFun := act ρ W g⁻¹
    left_inv := fun x => by rw [← act_mul,inv_mul_cancel,act_one]
    right_inv := fun x => by rw [← act_mul,mul_inv_cancel,act_one]
  }
  map_one' := Equiv.ext (act_one ρ W)
  map_mul' g h := Equiv.ext (act_mul ρ W g h)

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K W] [Fintype G]

theorem two_image (tiny : finrank K W ≤ 2) : TwoFixed (action ρ W).range (Ray W) := by
  intro g ne
  obtain ⟨h,r⟩ := g.property
  have move : ∃ D : Ray W, D.val.map (ρ h.val) ≠ D.val := by
    by_contra! e
    apply ne
    apply Subtype.ext
    rw [← r]
    exact Equiv.ext fun x => Subtype.ext (e x)
  have p : (ρ h.val) ^ orderOf h.val = 1 := by
    rw [← map_pow,pow_orderOf_eq_one,map_one]
  obtain ⟨A,B,d,t⟩ := two_rays tiny (ρ h.val) (rho_inj ρ h.val)
    h.property.1 (orderOf_pos _) p move
  refine ⟨A,B,d, fun x => ?_⟩
  change g.val x = x ↔ _
  rw [← r,← t x]
  exact Subtype.ext_iff

end Book.ShortOrbit

/-! ## OrbitCommute -/

/-!
# Commutation on small invariant spaces
-/
namespace Book.ShortOrbit
open Module Submodule
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
  (ρ : G →* Module.End K V) (W : Submodule K V)

def commutingSpace (a b : G) : Submodule K V :=
  LinearMap.ker (ρ a * ρ b - ρ b * ρ a)

theorem mem_commutingSpace (a b : G) (x : V) :
    x ∈ commutingSpace ρ a b ↔ ρ a (ρ b x) = ρ b (ρ a x) := by
  rw [commutingSpace,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

variable [CharZero K] [IsAlgClosed K]

private theorem on_common_rays (a b : G) (pa : a^29=1) (ha : a ∈ stabilizes ρ W)
    (fixed : ∀ D : Ray W, D.val.map (ρ a) = D.val → D.val.map (ρ b) = D.val) :
    W ≤ commutingSpace ρ a b := by
  have p : (ρ a)^29=1 := by rw [← map_pow,pa,map_one]
  refine eigen_ext (ρ a) (by decide : 0 < 29) p W ha.1 _ ?_
  intro y hy t ty
  rw [mem_commutingSpace]
  by_cases ne : y = 0
  · simp [ne]
  let D : Ray W := ⟨K ∙ y,y,hy,ne,rfl⟩
  have f := fixed D ((ray_fixed _ (rho_inj ρ _) ne).mpr ⟨_,ty⟩)
  obtain ⟨z,e⟩ := (ray_fixed _ (rho_inj ρ b) ne).mp f
  rw [ty,e,map_smul,map_smul,ty,e,smul_comm]

variable [FiniteDimensional K W] [Fintype G]

theorem plane_commute (tiny : finrank K W ≤ 2) (a b : G)
    (pa : a^29=1) (pb : b^29=1) (ha : a ∈ stabilizes ρ W) (hb : b ∈ stabilizes ρ W)
    (x : V) (hx : x ∈ W) : ρ a (ρ b x) = ρ b (ρ a x) := by
  classical
  let H := (action ρ W).range
  let _ : Fintype H := Fintype.ofFinite _
  let f : H := (action ρ W).rangeRestrict ⟨a,ha⟩
  let g : H := (action ρ W).rangeRestrict ⟨b,hb⟩
  have fp : f^29=1 := by
    have p : (⟨a,ha⟩:stabilizes ρ W)^29=1 := Subtype.ext pa
    dsimp only [f]
    rw [← map_pow,p,map_one]
  have gp : g^29=1 := by
    have p : (⟨b,hb⟩:stabilizes ρ W)^29=1 := Subtype.ext pb
    dsimp only [g]
    rw [← map_pow,p,map_one]
  by_cases e : f=1
  · symm
    rw [← mem_commutingSpace]
    refine on_common_rays ρ W b a pb hb ?_ hx
    intro D _
    have u : f • D = D := by rw [e,one_smul]
    exact congrArg Subtype.val u
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h : 7 ≤ orderOf f := by rw [orderOf_eq_prime fp e];decide
  rw [← mem_commutingSpace]
  refine on_common_rays ρ W a b pa ha ?_ hx
  intro D hd
  have fD : f • D = D := Subtype.ext hd
  have gD : g • D = D := shares (two_image ρ W tiny) h gp fD
  exact congrArg Subtype.val gD
end Book.ShortOrbit

/-! ## OrbitQuadratic -/

/-!
# Two quadratic rotations

Apply the plane lemma to the span of v and Bv for every eigenvector
v of AB. The space need not be irreducible.
-/

namespace Book.ShortOrbit
open Module Submodule
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
  (ρ : G →* Module.End K V)

private theorem inv_apply (a : G) (x : V) : ρ a⁻¹ (ρ a x) = x := by
  change (ρ a⁻¹ * ρ a) x = x
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

private theorem inverse_eq (a : G) {r : K} (h : ρ a + ρ a⁻¹ = r • 1) (x : V) :
    ρ a⁻¹ x = r • x - ρ a x := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  change (ρ a + ρ a⁻¹) x = _
  rw [h]
  rfl

private theorem preserves (a : G) {r : K} (h : ρ a + ρ a⁻¹ = r • 1)
    (x y : V) (u : ρ a x ∈ span K {x,y}) (v : ρ a y ∈ span K {x,y}) :
    a ∈ stabilizes ρ (span K {x,y}) := by
  let W := span K {x,y}
  have keep : Keeps ρ W a := by
    intro w hw
    obtain ⟨i,j,e⟩ := mem_span_pair.mp hw
    rw [← e,map_add,map_smul,map_smul]
    exact W.add_mem (W.smul_mem _ u) (W.smul_mem _ v)
  refine ⟨keep,?_⟩
  intro w hw
  rw [inverse_eq ρ a h]
  exact W.sub_mem (W.smul_mem _ hw) (keep _ hw)

variable [CharZero K] [IsAlgClosed K] [Fintype G]

theorem quadratic_commute {a b : G} {r s : K} (pa : a^29=1) (pb : b^29=1)
    (ha : ρ a + ρ a⁻¹ = r • 1) (hb : ρ b + ρ b⁻¹ = s • 1) :
    ρ a * ρ b = ρ b * ρ a := by
  have p : (ρ (a*b)) ^ orderOf (a*b) = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
  suffices h : ⊤ ≤ commutingSpace ρ a b by
    exact LinearMap.ext fun x => (mem_commutingSpace ρ a b x).mp (h (mem_top))
  refine eigen_ext _ (orderOf_pos _) p ⊤ (fun _ _ => mem_top) _ ?_
  intro x _ t e
  by_cases nx : x = 0
  · rw [nx];exact zero_mem _
  have nt : t ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact nx (rho_inj ρ (a*b) (e.trans (map_zero _).symm))
  rw [map_mul] at e
  change ρ a (ρ b x) = t • x at e
  let W := span K {x,ρ b x}
  let _ : FiniteDimensional K W := Module.Finite.span_of_finite K ((Set.finite_singleton (ρ b x)).insert x)
  have xx : x ∈ W := subset_span (by simp)
  have yy : ρ b x ∈ W := subset_span (by simp)
  have tx : ρ a⁻¹ x = t⁻¹ • ρ b x := by
    have u := congrArg (ρ a⁻¹) e
    rw [inv_apply,map_smul] at u
    rw [u, inv_smul_smul₀ nt]
  have av : ρ a x ∈ W := by
    rw [inverse_eq ρ a ha] at tx
    rw [show ρ a x = r • x - t⁻¹ • ρ b x by rw [← tx,sub_sub_cancel]]
    exact W.sub_mem (W.smul_mem _ xx) (W.smul_mem _ yy)
  have bv : ρ b (ρ b x) ∈ W := by
    have u := inverse_eq ρ b hb (ρ b x)
    rw [inv_apply] at u
    rw [show ρ b (ρ b x) = s • ρ b x - x by exact (congrArg (fun v => s • ρ b x - v) u).trans (sub_sub_cancel _ _) |>.symm]
    exact W.sub_mem (W.smul_mem _ yy) xx
  have ca := preserves ρ a ha x (ρ b x) av (by rw [e];exact W.smul_mem _ xx)
  have cb := preserves ρ b hb x (ρ b x) yy bv
  exact (mem_commutingSpace ρ a b x).mpr
    (plane_commute ρ W (generated_by_pair _ _) a b pa pb ca cb x xx)
end Book.ShortOrbit

/-! ## ShortOrbit -/

/-!
# Abelian normal subgroups from a quadratic relation

If one element of order 29 and its inverse have scalar sum in a
faithful representation over an algebraically closed field of
characteristic zero, its normal closure is nontrivial abelian.
-/
namespace Book.ShortOrbit
open Group
variable {K G : Type} [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Fintype G]

theorem scalar_normal {V : Type} [AddCommGroup V] [Module K V] (h : G) (s : K)
    (o : orderOf h = 29) (ρ : G →* Module.End K V) (faith : Function.Injective ρ)
    (e : ρ h + ρ h⁻¹ = s • 1) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ x y : A, x*y=y*x := by
  have ne : h ≠ 1 := by intro q; rw [q,orderOf_one] at o; contradiction
  have p : h^29=1 := o ▸ pow_orderOf_eq_one h
  have conjugate (g : G) (hg : g ∈ conjugatesOfSet {h}) :
      g^29=1 ∧ ρ g + ρ g⁻¹ = s • 1 := by
    obtain ⟨w,hw,c⟩ := mem_conjugatesOfSet_iff.mp hg
    rw [Set.mem_singleton_iff.mp hw] at c
    obtain ⟨u,rfl⟩ := isConj_iff.mp c
    constructor
    · rw [conj_pow,p,mul_one,mul_inv_cancel]
    rw [conj_inv,map_mul,map_mul,map_mul,map_mul,← add_mul,← mul_add,e,
      mul_smul_comm,mul_one,smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]
  have pairs : (conjugatesOfSet {h}).Pairwise Commute := by
    intro x hx y hy _
    obtain ⟨px,ex⟩ := conjugate x hx
    obtain ⟨py,ey⟩ := conjugate y hy
    apply faith
    rw [map_mul,map_mul]
    exact quadratic_commute ρ px py ex ey
  have : IsMulCommutative (Subgroup.normalClosure {h}) := Subgroup.isMulCommutative_closure pairs
  refine ⟨Subgroup.normalClosure {h},inferInstance,?_,fun x y => Subtype.ext (setLike_mul_comm x.property y.property)⟩
  exact fun eq => ne ((Subgroup.normalClosure_eq_bot_iff.mp eq) (Set.mem_singleton _))

theorem abelian_normal {d : ℕ} (h : G) (z : K) (o : orderOf h = 29)
    (_hz : z^29 = 1) (_nz : z ≠ 1) (ρ : G →* Matrix (Fin d) (Fin d) K)
    (faith : Function.Injective ρ)
    (e : ρ h + ρ h⁻¹ = (z+z⁻¹) • (1 : Matrix (Fin d) (Fin d) K)) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ x y : A, x*y=y*x := by
  let t : Matrix (Fin d) (Fin d) K ≃ₐ[K] Module.End K (Fin d → K) := Matrix.toLinAlgEquiv'
  let π := t.toAlgHom.toMonoidHom.comp ρ
  refine scalar_normal h (z+z⁻¹) o π (t.injective.comp faith) ?_
  change t (ρ h) + t (ρ h⁻¹) = _
  rw [← map_add,e,map_smul,map_one]

end Book.ShortOrbit
