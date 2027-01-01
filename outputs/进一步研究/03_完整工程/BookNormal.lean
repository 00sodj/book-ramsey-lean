import BookRamsey
import BookAutomorphisms
import Mathlib.Data.Fintype.Pi
import BookCentralizer
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Solvable

/-! ## OrbitLimit -/

/-!
# Fixed-point bounds for groups with equal-size orbits

For an abelian group, two elements which agree at a point agree on
its orbit. Consequently any k representatives out of uniformly sized
orbits distinguish the elements whenever kd exceeds the fixed point bound.
-/

namespace Book.OrbitLimit
open Finset MulAction
variable {G X : Type} [Group G] [MulAction G X]

theorem same [Finite X] (A : Subgroup G) (normal : A.Normal)
    (trans : ∀ x y : X, ∃ g : G, g • x = y) (x y : X) :
    Nat.card (orbit A x) = Nat.card (orbit A y) := by
  have le (a b : X) : Nat.card (orbit A a) ≤ Nat.card (orbit A b) := by
    obtain ⟨g,rfl⟩ := trans a b
    have maps (u : orbit A a) : g • u.val ∈ orbit A (g • a) := by
      obtain ⟨h,w⟩ := u.property
      refine ⟨⟨g*h.val*g⁻¹,normal.conj_mem _ h.property g⟩,?_⟩
      change (g*h.val*g⁻¹) • (g • a) = g • u.val
      rw [mul_smul,inv_smul_smul,mul_smul]
      exact congrArg (g • ·) w
    let f (u : orbit A a) : orbit A (g • a) := ⟨_,maps u⟩
    exact Nat.card_le_card_of_injective f fun _ _ h =>
      Subtype.ext ((MulAction.injective g) (congrArg Subtype.val h))
  exact le_antisymm (le x y) (le y x)

variable [Fintype G] [Fintype X] {d b k : ℕ}

omit [Fintype G] in
theorem degree (H : ∀ x : X, Nat.card (orbit G x) = d) :
    Fintype.card X = Nat.card (orbitRel.Quotient G X) * d := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  have c (i : orbitRel.Quotient G X) : Fintype.card (orbit G i.out) = d := by
    rw [← Nat.card_eq_fintype_card,H]
  rw [Fintype.card_congr (selfEquivSigmaOrbits G X),Fintype.card_sigma,
    Nat.card_eq_fintype_card]
  simp [c]

theorem average (H : ∀ x : X, Nat.card (orbit G x) = d)
    (bound : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ b)
    (r : ℕ) (full : Fintype.card X = r*d) (pos : 0 < d) :
    r * Fintype.card G ≤ Fintype.card X + b * Fintype.card G := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  have count : Fintype.card (orbitRel.Quotient G X) = r := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right pos ((degree H).symm.trans full)
  rw [← count,← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  calc
    _ ≤ ∑ g : G, ((if g=1 then Fintype.card X else 0) + b) := by
      refine sum_le_sum fun g _ => ?_
      by_cases e : g = 1
      · rw [ite_eq_left e]
        exact le_add_right (Fintype.card_le_of_injective _ Subtype.val_injective)
      rw [ite_eq_right e,zero_add,← Nat.card_eq_fintype_card]
      exact bound g e
    _ = _ := by simp [sum_add_distrib,mul_comm]

theorem distinguish (H : ∀ x : X, Nat.card (orbit G x) = d)
    (ab : ∀ g h : G, g*h=h*g)
    (bound : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ b)
    (enough : b < k*d) (room : k*d ≤ Fintype.card X) :
    Fintype.card G ≤ d^k := by
  classical
  let I := orbitRel.Quotient G X
  let _ := Fintype.ofFinite I
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at enough)
  have count : k ≤ Nat.card I := by
    rw [degree H] at room
    exact Nat.le_of_mul_le_mul_right room pos
  let f : Fin k ↪ I := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card]; exact count))
  let x (i : Fin k) := (f i).out
  let e (i : Fin k) : orbit G (x i) ≃ Fin d := Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card,H])
  let code (g : G) (i : Fin k) := e i ⟨g • x i,g,rfl⟩
  have inj : Function.Injective code := by
    intro a c eq
    have atx (i : Fin k) : a • x i = c • x i :=
      congrArg Subtype.val ((e i).injective (congrFun eq i))
    by_contra ne
    have short := bound (c⁻¹*a) (by simpa [inv_mul_eq_one] using Ne.symm ne)
    let point (z : Fin k × Fin d) : X := ((e z.1).symm z.2).val
    have tag (i : Fin k) (t : Fin d) :
        (Quotient.mk'' (point (i,t)) : I) = f i := by
      apply orbitRel.Quotient.mem_orbit.mp
      rw [orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq']
      exact ((e i).symm t).property
    have separate : Function.Injective point := by
      rintro ⟨i,t⟩ ⟨j,u⟩ h
      have q : i = j := f.injective (by rw [← tag i t,h,tag])
      subst j
      exact Prod.ext rfl ((e i).symm.injective (Subtype.ext h))
    have fix (z : Fin k × Fin d) : point z ∈ fixedBy X (c⁻¹*a) := by
      obtain ⟨g,w⟩ := ((e z.1).symm z.2).property
      change (c⁻¹*a) • point z = point z
      change g • x z.1 = point z at w
      rw [← w,← mul_smul,ab _ g,mul_smul,mul_smul,atx,inv_smul_smul]
    let val (z : Fin k × Fin d) : fixedBy X (c⁻¹*a) := ⟨_,fix z⟩
    have l := Nat.card_le_card_of_injective val
      (fun _ _ h => separate (congrArg Subtype.val h))
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at l
    exact (not_le_of_gt enough) (l.trans short)
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective code inj

end Book.OrbitLimit

/-! ## KNormal261 -/

/-!
# No abelian normal subgroup in a transitive conference action of degree 261

This section applies to any transitive subgroup of the automorphism group.
We count all fixed points in a small orbit action, and bound the size
of a group acting on larger orbits by recording ten images.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle

variable {X : Type} {S : X → X → ℤ} {G : Subgroup (Perm X)}

structure Acts (S : X → X → ℤ) (G : Subgroup (Perm X)) : Prop where
  trans : ∀ x y : X, ∃ g : G, g • x = y
  keep : ∀ g : G, preserves S g.val

variable [Fintype X]

theorem Acts.divides (a : Acts S G) (x : X) : Fintype.card X ∣ Nat.card G := by
  classical
  have v : MulAction.orbit G x = Set.univ :=
    Set.eq_univ_iff_forall.mpr (fun y => a.trans x y)
  have t := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [v,Fintype.card_setUniv] at t
  rw [Nat.card_eq_fintype_card,← t]
  exact dvd_mul_right _ _

theorem Acts.once (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) : ¬29*29 ∣ Nat.card G := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have v : MulAction.orbit G x = Set.univ :=
    Set.eq_univ_iff_forall.mpr (fun y => a.trans x y)
  have t := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [v,Fintype.card_setUniv,size] at t
  intro h
  rw [Nat.card_eq_fintype_card,← t,show 261=29*9 by decide,mul_assoc] at h
  have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 29) h
  have q := ((by decide : Nat.Prime 29).dvd_mul.mp d).resolve_left (by decide)
  obtain ⟨g,o⟩ := exists_prime_orderOf_dvd_card 29 q
  have og : orderOf g.val.val = 29 := by simpa using o
  exact free (r := 9) s (a.keep g.val) og size (by decide) x g.property

private theorem orbit_prime (A : Subgroup G) (ab : ∀ x y : A, x*y=y*x)
    {d : ℕ} (same : ∀ x : X, Nat.card (MulAction.orbit A x) = d)
    {p : ℕ} (prime : p.Prime) (div : p ∣ Nat.card A) : p ∣ d := by
  classical
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨g,o⟩ := exists_prime_orderOf_dvd_card' p div
  have og : orderOf g.val.val = p := by simpa using o
  obtain ⟨x,m⟩ : ∃ x : X, g • x ≠ x := by
    by_contra! h
    have e : g = 1 := Subtype.ext (Subtype.ext (Perm.ext h))
    rw [e,orderOf_one] at o
    exact prime.ne_one o.symm
  let T := (MulAction.orbit A x).toFinset
  have card : T.card = d := by
    rw [show T = (MulAction.orbit A x).toFinset from rfl,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,same]
  rw [← card]
  apply subset_dvd g.val.val (by rw [← og,pow_orderOf_eq_one])
  · intro y
    simp only [T,Set.mem_toFinset]
    change g • y ∈ MulAction.orbit A x ↔ y ∈ MulAction.orbit A x
    rw [← MulAction.orbit_eq_iff,MulAction.orbit_smul,MulAction.orbit_eq_iff]
  intro y hy e
  have mem : y ∈ MulAction.orbit A x := Set.mem_toFinset.mp hy
  obtain ⟨k,rfl⟩ := mem
  change g • (k • x) = k • x at e
  rw [← mul_smul,ab,mul_smul] at e
  exact m (MulAction.injective k e)

private theorem order_prime {p : ℕ} (prime : p.Prime) (h : p ∣ 261) : p=3 ∨ p=29 := by
  rw [show 261=3*3*29 by decide] at h
  rcases prime.dvd_mul.mp h with e|e
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp
      ((prime.dvd_mul.mp e).elim id id))
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp e)

private theorem small_prime (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) (A : Subgroup G) (norm : A.Normal) (ab : ∀ x y : A, x*y=y*x)
    {p : ℕ} (prime : p.Prime) (div : p ∣ Nat.card A) : p = 3 := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let d := Nat.card (MulAction.orbit A x)
  have all (y) : Nat.card (MulAction.orbit A y) = d :=
    OrbitLimit.same A norm a.trans y x
  have dsize : d ∣ 261 := by
    rw [← size, OrbitLimit.degree all]
    exact dvd_mul_left _ _
  have either {q : ℕ} (pr : q.Prime) (dv : q ∣ Nat.card A) : q=3 ∨ q=29 :=
    order_prime pr (dvd_trans (orbit_prime A ab all pr dv) dsize)
  rcases either prime div with e|rfl
  · exact e
  obtain ⟨h,o⟩ := exists_prime_orderOf_dvd_card' 29 div
  have unique {q : ℕ} (pr : q.Prime) (dv : q ∣ Nat.card A) : q=29 := by
    rcases either pr dv with rfl|e
    · obtain ⟨g,w⟩ := exists_prime_orderOf_dvd_card' 3 dv
      have c : Commute g.val.val h.val.val := congrArg (fun z : A => z.val.val) (ab g h)
      exact (no_commuting_3_29 size s (a.keep g.val) (a.keep h.val)
        (by simpa using w) (by simpa using o) c).elim
    exact e
  have one : Nat.card A = 29 := by
    have pw := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos.ne' : Nat.card A ≠ 0) unique
    have n2 : ¬29*29 ∣ Nat.card A :=
      fun t => a.once size s (dvd_trans t (Subgroup.card_subgroup_dvd_card A))
    generalize (Nat.card A).primeFactorsList.length = k at pw
    cases k with
    | zero => rw [pw,pow_zero] at div; contradiction
    | succ k =>
      cases k with
      | zero => exact pw
      | succ k =>
        apply False.elim
        apply n2
        rw [pw,← pow_two]
        exact pow_dvd_pow _ (by omega)
  have d3 : 3 ∣ Nat.card (Subgroup.normalizer (A : Set G)) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr norm,Subgroup.card_top]
    exact dvd_trans (by rw [size]; decide) (a.divides x)
  obtain ⟨u,v,t,b,c⟩ := normalizer_pair (p := 3) A one (by decide) (by decide) d3
  exact (no_commuting_3_29 size s (a.keep u) (a.keep v) (by simpa using t)
    (by simpa using b) (congrArg Subtype.val c.eq)).elim

private theorem few_fixed (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) (A : Subgroup G) (norm : A.Normal) (ab : ∀ x y : A, x*y=y*x)
    (g : A) (ng : g ≠ 1) : Nat.card (MulAction.fixedBy X g) ≤ 86 := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd
    (show orderOf g ≠ 1 from mt orderOf_eq_one_iff.mp ng)
  have eq := small_prime size s a A norm ab pr (dvd_trans d (orderOf_dvd_natCard g))
  subst p
  let h := g^(orderOf g / 3)
  have oh : orderOf h = 3 := orderOf_pow_orderOf_div (orderOf_pos g).ne' d
  have ord : orderOf h.val.val = 3 := by simpa using oh
  let F := (MulAction.fixedBy X g).toFinset
  have hf (i : X) (hi : i ∈ F) : h.val.val i = i := by
    have u : g • i = i := MulAction.mem_fixedBy.mp (Set.mem_toFinset.mp hi)
    have t (m : ℕ) : (g^m) • i = i := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,mul_smul,u,ih]
    exact t _
  have u := fixed_strict s (by rw [size]; exact Nat.odd_iff.mpr (by decide))
    (a.keep h.val) ord F hf
  rw [size,show F = (MulAction.fixedBy X g).toFinset from rfl,Set.toFinset_card,
    ← Nat.card_eq_fintype_card] at u
  omega

private theorem upper (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) (A : Subgroup G) (norm : A.Normal) (ab : ∀ x y : A, x*y=y*x)
    (non : 1 < Nat.card A) : Nat.card A ≤ 9^10 := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let d := Nat.card (MulAction.orbit A x)
  have all (y) : Nat.card (MulAction.orbit A y) = d :=
    OrbitLimit.same A norm a.trans y x
  have dsize : d ∣ 261 := by
    rw [← size,OrbitLimit.degree all]
    exact dvd_mul_left _ _
  have da : d ∣ Nat.card A := by
    rw [← all x,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group A x]
    exact dvd_mul_right _ _
  have u : ¬29 ∣ d := by
    intro dv
    have bad := small_prime size s a A norm ab (by decide : Nat.Prime 29) (dvd_trans dv da)
    contradiction
  obtain ⟨p,pr,t⟩ := Nat.exists_prime_and_dvd non.ne'
  have dp := orbit_prime A ab all pr t
  rw [small_prime size s a A norm ab pr t] at dp
  have nine : d ∣ 9 := by
    rw [show 261=29*9 by decide] at dsize
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 29)).mpr u).symm.dvd_of_dvd_mul_left dsize
  have cases : d=3 ∨ d=9 := by
    obtain ⟨k,h,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3) (m := 2)).mp nine
    interval_cases k <;> norm_num at e <;> omega
  rw [Nat.card_eq_fintype_card]
  rcases cases with e|e
  · have h := OrbitLimit.average all (few_fixed size s a A norm ab) 87
      (by rw [e]; exact size) (by omega)
    rw [size] at h
    omega
  have h := OrbitLimit.distinguish (k := 10) all ab (few_fixed size s a A norm ab)
    (by omega) (by omega)
  rwa [e] at h

private theorem conjugation_count (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) (A : Subgroup G) (norm : A.Normal) (ab : ∀ x y : A, x*y=y*x) :
    29 ∣ Nat.card A - 1 := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨g,o⟩ := exists_prime_orderOf_dvd_card' (G := G) 29
    (dvd_trans (by rw [size]; decide) (a.divides x))
  let c : Perm G := (MulAut.conj g).toEquiv
  have pc (k : ℕ) (y : G) : (c^k) y = g^k * y * (g^k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply,ih,pow_succ',mul_inv_rev]
      change g * (g ^ k * y * (g ^ k)⁻¹) * g⁻¹ = _
      simp only [mul_assoc]
  have pow : c^29 = 1 := by
    ext y
    rw [pc,← o,pow_orderOf_eq_one]
    simp
  let T := (A : Set G).toFinset.erase 1
  have st (y : G) : c y ∈ T ↔ y ∈ T := by
    have m : g ∈ Subgroup.normalizer (A : Set G) := by
      rw [Subgroup.normalizer_eq_top_iff.mpr norm]
      exact Subgroup.mem_top _
    have r : c y ∈ A ↔ y ∈ A := (Subgroup.mem_normalizer_iff.mp m y).symm
    have n : c y ≠ 1 ↔ y ≠ 1 := by simp [c]
    simp only [T,mem_erase,Set.mem_toFinset,SetLike.mem_coe,n,r]
  have count : T.card = Nat.card A-1 := by
    unfold T
    rw [card_erase_of_mem (by simp),Set.toFinset_card,← Nat.card_eq_fintype_card]
    rfl
  rw [← count]
  apply subset_dvd c pow T st
  intro y hy e
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  have my : y ∈ A := Set.mem_toFinset.mp mem
  have com : Commute g y := mul_inv_eq_iff_eq_mul.mp (show g*y*g⁻¹=y from e)
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ne)
  have eq := small_prime size s a A norm ab pr (dvd_trans d (A.orderOf_dvd_natCard my))
  subst p
  let h := y^(orderOf y / 3)
  have oh : orderOf h = 3 := orderOf_pow_orderOf_div (orderOf_pos y).ne' d
  exact no_commuting_3_29 size s (a.keep h) (a.keep g)
    (by simpa using oh) (by simpa using o) (congrArg Subtype.val (com.pow_right _).symm.eq)

theorem no_abelian_normal (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) (A : Subgroup G) (norm : A.Normal) (ab : ∀ x y : A, x*y=y*x) :
    A = ⊥ := by
  classical
  by_contra h
  have big := A.one_lt_card_iff_ne_bot.mpr h
  have low := conjugation_count size s a A norm ab
  have high := upper size s a A norm ab big
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos.ne' : Nat.card A ≠ 0)
    (small_prime size s a A norm ab)
  generalize (Nat.card A).primeFactorsList.length = k at eq
  rw [eq] at big low high
  have h20 : k < 21 := by
    by_contra! h21
    have b := Nat.pow_le_pow_right (by decide : 0 < 3) h21
    omega
  have result : ∀ j : Fin 21, 3^j.val ≤ 1 ∨ ¬29 ∣ 3^j.val-1 := by decide
  exact ((result ⟨k,h20⟩).resolve_left big.not_ge) low

end Book.ConfPrime

/-! ## KSolvable261 -/

/-!
# The ordinary K₂,₆₆ endpoint under a solvable transitive group
-/

namespace Book
open Equiv PrimeCycle
variable {X : Type} [Fintype X] {G : Subgroup (Perm X)}

theorem ConfPrime.not_solvable {S : X → X → ℤ} (size : Fintype.card X = 261)
    (s : Conference S) (a : Acts S G) : ¬Group.IsSolvable G := by
  classical
  rintro ⟨⟨n,h⟩⟩
  have down (k : ℕ) (w : Subgroup.derivedSeries G k = ⊥) :
      (⊤ : Subgroup G) = ⊥ := by
    induction k with
    | zero => exact w
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer] at w
      apply ih
      apply no_abelian_normal size s a _ (Subgroup.derivedSeries_normal G k)
      intro x y
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (w y.property) x.val x.property)
  have card := congrArg (fun A : Subgroup G => Nat.card A) (down n h)
  simp only [Subgroup.card_top,Subgroup.card_bot] at card
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have d := a.divides x
  rw [size,card] at d
  contradiction

theorem KTwo.solvable_66 {c : X → X → Bool} (size : Fintype.card X = 261)
    (sym : ∀ i j, c i j = c j i) (sol : Group.IsSolvable G)
    (trans : ∀ x y : X, ∃ g : G, g • x = y)
    (inv : ∀ g : G, ∀ i j, i ≠ j → c (g • i) (g • j) = c i j) :
    KTwo.Contains c false 66 ∨ KTwo.Contains c true 66 := by
  by_contra! b
  obtain ⟨S,s,rep⟩ := KTwo.realizing (n := 66) size (by decide) sym b.1 b.2
  have act : ConfPrime.Acts S G := by
    refine ⟨trans,?_⟩
    intro g i j
    by_cases e : i=j
    · subst j
      rw [s.diag,s.diag]
    rw [rep _ _ (g.val.injective.ne e),rep i j e]
    exact congrArg val (inv g i j e)
  exact ConfPrime.not_solvable size s act sol

end Book
