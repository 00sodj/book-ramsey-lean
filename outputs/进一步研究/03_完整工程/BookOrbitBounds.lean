import BookRamsey
import BookAutomorphisms

/-! ## ConfPrimeClass -/

/-!
# Finding a semiregular prime-order motion by fixed point counting

For a transitive action on v vertices and pᵃ dividing v there exists
an order-p element whose number of fixed vertices is divisible by pᵃ.
The count of p-th roots of one comes from the rotation used in the
proof of Cauchy's theorem in Mathlib.GroupTheory.Perm.Cycle.Type.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {p : ℕ} [hp : Fact p.Prime]

section Roots
open Equiv.Perm

theorem roots_dvd {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (d : p ∣ Fintype.card G) : p ∣ (univ.filter (fun g : G => g^p = 1)).card := by
  classical
  let T := univ.filter (fun g : G => g^p = 1)
  let r := fun v : vectorsProdEqOne G p => VectorsProdEqOne.rotate v 1
  have rot (k : ℕ) (v) : r^[k] v = VectorsProdEqOne.rotate v k := by
    induction k with
    | zero => exact (VectorsProdEqOne.rotate_zero v).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      exact VectorsProdEqOne.rotate_rotate _ _ _
  have fixed : r^[p^1] = id := by
    funext v
    rw [pow_one,rot,VectorsProdEqOne.rotate_length]
    rfl
  have dv : p ∣ Fintype.card (vectorsProdEqOne G p) := by
    rw [VectorsProdEqOne.card]
    exact dvd_pow d (by have := hp.out.one_lt; omega)
  have df := Nat.modEq_zero_iff_dvd.mp
    ((card_fixedPoints_modEq fixed).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  let f (a : ↥T) : Function.fixedPoints r :=
    ⟨⟨List.Vector.replicate p a.val, (List.prod_replicate p a.val).trans
      (mem_filter.mp a.property).2⟩,
      Subtype.ext (Subtype.ext (List.rotate_replicate _ _ _))⟩
  have inj : Function.Injective f := by
    intro a b h
    have w : List.replicate p a.val = List.replicate p b.val :=
      congrArg (fun u : Function.fixedPoints r => u.val.val.val) h
    have u : a.val ∈ List.replicate p b.val := by
      rw [← w]
      exact List.mem_replicate.mpr ⟨hp.out.ne_zero,rfl⟩
    exact Subtype.ext (List.mem_replicate.mp u).2
  have sur : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨a,ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp
      (Subtype.ext_iff.mp (Subtype.ext_iff.mp (show r v = v from hv)))
    rw [v.1.2] at ha
    have pow : a^p=1 := by
      rw [← List.prod_replicate,← ha]
      exact v.2
    refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,pow⟩⟩,?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.ext ha.symm))
  have c := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Fintype.card_coe] at c
  exact c.symm ▸ df

end Roots

variable {X : Type} [Fintype X] {S : X → X → ℤ}

private theorem incidence [DecidableEq X] (tr : homogeneous S)
    (A : Finset (autos S)) (d : ℕ) (same : ∀ a ∈ A, (a.val.supportᶜ).card = d)
    (stable : ∀ k a : autos S, a ∈ A → k * a * k⁻¹ ∈ A) (x : X) :
    Fintype.card X ∣ A.card * d := by
  classical
  let hit (i : X) (a : autos S) := if a.val i = i then 1 else 0
  have equal (y : X) : ∑ a ∈ A, hit y a = ∑ a ∈ A, hit x a := by
    obtain ⟨g,b,w⟩ := tr y x
    let k : autos S := ⟨g,b⟩
    apply sum_bij' (fun a _ => k*a*k⁻¹) (fun a _ => k⁻¹*a*k)
    · exact fun a ha => stable _ _ ha
    · intro a ha
      simpa using stable k⁻¹ _ ha
    · intro a _
      simp [mul_assoc]
    · intro a _
      simp [mul_assoc]
    intro a _
    change (if a.val y = y then 1 else 0) =
      (if (g*a.val*g⁻¹) x = x then 1 else 0)
    subst x
    simp
  have count (a : autos S) (ha : a ∈ A) : ∑ i, hit i a = d := by
    rw [← same a ha]
    have eq : univ.filter (fun i => a.val i = i) = a.val.supportᶜ := by
      ext i
      simp [Perm.mem_support]
    simp [hit,eq]
  have t : A.card * d = Fintype.card X * ∑ a ∈ A, hit x a := by
    calc
      _ = ∑ a ∈ A, ∑ i, hit i a := by rw [sum_congr rfl count]; simp
      _ = _ := by rw [sum_comm]; simp [equal]
  exact ⟨_,t⟩

/-- If pᵏ divides the degree then some p-element fixes a multiple of pᵏ
vertices. The cardinal of the identity alone is nonzero modulo p. -/
theorem periodic_fixed [DecidableEq X] (tr : homogeneous S)
    (dp : p ∣ Fintype.card X) {k : ℕ} (dv : p^k ∣ Fintype.card X) (x : X) :
    ∃ g : Perm X, preserves S g ∧ orderOf g = p ∧ p^k ∣ (g.supportᶜ).card := by
  classical
  have d := dvd_trans dp (divides_of_transitive tr x)
  rw [Nat.card_eq_fintype_card] at d
  let U := univ.filter (fun g : autos S => g^p = 1)
  let A := U.erase 1
  have du : p ∣ U.card := roots_dvd d
  have na : ¬ p ∣ A.card := by
    intro ha
    have w : U.card = A.card + 1 := (card_erase_add_one (show 1 ∈ U by simp [U])).symm
    rw [w] at du
    exact hp.out.not_dvd_one ((Nat.dvd_add_right ha).mp du)
  let f (g : autos S) := (g.val.supportᶜ).card
  obtain ⟨m,hm,bad⟩ : ∃ m ∈ A.image f, ¬p ∣ (A.filter (fun g => f g = m)).card := by
    by_contra! h
    apply na
    rw [card_eq_sum_card_image f]
    exact dvd_sum h
  let B := A.filter (fun g => f g = m)
  have closed (a b : autos S) (hb : b ∈ B) : a*b*a⁻¹ ∈ B := by
    obtain ⟨h,e⟩ := mem_filter.mp hb
    obtain ⟨n,q⟩ := mem_erase.mp h
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,?_⟩,?_⟩
    · intro eq
      have u : a⁻¹ * (a*b*a⁻¹) * a = a⁻¹ * 1 * a := by rw [eq]
      exact n (by simpa [mul_assoc] using u)
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [conj_pow,(mem_filter.mp q).2]
      simp
    · change ((a.val * b.val * a.val⁻¹).supportᶜ).card = m
      rw [card_compl,Perm.card_support_conj]
      simpa only [f,card_compl] using e
  have prod := incidence tr B m (fun _ ha => (mem_filter.mp ha).2) closed x
  have cop : Nat.Coprime (p^k) B.card :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr bad).pow_left k
  have dm : p^k ∣ m := cop.dvd_of_dvd_mul_left (dvd_trans dv prod)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  obtain ⟨n,h⟩ := mem_erase.mp ha
  have o : orderOf a = p := orderOf_eq_prime (mem_filter.mp h).2 n
  exact ⟨a.val,a.property,by simpa using o,dm⟩

theorem free_motion (s : Conference S) (tr : homogeneous S) {k : ℕ}
    (dp : p ∣ Fintype.card X) (dv : p^k ∣ Fintype.card X)
    (small : Fintype.card X < p * p^k) (x : X) :
    ∃ g : Perm X, preserves S g ∧ orderOf g = p ∧ ∀ y, g y ≠ y := by
  classical
  obtain ⟨g,a,o,b⟩ := periodic_fixed tr dp dv x
  have non : g ≠ 1 := by
    intro h
    rw [h,orderOf_one] at o
    exact hp.out.ne_one o.symm
  obtain ⟨y,m⟩ : ∃ y, g y ≠ y := by
    by_contra! h
    exact non (Perm.ext h)
  have u := fixed_bound s a o m g.supportᶜ (fun i hi => by simpa [Perm.mem_support] using hi)
  have z := Nat.eq_zero_of_dvd_of_lt b
    (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt u small))
  refine ⟨g,a,o,?_⟩
  intro i e
  have hi : i ∈ g.supportᶜ := by simp [Perm.mem_support,e]
  exact (card_pos.mpr ⟨i,hi⟩).ne' z

end Book.ConfPrime

/-! ## KTransitivePower -/

/-!
# Orders having a large prime-power divisor

The semiregular element found by counting allows the determinant
obstruction to extend from v < p² to v < p^(k+1) when p^k divides v.
-/

namespace Book
namespace ConfPrime
open PrimeCycle

theorem free_order_square {X K : Type} [Fintype X] [Field K]
    {S : X → X → ℤ} {g : Equiv.Perm X} {p r : ℕ} [hp : Fact p.Prime] {z : K}
    (s : Conference S) (t : preserves S g) (o : orderOf g = p)
    (size : Fintype.card X = r*p) (f : ∀ x, g x ≠ x) (odd : Odd r)
    (hz : z ^ p = 1) (nz : z ≠ 1) : IsSquare (Fintype.card X : K) := by
  obtain ⟨x,h⟩ := free_power_square s t o size f hz nz
  obtain ⟨u,e⟩ := odd
  by_cases b : (Fintype.card X : K) = 0
  · rw [b]
    exact ⟨0,by simp⟩
  refine ⟨x / (Fintype.card X : K)^u,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (pow_ne_zero _ b) (pow_ne_zero _ b)),
    ← h,e,pow_succ,two_mul,pow_add]
  ring

theorem power_intransitive {X K : Type} [Fintype X] [Field K]
    {S : X → X → ℤ} {p r k : ℕ} [hp : Fact p.Prime] {z : K}
    (s : Conference S) (size : Fintype.card X = r*p)
    (dv : p^k ∣ Fintype.card X) (small : Fintype.card X < p * p^k)
    (odd : Odd r) (hz : z ^ p = 1) (nz : z ≠ 1)
    (ns : ¬IsSquare (Fintype.card X : K)) : ¬homogeneous S := by
  intro tr
  have pos : 0 < Fintype.card X := by rw [size]; exact Nat.mul_pos odd.pos hp.out.pos
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨g,t,o,f⟩ := free_motion s tr (by rw [size]; exact dvd_mul_left _ _) dv small a
  exact ns (free_order_square s t o size f odd hz nz)

theorem order245 {X : Type} [Fintype X] {S : X → X → ℤ}
    (size : Fintype.card X = 245) (s : Conference S) : ¬ homogeneous S := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 43) := ⟨by decide⟩
  apply power_intransitive (p := 7) (r := 35) (k := 2) (z := (4 : ZMod 43))
    s size (by rw [size]; decide) (by rw [size]; decide)
    (Nat.odd_iff.mpr (by decide)) (by decide) (by decide)
  rw [size]
  exact nonsquare (m := 21) (by decide) (by decide) (by decide)

end ConfPrime

theorem KTwo.transitive_62 : KTwo.TransitiveForces 245 62 := by
  intro X _ c size
  apply KTwo.forced_of_asymmetry (n := 62) size (by decide)
  exact fun _ => ConfPrime.order245 size

end Book

/-! ## KCayleyObstruction -/

/-!
# Translation-invariant K₂,ₙ colourings over arbitrary finite groups

The order 261 has no large prime-power obstruction of the preceding type.
The presence of a fixed-point-free motion of order 3 still suffices.
-/

namespace Book
open PrimeCycle

theorem ConfPrime.order261 {X : Type} [Fintype X] {S : X → X → ℤ}
    {g : Equiv.Perm X} (size : Fintype.card X = 261) (s : Conference S)
    (a : preserves S g) (o : orderOf g = 3) : ∃ x, g x = x := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  by_contra! f
  have w := free_order_square (z := (7 : ZMod 19)) (r := 87) s a o size
    f (Nat.odd_iff.mpr (by decide)) (by decide) (by decide)
  rw [size] at w
  exact nonsquare (m := 9) (by decide) (by decide) (by decide) w

/-- Every point stabilizer is divisible by three if a transitive
conference graph on 261 vertices exists. -/
theorem ConfPrime.stabilizer261 {X : Type} [Fintype X] {S : X → X → ℤ}
    (size : Fintype.card X = 261) (s : Conference S)
    (tr : homogeneous S) (x : X) : 3 ∣ Nat.card (PrimeCycle.stabilizer S x) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g,a,o,_⟩ := periodic_fixed (p := 3) (k := 2) tr
    (by rw [size]; decide) (by rw [size]; decide) x
  obtain ⟨y,h⟩ := order261 size s a o
  obtain ⟨k,b,rfl⟩ := tr y x
  let c : PrimeCycle.stabilizer S (k y) :=
    ⟨k*g*k⁻¹,(b.mul a).mul b.inv,by simp [h]⟩
  have ord : orderOf c = 3 := by
    have eq : SemiconjBy k g (k*g*k⁻¹) := by simp [SemiconjBy,mul_assoc]
    have w : orderOf c.val = 3 := eq.orderOf_eq.symm.trans o
    simpa using w
  have d := orderOf_dvd_natCard c
  rw [ord] at d
  exact d

namespace KTwo

def GroupForces (N n : ℕ) : Prop :=
  ∀ {G : Type} [Group G] [Fintype G] {c : G → G → Bool}, Fintype.card G = N →
    (∀ i j, c i j = c j i) → (∀ g i j, i ≠ j → c (g*i) (g*j) = c i j) →
    Contains c false n ∨ Contains c true n

theorem TransitiveForces.group {N n : ℕ} (h : TransitiveForces N n) : GroupForces N n := by
  intro G _ _ c size sym inv
  apply h size sym
  intro x y
  exact ⟨Equiv.mulLeft (y*x⁻¹),by simp,inv _⟩

theorem group_66 : GroupForces 261 66 := by
  intro G _ _ c size sym inv
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a,o⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by rw [size]; decide)
  have ne : a ≠ 1 := by intro h; rw [h,orderOf_one] at o; omega
  let g := Equiv.mulLeft a
  have free (x : G) : g x ≠ x := by
    intro h
    exact ne (mul_right_cancel (show a*x = 1*x by rw [one_mul]; exact h))
  have pow (k : ℕ) (x : G) : (g^k) x = a^k * x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ,Equiv.Perm.mul_apply,ih,pow_succ,mul_assoc]; rfl
  have og : orderOf g = 3 := by
    apply orderOf_eq_prime
    · ext x
      rw [pow,← o,pow_orderOf_eq_one,one_mul,Equiv.Perm.one_apply]
    intro h
    exact free 1 (by rw [h]; rfl)
  by_contra! b
  obtain ⟨S,s,rep⟩ := realizing (n := 66) size (by decide) sym b.1 b.2
  have keep : preserves S g := by
    intro i j
    by_cases e : i=j
    · subst j
      rw [s.diag,s.diag]
    rw [rep _ _ (g.injective.ne e),rep i j e]
    exact congrArg val (inv a i j e)
  obtain ⟨x,hx⟩ := ConfPrime.order261 size s keep og
  exact free x hx

/-- A single statement for all seven unresolved ordinary endpoint orders
in the original interval 2 through 81. -/
theorem group_seven (n : ℕ) (h : n=37 ∨ n=52 ∨ n=56 ∨ n=62 ∨ n=66 ∨ n=67 ∨ n=77) :
    GroupForces (4*n-3) n := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact transitive_37.group
  · exact transitive_52.group
  · exact transitive_56.group
  · exact transitive_62.group
  · exact group_66
  · exact transitive_67.group
  · exact transitive_77.group

end KTwo
end Book
