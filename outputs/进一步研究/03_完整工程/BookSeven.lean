import BookRamsey
import BookAutomorphisms
import BookCentralizer
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! ## ConfBlocks -/

/-!
# Equal-size orbit partitions of conference matrices

If every row from part i has the same sum Qᵢⱼ on part j, the resulting
quotient is symmetric, has row sums zero, and squares to vI−mJ,
where m is the size of one part.
-/

namespace Book.ConfPrime
open Equiv Finset
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {S : X → X → ℤ} {Q : I → I → ℤ} {e : I × J ≃ X}

structure Partition (S : X → X → ℤ) (e : I × J ≃ X) (Q : I → I → ℤ) : Prop where
  sum : ∀ i j t, ∑ u, S (e (i,t)) (e (j,u)) = Q i j

theorem Partition.balanced (s : Conference S) (p : Partition S e Q) (x : J) (i : I) :
    row Q i = 0 := by
  have h : ∑ y, S (e (i,x)) y = 0 := s.balanced _
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type] at h
  simpa only [p.sum,row] using h

omit [Fintype I] in
theorem Partition.symm (s : Conference S) (p : Partition S e Q) (x : J) (i j : I) :
    Q i j = Q j i := by
  have pe : (0:ℤ) < Fintype.card J := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  apply mul_left_cancel₀ pe.ne'
  calc
    _ = ∑ t : J, ∑ u : J, S (e (i,t)) (e (j,u)) := by simp [p.sum]
    _ = ∑ u : J, ∑ t : J, S (e (j,u)) (e (i,t)) := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => s.valid.1 _ _
    _ = _ := by simp [p.sum]

theorem Partition.square [DecidableEq I] (s : Conference S) (p : Partition S e Q)
    (x : J) (i j : I) :
    (∑ k, Q i k * Q k j) =
      (if i=j then (Fintype.card X : ℤ) else 0) - Fintype.card J := by
  classical
  calc
    _ = ∑ k : I, ∑ u : J, S (e (i,x)) (e (k,u)) * Q k j := by
      simp only [← sum_mul,p.sum]
    _ = ∑ k : I, ∑ u : J, ∑ t : J,
          S (e (i,x)) (e (k,u)) * S (e (j,t)) (e (k,u)) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => ?_
      rw [← mul_sum,← p.sum k j u]
      exact congrArg (_ * ·) (sum_congr rfl fun t _ => s.valid.1 _ _)
    _ = ∑ t : J, dot S (e (i,x)) (e (j,t)) := by
      rw [← Fintype.sum_prod_type (fun z : I × J => ∑ t : J,
        S (e (i,x)) (e z) * S (e (j,t)) (e z)), sum_comm]
      exact sum_congr rfl fun t _ =>
        Equiv.sum_comp e (fun z => S (e (i,x)) z * S (e (j,t)) z)
    _ = _ := by
      have corr (a b : X) :
          dot S a b = (if a=b then (Fintype.card X : ℤ) else 0) - 1 := by
        by_cases h : a=b
        · subst b
          rw [square_diag s.valid s.diag,ite_eq_left rfl]
        rw [s.corr _ _ h,ite_eq_right h]
        rfl
      by_cases h : i=j <;> simp [corr,h,sum_sub_distrib]

theorem Partition.energy (s : Conference S) (p : Partition S e Q) (x : J) (i : I) :
    ∑ k, (Q i k)^2 = (Fintype.card X : ℤ) - Fintype.card J := by
  classical
  have sq := p.square s x i i
  rw [ite_eq_left rfl] at sq
  exact (sum_congr rfl fun k _ => by rw [pow_two, p.symm s x i k]).trans sq

end Book.ConfPrime

/-! ## ConfSeven -/

/-!
# The fixed-point transversal at order 261

An element of order seven fixing at most nine vertices has exactly nine.
Each row based at one of them sums to zero on the fixed set.
-/

namespace Book.ConfPrime.Seven
open Equiv Finset PrimeCycle
variable {X : Type}

theorem signed_sum (g : Perm X) (pow : g^7 = 1) (F : Finset X)
    (stable : ∀ i, g i ∈ F ↔ i ∈ F) (none : ∀ i ∈ F, g i ≠ i)
    (f : X → ℤ) (inv : ∀ i, f (g i) = f i) (sign : ∀ i ∈ F, Sign (f i)) :
    ∃ k : ℤ, ∑ i ∈ F, f i = 14*k - F.card := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P := F.filter (fun i => f i = 1)
  have st (i) : g i ∈ P ↔ i ∈ P := by simp [P,stable,inv]
  obtain ⟨k,hk⟩ := subset_dvd g pow P st (fun i hi => none i (mem_filter.mp hi).1)
  have term (i : X) (hi : i ∈ F) :
      f i = (if f i = 1 then (2:ℤ) else 0) - 1 := by
    rcases sign i hi with e|e <;> rw [e] <;> decide
  refine ⟨k,?_⟩
  rw [sum_congr rfl term,sum_sub_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,show (F.filter (fun i => f i = 1)).card = 7*k from hk]
  push_cast
  ring

variable [Fintype X] {S : X → X → ℤ} {g : Perm X}

theorem fixed [DecidableEq X] (size : Fintype.card X = 261)
    (s : Conference S) (a : preserves S g) (o : orderOf g = 7)
    (few : g.supportᶜ.card ≤ 9) {x : X} (fix : g x = x) :
    g.supportᶜ.card = 9 ∧ ∑ y ∈ g.supportᶜ, S x y = 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have pw : g^7=1 := by rw [← o,pow_orderOf_eq_one]
  have st (i : X) : g i ∈ g.support ↔ i ∈ g.support := by
    simp [Perm.mem_support]
  have none (i : X) (h : i ∈ g.support) : g i ≠ i := Perm.mem_support.mp h
  have inv (i : X) : S x (g i) = S x i := by simpa [fix] using a x i
  have sign (i : X) (h : i ∈ g.support) : Sign (S x i) :=
    s.valid.2 x i (by rintro rfl; exact none _ h fix)
  obtain ⟨k,e⟩ := signed_sum g pw g.support st none (S x) inv sign
  have l := subset_dvd g pw g.support st none
  have range (y : X) : -1 ≤ S x y ∧ S x y ≤ 1 := by
    by_cases h : x=y
    · subst y
      rw [s.diag]
      decide
    rcases s.valid.2 x y h with r|r <;> omega
  have low := sum_le_sum (s := g.supportᶜ) (fun y _ => (range y).1)
  have high := sum_le_sum (s := g.supportᶜ) (fun y _ => (range y).2)
  simp only [sum_const,nsmul_eq_mul,mul_neg,mul_one] at low high
  have total := sum_add_sum_compl g.support (S x)
  rw [show ∑ y, S x y = 0 from s.balanced x] at total
  have rem := card_add_card_compl g.support
  omega

/-- For this norm and residue pattern the sum of the entries
cannot be preserved. Two unequal positions already cost at least 338. -/
theorem energy_obstruction {I : Type} [Fintype I] (card : Fintype.card I = 9)
    (q a : I → ℤ) (energy : ∑ i, (q i)^2 = 232)
    (same : ∑ i, q i = ∑ i, a i) (small : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (step : ∀ i, ∃ k : ℤ, q i - a i = 14*k) : False := by
  classical
  have large (i : I) (ne : q i ≠ a i) : 169 ≤ (q i)^2 := by
    obtain ⟨k,t⟩ := step i
    have := small i
    rcases (show q i ≤ -13 ∨ 13 ≤ q i by omega) with e|e <;> nlinarith
  have eq (i : I) : q i = a i := by
    by_contra ne
    have l := large i ne
    have rest := sum_erase_add univ (fun j => (q j)^2) (mem_univ i)
    have other (j) (hj : j ∈ univ.erase i) : q j = a j := by
      by_contra ng
      have b := large j ng
      have t := single_le_sum (s := univ.erase i) (f := fun u => (q u)^2)
        (fun _ _ => sq_nonneg _) hj
      omega
    have h := sum_congr rfl other
    have v := sum_erase_add univ q (mem_univ i)
    have w := sum_erase_add univ a (mem_univ i)
    rw [← v,← w,h] at same
    exact ne (add_left_cancel same)
  have t : ∑ i, (q i)^2 ≤ ∑ _i : I, (1:ℤ) := by
    apply sum_le_sum
    intro i _
    rw [eq]
    obtain ⟨h,j⟩ := small i
    nlinarith
  simp only [sum_const,card_univ,card,nsmul_eq_mul,mul_one] at t
  omega

end Book.ConfPrime.Seven

/-! ## KNormalizer261 -/

/-!
# The 29-normalizer also excludes seven

Any normalizing element of order seven would fix a transversal of the
nine 29-orbits. Each orbit sum differs from its entry at the fixed point
by a multiple of fourteen, incompatible with the quotient energy.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {X : Type} [Fintype X] {S : X → X → ℤ}

set_option maxHeartbeats 550000 in
theorem no_seven (size : Fintype.card X = 261) (s : Conference S)
    (A : Subgroup (autos S)) (card : Nat.card A = 29)
    (b : Subgroup.normalizer (A : Set (autos S))) (o : orderOf b = 7) : False := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let g := b.val.val
  have valid : preserves S g := b.val.property
  have og : orderOf g = 7 := by simpa [g] using o
  have prime (a : A) (non : a ≠ 1) : orderOf a.val.val = 29 := by
    have d : orderOf a ∣ 29 := by rw [← card]; exact orderOf_dvd_natCard a
    have ord := ((by decide : Nat.Prime 29).eq_one_or_self_of_dvd _ d).resolve_left
      (fun e => non (orderOf_eq_one_iff.mp e))
    simpa using ord
  have free (a : A) (non : a ≠ 1) : ∀ x, a.val.val x ≠ x :=
    ConfPrime.free (r := 9) s a.val.property (prime a non) size (by decide)
  have unique (x : X) {a d : A} (h : a.val.val x = d.val.val x) : a = d := by
    by_contra ne
    have z : d⁻¹*a ≠ 1 := by simpa [inv_mul_eq_one] using Ne.symm ne
    apply free (d⁻¹*a) z x
    change (d.val.val⁻¹*a.val.val) x = x
    rw [Perm.mul_apply,h]
    simp
  let c : Perm A := MulAction.toPermHom (Subgroup.normalizer (A : Set (autos S))) A b
  have conj (a : A) : (c a).val.val = g*a.val.val*g⁻¹ := rfl
  have none (a : A) (ne : a ≠ 1) : c a ≠ a := by
    intro h
    have w : Commute g a.val.val := mul_inv_eq_iff_eq_mul.mp (by rw [← conj,h])
    rcases centralizer261 size s valid a.val.property (prime a ne)
        (by decide : Nat.Prime 7) og w with t|t <;> contradiction
  let F := g.supportᶜ
  have fix (x : ↥F) : g x.val = x.val := by
    by_contra ne
    exact mem_compl.mp x.property (Perm.mem_support.mpr ne)
  let f (z : ↥F × A) : X := z.2.val.val z.1.val
  have inj : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,d⟩ h
    change a.val.val x.val = d.val.val y.val at h
    let u := d⁻¹*a
    have m : u.val.val x.val = y.val := by
      change (d.val.val⁻¹ * a.val.val) x.val = y.val
      rw [Perm.mul_apply,h]
      simp
    have bfix : c u = u := by
      apply unique x.val
      rw [conj,Perm.mul_apply,Perm.mul_apply]
      have k : g⁻¹ x.val = x.val := by
        exact (Equiv.symm_apply_eq g).mpr (fix x).symm
      rw [k,m,fix]
    have one : u=1 := Classical.byContradiction (fun ne => none u ne bfix)
    have xy : x=y := Subtype.ext (by rw [one] at m; exact m)
    subst y
    exact Prod.ext rfl (unique x.val h)
  have ac : Fintype.card A = 29 := (Nat.card_eq_fintype_card.symm.trans card)
  have few : g.supportᶜ.card ≤ 9 := by
    have t := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_prod,Fintype.card_coe,ac,size] at t
    change F.card ≤ 9
    omega
  obtain ⟨x₀,fx⟩ := PrimeCycle.prime_fixed (p := 7) g
    (by rw [← og,pow_orderOf_eq_one]) (by rw [size]; decide)
  obtain ⟨nine,total⟩ := Seven.fixed size s valid og few fx
  let x : ↥F := ⟨x₀,by simp [F,Perm.mem_support,fx]⟩
  have fc : Fintype.card ↥F = 9 := by rw [Fintype.card_coe]; exact nine
  have counts : Fintype.card (↥F × A) = Fintype.card X := by
    rw [Fintype.card_prod,fc,ac,size]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,counts⟩)
  let Q (i j : ↥F) := ∑ a : A, S i.val (a.val.val j.val)
  have part : Partition S e Q := by
    constructor
    intro i j t
    unfold Q
    rw [← Equiv.sum_comp (Equiv.mulLeft t) (fun a : A => S (e (i,t)) (e (j,a)))]
    exact sum_congr rfl fun a _ => (show preserves S t.val.val from t.val.property) i.val (a.val.val j.val)
  have nr := part.energy s 1 x
  rw [size,ac] at nr
  norm_num at nr
  let u (y : ↥F) := S x.val y.val
  have eq : (∑ y, Q x y) = ∑ y, u y := by
    rw [show ∑ y, Q x y = 0 from part.balanced s 1 x]
    exact (sum_attach F (S x₀)).trans total |>.symm
  have small (i : ↥F) : -1 ≤ u i ∧ u i ≤ 1 := by
    unfold u
    by_cases h : x.val=i.val
    · rw [h,s.diag]
      decide
    rcases s.valid.2 x.val i.val h with z|z <;> omega
  apply Seven.energy_obstruction fc _ u nr eq small
  intro j
  let T : Finset A := univ.erase 1
  have pc : c^7 = 1 := by
    unfold c
    rw [← map_pow,← o,pow_orderOf_eq_one,map_one]
  have st (a : A) : c a ∈ T ↔ a ∈ T := by
    have c1 : c 1 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [conj]
      change g*1*g⁻¹ = (1:Perm X)
      simp
    simp [T,show c a = 1 ↔ a=1 by rw [← c1,c.injective.eq_iff,c1]]
  let t (a : A) := S x.val (a.val.val j.val)
  have inv (a : A) : t (c a) = t a := by
    have h : g⁻¹ j.val = j.val := (Equiv.symm_apply_eq g).mpr (fix j).symm
    unfold t
    rw [conj,Perm.mul_apply,Perm.mul_apply,h]
    simpa only [fix] using valid x.val (a.val.val j.val)
  have sig (a : A) (h : a ∈ T) : Sign (t a) := by
    apply s.valid.2
    intro w
    have z : f (x,1) = f (j,a) := w
    exact (mem_erase.mp h).1 (congrArg Prod.snd (inj z)).symm
  obtain ⟨m,v⟩ := Seven.signed_sum c pc T st
    (fun a h => none a (mem_erase.mp h).1) t inv sig
  have count : T.card = 28 := by simp [T,ac]
  rw [count] at v
  have q : (∑ a ∈ T, t a) + u j = Q x j := sum_erase_add univ t (mem_univ 1)
  exact ⟨m-2,by omega⟩

theorem normalizer_primes261 (size : Fintype.card X = 261) (s : Conference S)
    (A : Subgroup (autos S)) (card : Nat.card A = 29)
    {p : ℕ} (prime : p.Prime) (d : p ∣ Nat.card (Subgroup.normalizer (A : Set (autos S)))) :
    p=2 ∨ p=29 := by
  classical
  let _ : Fact p.Prime := ⟨prime⟩
  by_cases u : p ∣ 29-1
  · change p ∣ 28 at u
    rw [show 28=2*2*7 by decide] at u
    rcases prime.dvd_mul.mp u with v|v
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp
        ((prime.dvd_mul.mp v).elim id id))
    have eq : p=7 := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp v
    obtain ⟨a,o⟩ := exists_prime_orderOf_dvd_card' p d
    exact (no_seven size s A card a (o.trans eq)).elim
  obtain ⟨g,h,a,b,c⟩ := normalizer_pair A card (by decide) u d
  exact centralizer261 size s g.property h.property (by simpa using b)
    prime (by simpa using a) (congrArg Subtype.val c.eq)

end Book.ConfPrime
