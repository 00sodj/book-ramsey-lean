import BookRamsey
import BookMotion
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.Quotient
import BookMotion254
import BookMotion284

/-! ## MotionSmall -/

/-!
# A bound for the order of the group

Assume every orbit has size at most p and every element other than
the identity fixes at most b vertices. If there are f points fixed by
the whole group, then |G| ≥ p² forces |X| + pf ≤ (p+1)b.
-/

namespace Book.Motion
open Finset MulAction Subgroup Degree PageParity

private theorem numeric {n p f b q : ℤ} (p2 : 2 ≤ p) (size : p*p ≤ q)
    (count : q*n+(p-1)*q*f ≤ p*(n+(q-1)*b))
    (limit : b < n) : n+p*f ≤ (p+1)*b := by
  by_contra! bad
  have z : p*(p-1)*(n+p*f-(p+1)*b) > 0 :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have y : 0 < p*(n-b) := mul_pos (by omega) (by omega)
  have t : p*p*(n+(p-1)*f-p*b) > 0 := by linarith only [z,y]
  have h : 0 < n+(p-1)*f-p*b := pos_of_mul_pos_right t (by positivity)
  linarith only [count,z,mul_le_mul_of_nonneg_right size h.le]

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

theorem generated (g : G) :
    Nat.card (fixedBy X g) = (frozen (zpowers g) X).card := by
  classical
  have e : fixedBy X g = fixedPoints (zpowers g) X := by
    ext x
    rw [mem_fixedPoints]
    constructor
    · intro h t
      obtain ⟨r,hr⟩ := (mem_zpowers_iff.mp t.property)
      change t.val • x = x
      rw [← hr]
      exact mem_fixedBy_zpow h r
    · exact fun h => h ⟨g,mem_zpowers g⟩
  rw [e,Nat.card_eq_fintype_card]
  simp only [frozen,Set.toFinset_card]

theorem active [FaithfulSMul G X] {g : G} (ne : g ≠ 1) :
    ∃ x, x ∉ frozen (zpowers g) X := by
  by_contra! all
  apply ne
  apply eq_of_smul_eq_smul (α:=X)
  intro x
  rw [one_smul]
  exact fixed.mp (all x) ⟨g,mem_zpowers g⟩

theorem active_group [FaithfulSMul G X] [Nontrivial G] :
    ∃ x, x ∉ frozen G X := by
  obtain ⟨g,ne⟩ := exists_ne (1:G)
  obtain ⟨x,hx⟩ := active (X:=X) ne
  exact ⟨x,fun h => hx (fixed.mpr fun t => fixed.mp h t.val)⟩

variable [Fintype G]

theorem count_bound {p b : ℕ} (p2 : 2 ≤ p)
    (sizes : ∀ x : X, Nat.card (orbit G x) ≤ p)
    (limit : b < Fintype.card X)
    (cap : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ b)
    (large : p*p ≤ Fintype.card G) :
    Fintype.card X+p*(frozen G X).card ≤ (p+1)*b := by
  classical
  let t (g : G) (x : X) : ℤ := if g • x = x then 1 else 0
  have f (g : G) : (∑ x, t g x) = (Nat.card (fixedBy X g):ℤ) := by
    rw [Nat.card_eq_fintype_card]
    change _ = (Fintype.card {x : X // g • x = x}:ℤ)
    rw [Fintype.card_subtype]
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,t]
  have u (x : X) : (∑ g, t g x) = (Fintype.card (stabilizer G x):ℤ) := by
    change _ = (Fintype.card {g : G // g • x = x}:ℤ)
    rw [Fintype.card_subtype]
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,t]
  have top : (∑ g, ∑ x, t g x) ≤
      (Fintype.card X:ℤ)+((Fintype.card G:ℤ)-1)*b := by
    have a (g) (hg : g ∈ univ.erase (1:G)) : (∑ x, t g x) ≤ (b:ℤ) := by
      rw [f];exact_mod_cast cap g (mem_erase.mp hg).1
    have h := sum_le_sum a
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
      Nat.cast_sub (by exact Fintype.card_pos),Nat.cast_one] at h
    rw [← sum_erase_add _ _ (mem_univ (1:G)),add_comm]
    exact add_le_add (by simp [t]) h
  have low (x : X) (_ : x ∈ univ) :
      (Fintype.card G:ℤ) +
        (if x ∈ frozen G X then ((p:ℤ)-1)*(Fintype.card G:ℤ) else 0) ≤
      p * (∑ g, t g x) := by
    by_cases h : x ∈ frozen G X
    · simp [h,t,fixed.mp h]
      exact le_of_eq (by ring)
    rw [ite_eq_right h,add_zero,u]
    have v := sizes x
    rw [Nat.card_eq_fintype_card] at v
    have w := Nat.mul_le_mul_right (Fintype.card (stabilizer G x)) v
    rw [card_orbit_mul_card_stabilizer_eq_card_group] at w
    exact_mod_cast w
  have e := sum_le_sum low
  rw [sum_add_distrib,← mul_sum,sum_comm,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  have goal := numeric (n:=(Fintype.card X:ℤ)) (p:=(p:ℤ)) (f:=((frozen G X).card:ℤ))
    (b:=(b:ℤ)) (q:=(Fintype.card G:ℤ)) (by omega) (by exact_mod_cast large)
    (by linarith only [e,mul_le_mul_of_nonneg_left top (Nat.cast_nonneg (α:=ℤ) p)]) (by omega)
  exact_mod_cast goal

end Book.Motion

/-! ## MotionPowers -/

/-!
# Prime-power groups with short orbits
-/

namespace Book.Motion
open Finset Degree MulAction PageParity Subgroup

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  {p : ℕ} [hp : Fact p.Prime] {c : X → X → Bool}

theorem short [DecidableEq X] {k d : ℤ}
    (pg : IsPGroup p G) (inv : Preserves G c) (w : Window (offset c k) k)
    (bound : ∀ i, -d ≤ offset c k i i ∧ offset c k i i ≤ d)
    (tiny : Fintype.card X < p*p ∨
      (Fintype.card X:ℤ)-1+d^2 < p*(p:ℤ)*(frozen G X).card) (x : X) :
    Nat.card (orbit G x) ≤ p := by
  classical
  by_contra! bad
  have big : p*p ≤ Nat.card (orbit G x) := by
    obtain ⟨e,h⟩ := pg.card_orbit x
    change Nat.card (orbit G x) = p^e at h
    have e2 : 2 ≤ e := by
      by_contra! a
      rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · rw [h,pow_zero] at bad
        exact (not_lt_of_ge hp.out.one_le) bad
      · rw [h,pow_one] at bad
        exact (lt_irrefl _ bad)
    rw [← pow_two,h]
    exact Nat.pow_le_pow_right hp.out.pos e2
  have ne : x ∉ frozen G X := by
    intro e
    have h : orbit G x = {x} := by
      ext y
      rw [Set.mem_singleton_iff]
      exact ⟨by rintro ⟨g,rfl⟩; exact fixed.mp e g,by rintro rfl;exact mem_orbit_self _⟩
    rw [h,Nat.card_coe_set_eq,Set.ncard_singleton] at bad
    exact (not_lt_of_ge hp.out.one_le) bad
  rw [Nat.card_coe_set_eq] at big
  rcases tiny with a|a
  · exact a.not_ge (big.trans (by rw [Set.ncard_eq_toFinset_card']; exact card_le_univ _))
  have cst := orbit_cost inv w ne
  have i : ((p:ℤ)*p) ≤ ((orbit G x).ncard:ℤ) := by exact_mod_cast big
  have u := mul_le_mul_of_nonneg_right i (Int.natCast_nonneg (frozen G X).card)
  exact a.not_ge (u.trans (cst.trans
    (add_le_add_right (sq_le_sq' (bound x).1 (bound x).2) _)))

variable [FaithfulSMul G X] [Nontrivial G] [Finite G]

omit [FaithfulSMul G X] in
theorem prime_size (pg : IsPGroup p G) (sizes : ∀ x : X, Nat.card (orbit G x) ≤ p)
    {b : ℕ} (limit : b < Fintype.card X)
    (cap : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ b)
    (sep : (p+1)*b < Fintype.card X+p*(frozen G X).card) :
    Nat.card G = p := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨n,pos,e⟩ := pg.nontrivial_iff_card.mp (inferInstance : Nontrivial G)
  by_cases q : n=1
  · rw [e,q,pow_one]
  have h : p*p ≤ Nat.card G := by
    rw [e,← pow_two]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
  rw [Nat.card_eq_fintype_card] at h
  exact (sep.not_ge (count_bound hp.out.two_le sizes limit cap h)).elim

end Book.Motion

/-! ## MotionOrders -/

/-!
# Large prime-power groups of symmetries at 254 and 284 vertices

These groups can only have order p. In particular, none of the
large primes occurs twice in the order of the automorphism group.
-/

namespace Book.Motion
open Finset Degree PageParity MulAction Subgroup
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  [Finite G] [FaithfulSMul G X] [Nontrivial G]
  {c : X → X → Bool} {p : ℕ} [hp : Fact p.Prime]

private def cap254 (p : ℕ) : ℕ :=
  if p=11 then 23 else
  if p=13 then 20 else
  if p=17 then 16 else
  if p=19 then 7 else
  if p=31 then 6 else
  if p=127 then 0 else 0

private theorem limits254 {p f : ℕ} (h : (p,f) ∈ list254) (lo : 13 ≤ p) :
    (254 < p*p ∨ (254:ℤ)-1+14^2 < p*(p:ℤ)*f) ∧
    cap254 p < 254 ∧ f ≤ cap254 p ∧ (p+1)*cap254 p < 254+p*f := by
  simp only [list254, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | decide | omega

theorem group_254 (pg : IsPGroup p G) (inv : Preserves G c)
    (large : 13 ≤ p) (sz : Fintype.card X=254)
    (sym : ∀ i j, c i j = c j i) (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) :
    Nat.card G = p := by
  classical
  have u := possibilities_254 pg inv (active_group (G:=G) (X:=X)) (by omega) sz sym r b
  obtain ⟨m,n,_,sep⟩ := limits254 u large
  have bound : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ cap254 p := by
    intro g ne
    rw [generated]
    have e : Preserves (zpowers g) c := fun i => inv i.val
    have v := possibilities_254 (pg.to_subgroup _) e (active ne) (by omega) sz sym r b
    exact (limits254 v large).2.2.1
  have w : Window (offset c 1) 1 := of_avoid (a:=63) (b:=64) sym (by omega) r b
  apply prime_size pg (short pg inv w (d:=14) (abs_254 sym sz r b) (by rw [sz]; exact m))
    (by rw [sz];exact n) bound
  rwa [sz]

private def cap284 (p : ℕ) : ℕ :=
  if p=11 then 31 else
  if p=13 then 24 else
  if p=17 then 12 else
  if p=19 then 18 else
  if p=23 then 8 else
  if p=47 then 2 else
  if p=71 then 0 else 0

private theorem limits284 {p f : ℕ} (h : (p,f) ∈ list284) (_lo : 11 ≤ p) :
    (284 < p*p ∨ (284:ℤ)-1+15^2 < p*(p:ℤ)*f) ∧
    cap284 p < 284 ∧ f ≤ cap284 p ∧ (p+1)*cap284 p < 284+p*f := by
  simp only [list284, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    decide

theorem group_284 (pg : IsPGroup p G) (inv : Preserves G c)
    (large : 11 ≤ p) (sz : Fintype.card X=284)
    (sym : ∀ i j, c i j = c j i) (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) :
    Nat.card G = p := by
  classical
  have u := possibilities_284 pg inv (active_group (G:=G) (X:=X)) (by omega) sz sym r b
  obtain ⟨m,n,_,sep⟩ := limits284 u large
  have bound : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ cap284 p := by
    intro g ne
    rw [generated]
    have e : Preserves (zpowers g) c := fun i => inv i.val
    have v := possibilities_284 (pg.to_subgroup _) e (active ne) (by omega) sz sym r b
    exact (limits284 v large).2.2.1
  have w : Window (offset c 2) 2 := of_avoid (a:=70) (b:=72) sym (by omega) r b
  apply prime_size pg (short pg inv w (d:=15) (abs_284 sym sz r b) (by rw [sz]; exact m))
    (by rw [sz];exact n) bound
  rwa [sz]

end Book.Motion
