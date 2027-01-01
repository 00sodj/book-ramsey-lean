import BookRamsey

/-! ## BookPair -/

/-!
# Opposite incidences in a colouring avoiding two even books

Two even page counts force a parity improvement in two different local
degree bounds. Neither step requires constant degrees or a group action.
-/
namespace Book.BookPair
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {c : V → V → Bool} {a b : ℕ} {t : Bool}

/-- Neighbours of x in S in colour t, omitting x itself. -/
def hood (c : V → V → Bool) (S : Finset V) (t : Bool) (x : V) : Finset V :=
  S.filter fun y => y ≠ x ∧ c x y=t

omit [Fintype V] in
theorem mem_hood {S : Finset V} {x y : V} :
    y ∈ hood c S t x ↔ y ∈ S ∧ y ≠ x ∧ c x y=t := mem_filter

/-- Vertices joined to p in colour t and to q in the other colour. -/
def sector (c : V → V → Bool) (t : Bool) (p q : V) : Finset V :=
  hood c univ t p ∩ hood c univ (!t) q

theorem mem_sector {p q x : V} :
    x ∈ sector c t p q ↔ x ≠ p ∧ x ≠ q ∧ c p x = t ∧ c q x = !t := by
  simp only [sector,mem_inter,mem_hood,mem_univ,true_and]
  tauto

omit [Fintype V] in
theorem split (S : Finset V) {x : V} (hx : x ∈ S) (c : V → V → Bool) (t : Bool) :
    (hood c S t x).card + (hood c S (!t) x).card + 1 = S.card := by
  have e : hood c S t x ∪ hood c S (!t) x = S.erase x := by
    ext y
    simp only [mem_union,mem_hood,mem_erase]
    cases c x y <;> cases t <;> simp <;> tauto
  have d : Disjoint (hood c S t x) (hood c S (!t) x) := by
    apply disjoint_left.mpr
    intro y hy hz
    have h := (mem_hood.mp hy).2.2.symm.trans (mem_hood.mp hz).2.2
    cases t <;> contradiction
  rw [← card_union_of_disjoint d,e,card_erase_add_one hx]

/-- In an odd set, constant degree in one colour must be even. -/
theorem hand (hs : ∀ x y, c x y=c y x) (S : Finset V) (odd : S.card%2=1)
    (k : ℕ) (d : ∀ x ∈ S, (hood c S t x).card = k) : k%2=0 := by
  let e := Fintype.equivFin V
  let arc (i j : V) : ℕ := if e i < e j ∧ c i j=t then 1 else 0
  have one (i j : V) : (if j ≠ i ∧ c i j=t then 1 else 0) = arc i j + arc j i := by
    rcases lt_trichotomy (e i) (e j) with u|u|u
    · have ne : j ≠ i := fun q => u.ne (congrArg e q.symm)
      simp [arc,u,not_lt.mpr u.le,ne]
    · have q := e.injective u
      subst j
      simp [arc]
    · have ne : j ≠ i := fun q => u.ne (congrArg e q)
      simp [arc,u,not_lt.mpr u.le,ne,hs i j]
  have each (i : V) : (hood c S t i).card = (∑ j ∈ S, arc i j) + ∑ j ∈ S, arc j i := by
    unfold hood
    rw [card_filter]
    simp_rw [one,sum_add_distrib]
  have z := sum_congr (rfl : S=S) d
  simp_rw [each,sum_add_distrib] at z
  rw [sum_comm (f := fun i j => arc j i),sum_const,smul_eq_mul] at z
  have hz := congrArg (·%2) z
  rw [Nat.mul_mod S.card,odd] at hz
  omega

/-- A subset of t-neighbours has small t-degree at every one of its vertices. -/
theorem inside (avoid : ¬ Contains c t b) {S : Finset V} {p x : V}
    (sub : S ⊆ hood c univ t p) (hx : x ∈ S) : (hood c S t x).card < b := by
  by_contra! large
  obtain ⟨_,ne,hpx⟩ := mem_hood.mp (sub hx)
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin b) (s := hood c S t x) (by simpa)
  refine avoid ⟨p,x,ne.symm,hpx,f,fun i => ?_⟩
  obtain ⟨hi,hix,hxi⟩ := mem_hood.mp (hf ⟨i,rfl⟩)
  obtain ⟨_,hip,hpi⟩ := mem_hood.mp (sub hi)
  exact ⟨hip,hix,hpi,hxi⟩

/-- Sharp local bound obtained from the two spines through each member. -/
theorem sector_bound (hs : ∀ x y, c x y=c y x) (ha : a%2=0) (hb : b%2=0)
    (r : ¬ Contains c (!t) a) (l : ¬ Contains c t b) (p q : V) :
    (sector c t p q).card ≤ a+b-2 := by
  let S := sector c t p q
  have h₁ : S ⊆ hood c univ t p := inter_subset_left
  have h₂ : S ⊆ hood c univ (!t) q := inter_subset_right
  by_contra! big
  change a+b-2 < S.card at big
  obtain ⟨x,hx⟩ := card_pos.mp (show S.card>0 by omega)
  have deg (i : V) (hi : i ∈ S) :
      S.card + 1 = a+b ∧ (hood c S t i).card + 1 = b := by
    have u := inside l h₁ hi
    have v := inside r h₂ hi
    have z := split S hi c t
    omega
  have z := deg x hx
  have w := hand (t := t) hs S (by omega) (b-1)
    (fun y hy => by have := (deg y hy).2; omega)
  omega

end Book.BookPair

/-! ## BookAgreement -/

/-!
# Both directions of disagreement, and a bound on agreement

The small degree estimate holds for any size. At 2(a+b) vertices, it
excludes containment of the neighbourhoods of two vertices after deleting
their two endpoints. The upper bound on the two directions of disagreement
also leaves at least two vertices on which the colours coincide.
-/

namespace Book.BookPair
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {c : V → V → Bool} {a b : ℕ} {t : Bool}

theorem sector_swap (c : V → V → Bool) (p q : V) (t : Bool) :
    sector c (!t) q p = sector c t p q := by
  ext i
  simp only [mem_sector,Bool.not_not]
  tauto

/-- Upper bound on the degree in colour t, independent of graph order. -/
theorem degree_upper (hs : ∀ x y, c x y=c y x) (ha : a%2=0) (hb : b%2=0)
    (r : ¬ Contains c (!t) a) (l : ¬ Contains c t b) (p : V) :
    (hood c univ t p).card ≤ a+2*b-2 := by
  by_cases e : (hood c univ t p).Nonempty
  · obtain ⟨x,hx⟩ := e
    have small := inside l (Subset.refl (hood c univ t p)) hx
    have u : hood c (hood c univ t p) (!t) x = sector c t p x := by
      ext y
      simp only [mem_sector,mem_hood,mem_univ,true_and]
      tauto
    have v := split _ hx c t
    rw [u] at v
    have z := sector_bound hs ha hb r l p x
    omega
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    omega

theorem degree_lower (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) (r : ¬ Contains c (!t) a) (l : ¬ Contains c t b)
    (p : V) : b+1 ≤ (hood c univ t p).card := by
  have v := split _ (mem_univ p) c t
  have u := degree_upper (t := !t) hs hb ha (by simpa using l) r p
  rw [card_univ,sz] at v
  omega

private theorem positive (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) (r : ¬ Contains c (!t) a) (l : ¬ Contains c t b)
    {p q : V} (ne : p ≠ q) (edge : c p q=t) : 0 < (sector c t p q).card := by
  have hq := mem_hood.mpr ⟨mem_univ q,ne.symm,edge⟩
  have s := inside l (Subset.refl (hood c univ t p)) hq
  have u : hood c (hood c univ t p) (!t) q = sector c t p q := by
    ext y
    simp only [mem_sector,mem_hood,mem_univ,true_and]
    tauto
  have z := split _ hq c t
  rw [u] at z
  have d := degree_lower sz hs ha hb r l p
  omega

theorem sector_positive (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) (r : ¬ Contains c (!t) a) (l : ¬ Contains c t b)
    {p q : V} (ne : p ≠ q) : 0 < (sector c t p q).card := by
  by_cases e : c p q=t
  · exact positive sz hs ha hb r l ne e
  have e' : c q p = !t := by
    rw [hs]
    cases h : c p q <;> cases t <;> simp_all
  rw [← sector_swap]
  exact positive (t := !t) (by omega) hs hb ha (by simpa using l) r ne.symm e'

def agreement (c : V → V → Bool) (p q : V) : Finset V :=
  univ.filter fun x => x ≠ p ∧ x ≠ q ∧ c p x = c q x

theorem partition (c : V → V → Bool) {p q : V} (ne : p ≠ q) :
    (sector c true p q).card + (sector c false p q).card + (agreement c p q).card + 2 =
      Fintype.card V := by
  let S := (univ.erase p).erase q
  have eq : (∑ i ∈ S, ((if c p i=true ∧ c q i=false then 1 else (0:ℕ)) +
      (if c p i=false ∧ c q i=true then 1 else 0) +
      (if c p i=c q i then 1 else 0))) = S.card := by
    have z : S.card = ∑ _i ∈ S, (1 : ℕ) := by simp
    rw [z]
    apply sum_congr rfl
    intro i _
    cases c p i <;> cases c q i <;> decide
  have u (t : Bool) : sector c t p q = S.filter fun i => c p i=t ∧ c q i=(!t) := by
    ext i
    simp only [mem_sector,mem_filter,S,mem_erase,mem_univ,and_true]
    tauto
  have w : agreement c p q = S.filter fun i => c p i=c q i := by
    ext i
    simp only [agreement,mem_filter,S,mem_erase,mem_univ,and_true,true_and]
    tauto
  rw [u,u,w,card_filter,card_filter,card_filter]
  simp only [sum_add_distrib] at eq
  rw [Bool.not_true,Bool.not_false,eq]
  unfold S
  have z := card_erase_add_one (show q ∈ univ.erase p by simp [ne.symm])
  have y := card_erase_add_one (mem_univ p)
  rw [card_univ] at y
  omega

theorem two_agree (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) (r : ¬ Contains c false a) (l : ¬ Contains c true b)
    {p q : V} (ne : p ≠ q) : 2 ≤ (agreement c p q).card := by
  have x := sector_bound (t := true) hs ha hb r l p q
  have y := sector_bound (t := false) hs hb ha l r p q
  have z := partition c ne
  omega

end Book.BookPair

/-! ## BookDirections -/

/-!
# Every pair needs three distinct incidence types

For two even positive book sizes at the order 2(a+b), every pair has
a third vertex of each opposite orientation, and two other vertices on
which the incidences agree. In particular two fixed points and only two
further orbits of a group of colour-preserving permutations cannot occur.
-/
namespace Book.BookPair
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable {c : V → V → Bool} {a b n : ℕ}

/-- The two directions of disagreement and the set of agreement. -/
structure Profile (c : V → V → Bool) (a b : ℕ) (p q : V) : Prop where
  both : ∀ t, 1 ≤ (sector c t p q).card ∧ (sector c t p q).card ≤ a+b-2
  together : 2 ≤ (agreement c p q).card

theorem profile (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) (r : ¬ Contains c false a) (l : ¬ Contains c true b)
    {p q : V} (ne : p ≠ q) : Profile c a b p q := by
  refine ⟨?_,two_agree sz hs ha hb r l ne⟩
  intro t
  cases t
  · exact ⟨sector_positive (t := false) (by omega) hs hb ha l r ne,
      (sector_bound (t := false) hs hb ha l r p q).trans (by omega)⟩
  · exact ⟨sector_positive (t := true) sz hs ha hb r l ne,sector_bound (t := true) hs ha hb r l p q⟩

theorem gap (sz : Fintype.card V + 4 = 4*n) (hs : ∀ x y, c x y=c y x)
    (even : n%2=0) (r : ¬ Contains c false (n-2)) (l : ¬ Contains c true n)
    {p q : V} (ne : p ≠ q) : Profile c (n-2) n p q := by
  have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨p⟩)
  exact profile (by omega) hs (by omega) even r l ne

omit [DecidableEq V] in
theorem no_two_blocks (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) {p q : V} (ne : p ≠ q)
    (label : V → Bool)
    (blocks : ∀ x y, x ≠ p → x ≠ q → y ≠ p → y ≠ q → label x = label y →
      c p x = c p y ∧ c q x = c q y) : Contains c false a ∨ Contains c true b := by
  classical
  by_contra! bad
  have h := profile sz hs ha hb bad.1 bad.2 ne
  obtain ⟨x,hx⟩ := card_pos.mp (h.both true).1
  obtain ⟨y,hy⟩ := card_pos.mp (h.both false).1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (agreement c p q).card by have := h.together; omega)
  obtain ⟨xp,xq,ux,vx⟩ := mem_sector.mp hx
  obtain ⟨yp,yq,uy,vy⟩ := mem_sector.mp hy
  obtain ⟨_,zp,zq,eq⟩ := mem_filter.mp hz
  have h₁ : label x ≠ label y := fun e => by
    have := (blocks x y xp xq yp yq e).1
    simp [ux,uy] at this
  have h₂ : label x ≠ label z := fun e => by
    obtain ⟨u,v⟩ := blocks x z xp xq zp zq e
    have := u.trans (eq.trans v.symm)
    simp [ux,vx] at this
  have h₃ : label y ≠ label z := fun e => by
    obtain ⟨u,v⟩ := blocks y z yp yq zp zq e
    have := u.trans (eq.trans v.symm)
    simp [uy,vy] at this
  revert h₁ h₂ h₃
  cases label x <;> cases label y <;> cases label z <;> decide

omit [DecidableEq V] in
theorem no_two_orbits {G : Type} [Group G] [MulAction G V]
    (sz : Fintype.card V = 2*(a+b)) (hs : ∀ x y, c x y=c y x)
    (ha : a%2=0) (hb : b%2=0) {p q : V} (ne : p ≠ q)
    (fix : ∀ g : G, g • p = p ∧ g • q = q)
    (inv : ∀ (g : G) x y, c (g • x) (g • y) = c x y)
    (x y : V) (orb : ∀ z, z ≠ p → z ≠ q → ∃ g : G, g • x=z ∨ g • y=z) :
    Contains c false a ∨ Contains c true b := by
  classical
  let L (z : V) := decide (∃ g : G, g • x=z)
  apply no_two_blocks sz hs ha hb ne L
  have same (z : V) (g : G) : c p (g • z) = c p z ∧ c q (g • z) = c q z := by
    have u := inv g p z
    have v := inv g q z
    rw [(fix g).1] at u
    rw [(fix g).2] at v
    exact ⟨u,v⟩
  have present (z : V) (u : z ≠ p) (v : z ≠ q) :
      ∃ g : G, g • (if L z then x else y) = z := by
    by_cases e : ∃ g : G, g • x=z
    · simpa only [L,decide_eq_true e,ite_true] using e
    obtain ⟨g,k⟩ := orb z u v
    refine ⟨g,?_⟩
    have l : L z=false := decide_eq_false e
    rw [l]
    exact k.resolve_left (fun h => e ⟨g,h⟩)
  intro i j ip iq jp jq w
  obtain ⟨g,hg⟩ := present i ip iq
  obtain ⟨f,hf⟩ := present j jp jq
  rw [w] at hg
  have k := same (if L j then x else y) g
  have l := same (if L j then x else y) f
  rw [hg] at k
  rw [hf] at l
  exact ⟨k.1.trans l.1.symm,k.2.trans l.2.symm⟩

end Book.BookPair
