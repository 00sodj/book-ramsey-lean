import BookRamsey
import BookAutomorphisms
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import BookSeven
import BookCentralizer
import Mathlib.GroupTheory.Subgroup.Centralizer
import BookNormal

/-! ## PerfectSmall -/

/-!
# Elementary exclusions for small permutation representations

We use the equation that the commutator subgroup is the entire group.
A group of order 2 modulo 4 has an element acting by an odd permutation
in its left regular action. An action on three points has trivial image
for a perfect group. Neither 9 nor 18 is the order of a perfect group.
-/

namespace Book.PerfectSmall
open Equiv Finset
variable {G H X : Type} [Group G] [Group H]

theorem image (h : commutator G = ⊤) (f : G →* H) : commutator f.range = ⊤ := by
  rw [← Subgroup.map_subtype_inj,Subgroup.map_subtype_commutator,
    ← map_commutator_eq,h,Subgroup.map_top,Subgroup.map_top,Subgroup.range_subtype]

theorem not_two (h : commutator G = ⊤) [Finite G] (e : Nat.card G % 4 = 2) : False := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at e
  obtain ⟨g,o⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (by omega)
  let f := MulAction.toPermHom G G
  have p : (f g)^2 = 1 := by rw [← map_pow,← o,pow_orderOf_eq_one,map_one]
  have empty : IsEmpty (Function.fixedPoints (f g)) := by
    constructor
    rintro ⟨x,fix⟩
    have gx : g*x = x := fix
    have k : g = 1 := mul_right_cancel (gx.trans (one_mul x).symm)
    rw [k,orderOf_one] at o
    contradiction
  have good := Group.Abelianization.commutator_le_ker (Perm.sign.comp f)
  rw [h] at good
  have val : Perm.sign (f g) = 1 := good (Subgroup.mem_top g)
  rw [Perm.sign_of_pow_two_eq_one p,
    show Fintype.card (Function.fixedPoints (f g)) = 0 from Fintype.card_eq_zero,Nat.sub_zero,
    (show Odd (Fintype.card G / 2) by rw [Nat.odd_iff]; omega).neg_one_pow] at val
  exact (by decide : (-1:ℤˣ) ≠ 1) val

theorem trivial_six (h : commutator G = ⊤) (d : Nat.card G ∣ 6) : Nat.card G = 1 := by
  have pos : 0 < Nat.card G := Nat.pos_of_dvd_of_pos d (by decide)
  have : Finite G := Nat.finite_of_card_ne_zero pos.ne'
  have high := Nat.le_of_dvd (by decide : 0 < 6) d
  have even : Nat.card G % 4 ≠ 2 := not_two h
  have c : Nat.card G = 1 ∨ Nat.card G = 3 := by
    generalize Nat.card G = k at *
    interval_cases k <;> omega
  rcases c with one|three
  · exact one
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : IsCyclic G := isCyclic_of_prime_card three
  have z := (commutator_eq_bot G).symm.trans h
  have eq := congrArg (fun K : Subgroup G => Nat.card K) z
  rw [Subgroup.card_top,Subgroup.card_bot] at eq
  exact eq.symm

theorem tiny (h : commutator G = ⊤) [Finite X] (bound : Nat.card X ≤ 3)
    (f : G →* Perm X) (g : G) : f g = 1 := by
  classical
  let _ := Fintype.ofFinite X
  have d : Nat.card f.range ∣ 6 := by
    apply dvd_trans (Subgroup.card_subgroup_dvd_card f.range)
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]
    rw [Nat.card_eq_fintype_card] at bound
    exact Nat.factorial_dvd_factorial bound
  have eq := f.range.eq_bot_of_card_eq (trivial_six (image h f) d)
  have u : f g ∈ f.range := ⟨g,rfl⟩
  rw [eq,Subgroup.mem_bot] at u
  exact u

theorem not_nine (h : commutator G = ⊤) [Finite G] (e : Nat.card G = 9) : False := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g,o⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [e]; decide)
  let A := Subgroup.zpowers g
  have c : Nat.card A = 3 := by rw [show A = Subgroup.zpowers g from rfl,Nat.card_zpowers,o]
  have eq := Subgroup.card_eq_card_quotient_mul_card_subgroup A
  rw [c,e] at eq
  have sz : Nat.card (G ⧸ A) = 3 := by omega
  have sub : Subsingleton (G ⧸ A) := by
    constructor
    intro x y
    obtain ⟨a,yes⟩ := MulAction.exists_smul_eq G x y
    have w := tiny h sz.le (MulAction.toPermHom G (G ⧸ A)) a
    exact (congrArg (fun t : Perm (G ⧸ A) => t x) w).symm.trans yes
  have nt : Nontrivial (G ⧸ A) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,y,ne⟩ := nt.exists_pair_ne
  exact ne (sub.elim x y)

theorem not_eighteen (h : commutator G = ⊤) [Finite G]
    (d : 9 ∣ Nat.card G) (b : Nat.card G ≤ 18) : False := by
  have pos := Nat.card_pos (α := G)
  have even : Nat.card G % 4 ≠ 2 := not_two h
  exact not_nine h (by omega)

end Book.PerfectSmall

/-! ## PerfectPairs -/

/-!
# Perfect transitive groups on nine points have no invariant 2-regular graph

The pointwise stabilizers of adjacent closed neighbourhoods agree.
Their classes have at least three vertices each, and a perfect group acts
trivially on at most three classes. Thus one directed edge determines
the whole automorphism, which gives an impossible bound of eighteen.
-/

namespace Book.PerfectSmall
open Equiv Finset
variable {X : Type} [Fintype X] {G : Subgroup (Perm X)}

private theorem few_values {Y : Type} (n : Fintype.card X = 9)
    (f : X → Y) (many : ∀ x, ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f y=f x ∧ f z=f x) :
    Nat.card (Set.range f) ≤ 3 := by
  classical
  let I := Set.range f
  let _ : Fintype I := Fintype.ofFinite I
  let proj (x : X) : I := ⟨f x,x,rfl⟩
  have per (i : I) : 3 ≤ Fintype.card {x : X // proj x=i} := by
    obtain ⟨x,h⟩ := i.property
    obtain ⟨y,z,xy,xz,yz,e,j⟩ := many x
    have hf : ({x,y,z} : Finset X) ⊆ univ.filter (fun a => proj a = i) := by
      intro a ma
      refine mem_filter.mpr ⟨mem_univ _,Subtype.ext ?_⟩
      change f a = i.val
      simp only [mem_insert,mem_singleton] at ma
      rcases ma with rfl|rfl|rfl <;> exact (by first | exact h | exact e.trans h | exact j.trans h)
    rw [Fintype.card_subtype]
    simpa [xy,xz,yz] using card_le_card hf
  have t := Fintype.card_congr (Equiv.sigmaFiberEquiv proj)
  rw [Fintype.card_sigma,n] at t
  have l := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_const,card_univ,smul_eq_mul,t] at l
  change Nat.card I ≤ 3
  rw [Nat.card_eq_fintype_card]
  omega

private theorem fixed_values {Y : Type} (n : Fintype.card X = 9) (h : commutator G = ⊤)
    (tr : ∀ x y : X, ∃ g : G, g.val x=y) (f : X → Y)
    (many : ∀ x, ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f y=f x ∧ f z=f x)
    (same : ∀ (g : G) x y, f x=f y → f (g.val x) = f (g.val y)) :
    ∀ x y, f x=f y := by
  classical
  let I := Set.range f
  let proj (x : X) : I := ⟨f x,x,rfl⟩
  let rep (i : I) := i.property.choose
  have onto (i : I) : proj (rep i) = i := Subtype.ext i.property.choose_spec
  let act (g : G) (i : I) := proj (g.val (rep i))
  have ev (g : G) (x : X) : act g (proj x) = proj (g.val x) :=
    Subtype.ext (same _ _ _ (proj x).property.choose_spec)
  let step (g : G) : Perm I := {
    toFun := act g
    invFun := act g⁻¹
    left_inv := by
      intro i
      change act g⁻¹ (proj (g.val (rep i))) = i
      rw [ev]
      simpa using onto i
    right_inv := by
      intro i
      change act g (proj ((g⁻¹).val (rep i))) = i
      rw [ev]
      simpa using onto i }
  let action : G →* Perm I := {
    toFun := step
    map_one' := Perm.ext (fun i => onto i)
    map_mul' := by
      intro a b
      apply Perm.ext
      intro i
      exact (ev a (b.val (rep i))).symm }
  intro x y
  obtain ⟨g,rfl⟩ := tr x y
  have eq := tiny h (few_values n f many) action g
  have q : act g (proj x) = proj x := congrArg (fun t : Perm I => t (proj x)) eq
  rw [ev] at q
  exact congrArg Subtype.val q.symm

set_option maxHeartbeats 500000 in
theorem no_pairs (n : Fintype.card X = 9) (h : commutator G = ⊤)
    (tr : ∀ x y : X, ∃ g : G, g.val x=y) (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (ne : ∀ x y, R x y → x ≠ y)
    (deg : ∀ x, ∃ y z, y ≠ z ∧ ∀ u, R x u ↔ u=y ∨ u=z)
    (keep : ∀ (g : G) x y, R x y → R (g.val x) (g.val y)) : False := by
  classical
  choose u v diff pair using deg
  let K (x : X) : Set G := {a | a.val x=x ∧ ∀ y, R x y → a.val y=y}
  have neigh (x y : X) (e : R x y) (a : G) (fx : a.val x=x) (fy : a.val y=y) :
      a ∈ K x := by
    refine ⟨fx,?_⟩
    intro z l
    have t := keep a x z l
    rw [fx] at t
    have same : a.val z=y ↔ z=y := by
      constructor
      · exact fun k => a.val.injective (k.trans fy.symm)
      rintro rfl
      exact fy
    have w := (pair x _).mp e
    have q := (pair x _).mp l
    have r := (pair x _).mp t
    grind
  have link (x y : X) (e : R x y) : K x=K y := by
    ext a
    exact ⟨fun b => neigh _ _ (sym _ _ e) a (b.2 y e) b.1,
      fun b => neigh _ _ e a (b.2 x (sym _ _ e)) b.1⟩
  have many (x : X) : ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ K y=K x ∧ K z=K x := by
    have a := (pair x (u x)).mpr (Or.inl rfl)
    have b := (pair x (v x)).mpr (Or.inr rfl)
    exact ⟨u x,v x,ne _ _ a,ne _ _ b,diff x,(link _ _ a).symm,(link _ _ b).symm⟩
  have conj (g a : G) (x : X) : a ∈ K (g.val x) ↔ g⁻¹*a*g ∈ K x := by
    have test (y : X) : (g⁻¹*a*g).val y = y ↔ a.val (g.val y) = g.val y := by
      change (g.val⁻¹ * a.val * g.val) y = y ↔ _
      rw [Perm.mul_apply,Perm.mul_apply]
      exact Equiv.symm_apply_eq g.val
    constructor
    · rintro ⟨f,m⟩
      exact ⟨(test x).mpr f,fun y e => (test y).mpr (m _ (keep g x y e))⟩
    rintro ⟨f,m⟩
    refine ⟨(test x).mp f,?_⟩
    intro y e
    obtain ⟨z,rfl⟩ := g.val.surjective y
    apply (test z).mp
    exact m _ (by simpa using keep g⁻¹ _ _ e)
  have same (g : G) (x y : X) (e : K x=K y) : K (g.val x) = K (g.val y) := by
    ext a
    rw [conj,conj,e]
  have flat := fixed_values n h tr K many same
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have adj := (pair x (u x)).mpr (Or.inl rfl)
  let mark (a : G) := (a.val x,decide (a.val (u x) = u (a.val x)))
  have inj : Function.Injective mark := by
    intro a b eq
    have xx : a.val x = b.val x := congrArg Prod.fst eq
    have yy : a.val (u x) = b.val (u x) := by
      have k := congrArg Prod.snd eq
      have l := (pair _ _).mp (keep a _ _ adj)
      have r := (pair _ _).mp (keep b _ _ adj)
      simp only [mark,xx,decide_eq_decide] at k
      rw [xx] at l
      grind
    have fixes (z : X) (p : a.val z=b.val z) : (b⁻¹*a).val z=z := by
      change (b.val⁻¹ * a.val) z=z
      simp [p]
    have t := neigh _ _ adj (b⁻¹*a) (fixes _ xx) (fixes _ yy)
    have one : b⁻¹*a=1 := by
      apply Subtype.ext
      apply Perm.ext
      intro z
      rw [flat x z] at t
      exact t.1
    exact (inv_mul_eq_one.mp one).symm
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,n,Fintype.card_bool,← Nat.card_eq_fintype_card] at bound
  have v : MulAction.orbit G x = Set.univ := Set.eq_univ_iff_forall.mpr fun y => tr x y
  have t := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [v,Fintype.card_setUniv,n,← Nat.card_eq_fintype_card (α := G)] at t
  exact not_eighteen h ⟨_,t.symm⟩ bound

end Book.PerfectSmall

/-! ## PerfectCross -/

/-!
# A 3-regular nine-by-nine bipartite graph

The intersections of the triples in one part have off-diagonal row sum
six. If any pair meets twice then the relation of meeting at least twice
has degree two. Otherwise the relation of disjointness has degree two.
A perfect group cannot act transitively on that part.
-/

namespace Book.PerfectSmall
open Equiv Finset
variable {X : Type} [Fintype X] {G : Subgroup (Perm X)}

private theorem sparse (n : Fintype.card X=9) (h : commutator G = ⊤)
    (tr : ∀ x y : X, ∃ g : G, g.val x=y) (R : X → X → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (ne : ∀ x y, R x y → x ≠ y)
    (keep : ∀ (g : G) x y, R (g.val x) (g.val y) ↔ R x y)
    (x : X) (small : 0 < ∑ y, (if R x y then 1 else 0 : ℕ) ∧
      ∑ y, (if R x y then 1 else 0 : ℕ) ≤ 3) : False := by
  classical
  let d (i : X) : ℕ := ∑ j, if R i j then 1 else 0
  have reg (i : X) : d i = d x := by
    obtain ⟨g,rfl⟩ := tr i x
    apply Fintype.sum_equiv g.val
    intro j
    simp only [keep]
  let label := Fintype.equivFin X
  let up (i j : X) : ℕ := if R i j ∧ label i < label j then 1 else 0
  have both (i j : X) : (if R i j then 1 else 0 : ℕ) = up i j + up j i := by
    by_cases e : R i j
    · have p := label.injective.ne (ne _ _ e)
      rcases lt_or_gt_of_ne p with w|w
      · simp [up,e,w,not_lt_of_ge w.le]
      · simp [up,e,sym i j e,w,not_lt_of_ge w.le]
    simp [up,e,show ¬R j i from mt (sym j i) e]
  have par : 9 * d x = 2 * (∑ i, ∑ j, up i j) := by
    calc
      _ = ∑ i, d i := by simp [reg,n]
      _ = (∑ i, ∑ j, up i j) + ∑ i, ∑ j, up j i := by
        simp only [d,both,sum_add_distrib]
      _ = _ := by rw [sum_comm (f := fun i j => up j i),two_mul]
  change 0 < d x ∧ d x ≤ 3 at small
  have two : d x = 2 := by omega
  apply no_pairs n h tr R sym ne _ (fun a i j => (keep a i j).mpr)
  intro i
  have k : (univ.filter (R i)).card = 2 := by simpa [d] using (reg i).trans two
  obtain ⟨a,b,w,e⟩ := card_eq_two.mp k
  refine ⟨a,b,w,fun y => ?_⟩
  have q := congrArg (fun t : Finset X => y ∈ t) e
  simpa using q.to_iff

private theorem weighted [DecidableEq X] (n : Fintype.card X=9) (h : commutator G = ⊤)
    (tr : ∀ x y : X, ∃ g : G, g.val x=y) (w : X → X → ℕ)
    (sym : ∀ x y, w x y=w y x) (diag : ∀ x, w x x=3)
    (sum : ∀ x, ∑ y, w x y = 9) (keep : ∀ (g : G) x y, w (g.val x) (g.val y) = w x y) :
    False := by
  by_cases high : ∃ x y, x ≠ y ∧ 2 ≤ w x y
  · obtain ⟨x,y,e,t⟩ := high
    apply sparse n h tr (fun i j => i ≠ j ∧ 2 ≤ w i j)
      (fun i j u => ⟨u.1.symm,by rw [sym]; exact u.2⟩) (fun _ _ u => u.1)
      (fun a i j => by simp [keep]) x
    constructor
    · have p : y ∈ univ.filter (fun j => x ≠ j ∧ 2 ≤ w x j) :=
        mem_filter.mpr ⟨mem_univ _,e,t⟩
      simpa using card_pos.mpr ⟨y,p⟩
    have pt (j : X) :
        2 * (if x ≠ j ∧ 2 ≤ w x j then 1 else 0 : ℕ) + (if j=x then 3 else 0) ≤ w x j := by
      by_cases u : j=x
      · subst j
        simp [diag]
      split <;> omega
    have z := sum_le_sum (s := univ) (fun j _ => pt j)
    rw [sum_add_distrib,← mul_sum,sum,sum_ite_eq'] at z
    simp only [mem_univ,↓reduceIte] at z
    omega
  push Not at high
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  apply sparse n h tr (fun i j => w i j = 0)
    (fun i j u => by rw [sym]; exact u)
    (fun i j u => by intro e; subst j; rw [diag] at u; contradiction)
    (fun a i j => by rw [keep]) x
  have pt (j : X) :
      (if w x j = 0 then 1 else 0 : ℕ) + w x j = 1 + (if j=x then 2 else 0) := by
    by_cases e : j=x
    · subst j
      simp [diag]
    have := high x j (Ne.symm e)
    split <;> omega
  have z := sum_congr (s₁ := univ) rfl (fun j _ => pt j)
  rw [sum_add_distrib,sum,sum_add_distrib,sum_const,card_univ,n,sum_ite_eq'] at z
  simp only [nsmul_eq_mul,mem_univ,↓reduceIte] at z
  omega

variable {Y D : Type} [Fintype Y] [Group D]

theorem triples (n : Fintype.card X=9) (h : commutator D = ⊤)
    (f : D →* Perm X) (tr : ∀ x y : X, ∃ g : D, f g x=y)
    (a : X → Y → ℕ) (bit : ∀ i j, a i j=0 ∨ a i j=1)
    (row : ∀ i, ∑ j, a i j=3) (col : ∀ j, ∑ i, a i j=3)
    (keep : ∀ g : D, ∃ e : Perm Y, ∀ i j, a (f g i) (e j)=a i j) : False := by
  classical
  let w (i k : X) := ∑ j, a i j * a k j
  have tra (i j : X) : ∃ g : f.range, g.val i=j := by
    obtain ⟨g,e⟩ := tr i j
    exact ⟨⟨f g,g,rfl⟩,e⟩
  apply weighted n (image h f) tra w
  · exact fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _)
  · intro i
    have one (j : Y) : a i j * a i j = a i j := by
      rcases bit i j with t|t <;> rw [t]
    simp only [w,one,row]
  · intro i
    unfold w
    rw [sum_comm]
    simp only [← mul_sum,col,← sum_mul,row]
    decide
  rintro ⟨_,g,rfl⟩ i k
  obtain ⟨e,t⟩ := keep g
  symm
  apply Fintype.sum_equiv e
  intro j
  exact (congrArg₂ (· * ·) (t i j) (t k j)).symm

theorem signs (n : Fintype.card X=9) (m : Fintype.card Y=9) (h : commutator D = ⊤)
    (f : D →* Perm X) (tr : ∀ x y : X, ∃ g : D, f g x=y)
    (a : X → Y → ℤ) (bit : ∀ i j, Sign (a i j))
    (row : ∀ i, ∑ j, a i j=3) (col : ∀ j, ∑ i, a i j=3)
    (keep : ∀ g : D, ∃ e : Perm Y, ∀ i j, a (f g i) (e j)=a i j) : False := by
  let b (i : X) (j : Y) : ℕ := if a i j = 1 then 0 else 1
  have entry (i : X) (j : Y) : a i j = 1 - 2 * (b i j : ℤ) := by
    rcases bit i j with t|t <;> norm_num [b,t]
  apply triples n h f tr b
  · intro i j
    unfold b
    split <;> simp
  · intro i
    have z := row i
    simp only [entry, sum_sub_distrib,← mul_sum,sum_const,card_univ,m,
      nsmul_eq_mul,mul_one,← Nat.cast_sum] at z
    omega
  · intro j
    have z := col j
    simp only [entry, sum_sub_distrib,← mul_sum,sum_const,card_univ,n,
      nsmul_eq_mul,mul_one,← Nat.cast_sum] at z
    omega
  intro g
  obtain ⟨e,u⟩ := keep g
  exact ⟨e,fun _ _ => by simp [b,u]⟩

end Book.PerfectSmall

/-! ## ConfCyclicQuotient -/

/-!
# Cyclic quotients of a conference graph

At order p d², equal parts of size d² with quotient constant on cyclic
differences have exactly the quotient ±d times the Paley matrix on p points.
The cancellation takes place over the integers.
-/

namespace Book.ConfPrime
open Finset PrimeCycle
variable {p d : ℕ} [hp : Fact p.Prime]

private theorem unique (a b : Seq p) (sa : ∑ t, a t = 0) (sb : ∑ t, b t = 0)
    (equal : conv a a = conv b b) : a=b ∨ a= -b := by
  have lin (x y z : Seq p) : conv (x+y) z = conv x z + conv y z := by
    funext i
    simp [conv,add_mul,sum_add_distrib]
  have k : conv (a+b) (a-b) = 0 := by
    rw [conv_sub,lin,lin,conv_comm b a,equal]
    abel
  by_cases e : flat (a-b)
  · exact Or.inl (sub_eq_zero.mp (flat_zero e (by simp [sum_sub_distrib,sa,sb])))
  have t := cancel_sum k e (by simp [sum_add_distrib,sa,sb])
  exact Or.inr (eq_neg_of_add_eq_zero_left t)

private theorem conv_entry (a : Seq p) (t : ZMod p) :
    conv a a t = ∑ k, a (t-k) * a (k-0) := by
  unfold conv
  exact sum_congr rfl fun i _ => by rw [sub_zero,mul_comm]

variable {X J : Type} [Fintype X] [Fintype J] {S : X → X → ℤ}
    {e : ZMod p × J ≃ X} {Q : ZMod p → ZMod p → ℤ}

theorem Partition.cyclic (s : Conference S) (t : Partition S e Q)
    (x : J) (size : Fintype.card X = p*d^2) (part : Fintype.card J = d^2)
    (mod4 : p%4 = 1) (shift : ∀ i j, Q i j = Q (i-j) 0) :
    (∀ i j, Q i j = (d:ℤ) * paley i j) ∨ (∀ i j, Q i j = -(d:ℤ) * paley i j) := by
  classical
  let a : Seq p := fun i => Q i 0
  let b : Seq p := fun i => (d:ℤ) * paley i 0
  have Pa := paley_conference (F := ZMod p) (by rw [ZMod.card]; exact mod4)
  have af (i j) : a (i-j) = Q i j := (shift i j).symm
  have bf (i j) : b (i-j) = (d:ℤ) * paley i j := by simp [b,paley]
  have sa : ∑ i, a i = 0 := by
    unfold a
    simp_rw [t.symm s x _ 0]
    exact t.balanced s x 0
  have sb : ∑ i, b i = 0 := by
    unfold b
    rw [← mul_sum]
    simp_rw [Pa.valid.1 _ 0]
    rw [show ∑ i : ZMod p, paley 0 i = 0 from Pa.balanced _,mul_zero]
  have equal : conv a a = conv b b := by
    funext i
    rw [conv_entry,conv_entry]
    simp only [af,bf]
    have right : (∑ k, (d:ℤ) * paley i k * (d * paley k (0:ZMod p))) =
        (d:ℤ)^2 * dot paley i 0 := by
      rw [dot,mul_sum]
      exact sum_congr rfl fun k _ => by rw [Pa.valid.1 k 0]; ring
    rw [t.square s x,right,size,part]
    by_cases h : i=0
    · subst i
      rw [ite_eq_left rfl,square_diag Pa.valid Pa.diag,ZMod.card]
      push_cast
      ring
    rw [ite_eq_right h,Pa.corr _ _ h]
    push_cast
    ring
  rcases unique a b sa sb equal with h|h
  · exact Or.inl (fun i j => by rw [← af,h,bf])
  exact Or.inr (fun i j => by rw [← af,h,Pi.neg_apply,bf,neg_mul])

end Book.ConfPrime

/-! ## ConfOrbitPartition -/

/-!
# Coordinates for a large prime cycle acting on normal-subgroup orbits

A normal subgroup acts inside the parts, with a possibly different
permutation representation in each part.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {X I J : Type} {G : Subgroup (Perm X)} {A : Subgroup G}
    {p : ℕ} [hp : Fact p.Prime] {g : G}

structure LayerAction (A : Subgroup G) (e : I × J ≃ X) (f : I → A →* Perm J) : Prop where
  trans : ∀ i x y, ∃ a : A, f i a x = y
  act : ∀ i (a : A) x, a.val.val (e (i,x)) = e (i,f i a x)

private theorem normal_orbit (norm : A.Normal) (h : G) (x y : X) :
    h.val y ∈ MulAction.orbit A (h.val x) ↔ y ∈ MulAction.orbit A x := by
  constructor
  · rintro ⟨a,u⟩
    refine ⟨⟨h⁻¹*a.val*h,?_⟩,?_⟩
    · simpa using norm.conj_mem a.val a.property h⁻¹
    change (h.val⁻¹ * a.val.val * h.val) x = y
    change a.val.val (h.val x) = h.val y at u
    rw [Perm.mul_apply,Perm.mul_apply,u]
    simp
  rintro ⟨a,rfl⟩
  refine ⟨⟨h*a.val*h⁻¹,norm.conj_mem a.val a.property h⟩,?_⟩
  change (h.val * a.val.val * h.val⁻¹) (h.val x) = h.val (a.val.val x)
  simp

theorem orbit_chart [Fintype X] (norm : A.Normal)
    (o : orderOf g.val=p) (free : ∀ x, g.val x ≠ x) (x : X)
    (size : Fintype.card X = p * Nat.card (MulAction.orbit A x))
    (small : Nat.card (MulAction.orbit A x) < p) :
    ∃ (e : ZMod p × MulAction.orbit A x ≃ X) (f : ZMod p → A →* Perm (MulAction.orbit A x)),
      LayerAction A e f ∧ ∀ i y, e (i,y) = move g.val i y.val := by
  classical
  let B := MulAction.orbit A x
  let v (z : ZMod p × ↥B) := move g.val z.1 z.2.val
  have sep {y z : ↥B} {i : ZMod p} (d : move g.val i y.val = z.val) : i = 0 := by
    by_contra ne
    let k := (g.val)^i.val
    have pow : k^p = 1 := by
      unfold k
      rw [pow_right_comm,show g.val^p=1 by rw [← o,pow_orderOf_eq_one],one_pow]
    have none (b : X) : k b ≠ b := by
      intro h
      exact ne (move_injective o (free b) (h.trans (move_zero g.val b).symm))
    have card : B.toFinset.card < p := by
      rw [Set.toFinset_card,← Nat.card_eq_fintype_card]
      exact small
    have st (a : X) : k a ∈ B.toFinset ↔ a ∈ B.toFinset := by
      rw [Set.mem_toFinset,Set.mem_toFinset]
      have ey : MulAction.orbit A y.val = B := MulAction.orbit_eq_iff.mpr y.property
      have ez : MulAction.orbit A (k y.val) = B := by
        rw [show k y.val=z.val from d]
        exact MulAction.orbit_eq_iff.mpr z.property
      have w := normal_orbit norm (g^i.val) y.val a
      change k a ∈ MulAction.orbit A (k y.val) ↔ a ∈ MulAction.orbit A y.val at w
      rwa [ey,ez] at w
    have dv := subset_dvd k pow B.toFinset st (fun b _ => none b)
    exact (Nat.le_of_dvd (card_pos.mpr ⟨y.val,Set.mem_toFinset.mpr y.property⟩) dv).not_gt card
  have inj : Function.Injective v := by
    rintro ⟨i,y⟩ ⟨j,z⟩ h
    change move g.val i y.val = move g.val j z.val at h
    have a : i=j := sub_eq_zero.mp (sep (y := y) (z := z) (i := i-j) (by
      rw [sub_eq_add_neg,add_comm,move_add o,h,← move_add o,neg_add_cancel,move_zero]))
    subst j
    exact Prod.ext rfl (Subtype.ext ((g.val^i.val).injective h))
  have cnt : Fintype.card (ZMod p × ↥B) = Fintype.card X := by
    rw [Fintype.card_prod,ZMod.card,← Nat.card_eq_fintype_card (α := ↥B)]
    exact size.symm
  let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨inj,cnt⟩)
  let c (i : ZMod p) : MulAut A := A.normalizerMonoidHom
    ⟨(g^i.val)⁻¹,by rw [Subgroup.normalizer_eq_top_iff.mpr norm]; exact Subgroup.mem_top _⟩
  let f (i : ZMod p) := (MulAction.toPermHom A ↥B).comp (c i).toMonoidHom
  refine ⟨e,f,⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro i y z
    obtain ⟨a,w⟩ := MulAction.exists_smul_eq A y z
    obtain ⟨b,rfl⟩ := (c i).surjective a
    exact ⟨b,w⟩
  intro i a y
  change a.val.val ((g.val^i.val) y.val) =
    (g.val^i.val) (((g.val^i.val)⁻¹*a.val.val*((g.val^i.val)⁻¹)⁻¹) y.val)
  simp

variable [Fintype X] [Fintype I] [Fintype J] {S : X → X → ℤ}

omit [Fintype X] [Fintype I] in
theorem LayerAction.partition {e : I × J ≃ X} {f : I → A →* Perm J}
    (l : LayerAction A e f) (res : ∀ a : A, preserves S a.val.val) (x : J) :
    Partition S e (fun i j => ∑ u, S (e (i,x)) (e (j,u))) := by
  constructor
  intro i j y
  obtain ⟨a,h⟩ := l.trans i y x
  apply Fintype.sum_equiv (f j a)
  intro z
  have t := res a (e (i,y)) (e (j,z))
  rw [l.act,l.act,h] at t
  exact t.symm

omit [Fintype X] in
theorem orbit_shift {e : ZMod p × J ≃ X}
    (o : orderOf g.val=p) (a : preserves S g.val)
    (x : J) (u : J → X) (form : ∀ i y, e (i,y) = move g.val i (u y))
    (i j : ZMod p) :
    (∑ t, S (e (i,x)) (e (j,t))) = ∑ t, S (e (i-j,x)) (e (0,t)) := by
  refine sum_congr rfl fun t _ => ?_
  have eq := a.pow (-j).val (e (i,x)) (e (j,t))
  change S (move g.val (-j) (e (i,x))) (move g.val (-j) (e (j,t))) = _ at eq
  simp only [form,← move_add o,neg_add_cancel,show -j + i = i-j by abel] at eq
  simpa only [form] using eq.symm

end Book.ConfPrime

/-! ## KOrbitNine -/

/-!
# Excluding normal orbits of sizes three and nine

An invariant normal subgroup contains a perfect normal subgroup unless
it contains a nontrivial abelian normal subgroup. A perfect transitive
action is impossible on three points, and on nine points it is incompatible
with the cross-block signs forced by the large prime cycle.
-/

namespace Book.ConfPrime
open Equiv PrimeCycle Finset
variable {X : Type} [Fintype X] {S : X → X → ℤ} {G : Subgroup (Perm X)}

theorem perfect_inside (size : Fintype.card X=261) (s : Conference S)
    (a : Acts S G) (N : Subgroup G) (norm : N.Normal) (ne : N ≠ ⊥) :
    ∃ A : Subgroup G, A ≤ N ∧ A.Normal ∧ A ≠ ⊥ ∧ commutator A = ⊤ := by
  classical
  have sub : ⁅N,N⁆ ≤ N := Subgroup.commutator_le_of_le le_rfl le_rfl
  by_cases e : ⁅N,N⁆ = N
  · refine ⟨N,le_rfl,norm,ne,?_⟩
    rw [← Subgroup.map_subtype_inj,Subgroup.map_subtype_commutator,Subgroup.map_top,
      Subgroup.range_subtype,e]
  have nz : ⁅N,N⁆ ≠ ⊥ := by
    intro z
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at z
    exact ne (no_abelian_normal size s a N norm (fun x y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp (z y.property) x.val x.property)))
  have smaller : Nat.card ↥⁅N,N⁆ < Nat.card N :=
    lt_of_not_ge (fun ge => e (Subgroup.eq_of_le_of_card_ge sub ge))
  let _ : N.Normal := norm
  obtain ⟨A,h,m,k,w⟩ := perfect_inside size s a ⁅N,N⁆ inferInstance nz
  exact ⟨A,h.trans sub,m,k,w⟩
termination_by Nat.card N
decreasing_by exact smaller

set_option maxHeartbeats 500000 in
theorem no_perfect_nine (size : Fintype.card X=261) (s : Conference S)
    (a : Acts S G) (A : Subgroup G) (norm : A.Normal) (perfect : commutator A = ⊤)
    (x : X) (card : Nat.card (MulAction.orbit A x) = 9) : False := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨g,o⟩ := exists_prime_orderOf_dvd_card' (G := G) 29
    (dvd_trans (by rw [size]; decide) (a.divides x))
  have ord : orderOf g.val = 29 := by simpa using o
  have free := ConfPrime.free (r := 9) s (a.keep g) ord size (by decide)
  obtain ⟨e,f,h,form⟩ := orbit_chart norm ord free x (by omega) (by omega)
  let Y := MulAction.orbit A x
  have m : Fintype.card ↥Y=9 := Nat.card_eq_fintype_card.symm.trans card
  let base : ↥Y := ⟨x,MulAction.mem_orbit_self x⟩
  let Q (i j : ZMod 29) := ∑ t : ↥Y, S (e (i,base)) (e (j,t))
  have part : Partition S e Q := h.partition (fun b => a.keep b.val) base
  have cyclic := part.cyclic (d := 3) s base size m (by decide)
    (orbit_shift ord (a.keep g) base Subtype.val form)
  have pal := paley_conference (F := ZMod 29) (by rw [ZMod.card])
  obtain ⟨r,sr,qr⟩ : ∃ r : ℤ, Sign r ∧ r * Q 0 1=3 := by
    rcases cyclic with t|t <;> rcases pal.valid.2 0 1 zero_ne_one with u|u
    · exact ⟨-1,Or.inl rfl,by rw [t,u]; decide⟩
    · exact ⟨1,Or.inr rfl,by rw [t,u]; decide⟩
    · exact ⟨1,Or.inr rfl,by rw [t,u]; decide⟩
    · exact ⟨-1,Or.inl rfl,by rw [t,u]; decide⟩
  let B (i j : ↥Y) := r * S (e (0,i)) (e (1,j))
  apply PerfectSmall.signs m m perfect (f 0) (h.trans 0) B
  · intro i j
    have ne : e (0,i) ≠ e (1,j) := e.injective.ne (by simp)
    rcases sr with w|w <;> rcases s.valid.2 _ _ ne with z|z <;>
      simp [B,w,z,Sign]
  · intro i
    unfold B
    rw [← mul_sum,part.sum,qr]
  · intro j
    unfold B
    rw [← mul_sum]
    simp_rw [s.valid.1 _ (e (1,j))]
    rw [part.sum,part.symm s base 1 0,qr]
  intro u
  refine ⟨f 1 u,fun i j => ?_⟩
  unfold B
  rw [← h.act,← h.act,a.keep u.val]

theorem normal_orbit_large (size : Fintype.card X = 261) (s : Conference S)
    (a : Acts S G) (N : Subgroup G) (norm : N.Normal) (ne : N ≠ ⊥) (x : X) :
    9 < Nat.card (MulAction.orbit N x) := by
  classical
  obtain ⟨A,sub,n,k,h⟩ := perfect_inside size s a N norm ne
  let d := Nat.card (MulAction.orbit A x)
  have all (y) : Nat.card (MulAction.orbit A y) = d :=
    OrbitLimit.same A n a.trans y x
  have big : 3 < d := by
    by_contra! small
    apply k
    apply eq_bot_iff.mpr
    intro u hu
    let v : A := ⟨u,hu⟩
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    apply Perm.ext
    intro y
    let F := MulAction.toPermHom A (MulAction.orbit A y)
    let b : MulAction.orbit A y := ⟨y,MulAction.mem_orbit_self y⟩
    have z := PerfectSmall.tiny h ((all y).le.trans small) F v
    exact congrArg (fun t : Perm (MulAction.orbit A y) => (t b).val) z
  have dsize : d ∣ 261 := by
    rw [← size,OrbitLimit.degree all]
    exact dvd_mul_left _ _
  have dl : 9 < d := by
    by_contra! small
    have eq : d = 9 := by
      interval_cases d <;> first | rfl | contradiction
    exact no_perfect_nine size s a A n h x eq
  have less : MulAction.orbit A x ⊆ MulAction.orbit N x := by
    rintro y ⟨b,rfl⟩
    exact ⟨⟨b.val,sub b.property⟩,rfl⟩
  exact lt_of_lt_of_le dl (Nat.card_le_card_of_injective (Set.inclusion less)
    (Set.inclusion_injective less))

end Book.ConfPrime
