import BookRamsey
import BookDistance
import BookPageAction

/-! ## MotionFixed -/

/-!
# Fixed and moved points of prime-power groups of colour symmetries

We keep the action arbitrary. All cardinal estimates below apply
even when no vertex transitivity is assumed.
-/

namespace Book.Motion
open Finset MulAction Degree PageParity

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
  {p : ℕ} [hp : Fact p.Prime] {c : X → X → Bool}

noncomputable def frozen (G X : Type) [Group G] [MulAction G X] [Fintype X] : Finset X := by
  classical
  exact (fixedPoints G X).toFinset

omit hp in
theorem fixed {x : X} : x ∈ frozen G X ↔ ∀ g : G, g • x = x := by
  classical
  simp only [frozen,Set.mem_toFinset,mem_fixedPoints]

theorem divides (pg : IsPGroup p G) (S : Finset X) (no : ∀ i ∈ S, i ∉ frozen G X)
    (stable : ∀ g : G, ∀ i ∈ S, g • i ∈ S) : p ∣ S.card := by
  classical
  let _ : MulAction G (↥S) :=
    { smul := fun g i => ⟨g • i.val,stable g i.val i.property⟩
      one_smul := fun i => Subtype.ext (one_smul G i.val)
      mul_smul := fun g h i => Subtype.ext (mul_smul g h i.val) }
  have z : IsEmpty (fixedPoints G (↥S)) := by
    refine ⟨fun i => no i.val.val i.val.property (fixed.mpr fun g => ?_)⟩
    exact congrArg Subtype.val (mem_fixedPoints.mp i.property g)
  have e := pg.card_modEq_card_fixedPoints (↥S)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_of_isEmpty] at e
  exact Nat.modEq_zero_iff_dvd.mp e

omit hp in
theorem moved_stays {x : X} (ne : x ∉ frozen G X) (g : G) : g • x ∉ frozen G X := by
  intro h
  have e := fixed.mp h g⁻¹
  rw [inv_smul_smul] at e
  exact ne (e.symm ▸ h)

theorem orbit_lower (pg : IsPGroup p G) {x : X} (ne : x ∉ frozen G X) :
    p ≤ (orbit G x).ncard := by
  classical
  let S := (orbit G x).toFinset
  have mem (i : X) : i ∈ S ↔ i ∈ orbit G x := Set.mem_toFinset
  have h := divides pg S (by
    intro i hi
    obtain ⟨g,rfl⟩ := (mem _).mp hi
    exact moved_stays ne g) (by
    intro g i hi
    obtain ⟨b,rfl⟩ := (mem _).mp hi
    exact (mem _).mpr ⟨g*b,mul_smul g b _⟩)
  rw [Set.ncard_eq_toFinset_card']
  exact Nat.le_of_dvd (card_pos.mpr ⟨x,(mem x).mpr (mem_orbit_self _)⟩) h

variable [DecidableEq X]

theorem moved_dvd (pg : IsPGroup p G) : p ∣ ((frozen G X)ᶜ).card := by
  refine divides pg _ (fun i hi => mem_compl.mp hi) ?_
  exact fun g i hi => mem_compl.mpr (moved_stays (mem_compl.mp hi) g)

omit hp [DecidableEq X] in
theorem fixed_link (inv : Preserves G c) {i x : X}
    (hi : i ∈ frozen G X) (hx : x ∉ frozen G X) (g : G) :
    c i (g • x) = c i x := by
  have e := inv g i x (by rintro rfl; contradiction)
  rwa [fixed.mp hi g] at e

def traffic (c : X → X → Bool) (F : Finset X) (x : X) : Finset X :=
  (univ.filter fun i => x ≠ i ∧ c x i=true) ∩ Fᶜ

theorem blue_moves (pg : IsPGroup p G) (inv : Preserves G c)
    {x : X} (hx : x ∈ frozen G X) :
    p ∣ (traffic c (frozen G X) x).card ∧ (traffic c (frozen G X) x).card ≤ blue c x ∧
      blue c x < (traffic c (frozen G X) x).card + (frozen G X).card := by
  let S := univ.filter fun i => x ≠ i ∧ c x i = true
  let F := frozen G X
  have size : (S ∩ F).card < F.card := by
    apply card_lt_card
    refine ⟨inter_subset_right,fun h => ?_⟩
    have a := mem_inter.mp (h hx)
    exact (mem_filter.mp a.1).2.1 rfl
  refine ⟨divides pg (S ∩ Fᶜ) (fun i hi => mem_compl.mp (mem_inter.mp hi).2) ?_,?_,?_⟩
  · intro g i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    have h := mem_compl.mp b
    have t := moved_stays h g
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rintro e; exact t (e ▸ hx),
      (fixed_link inv hx h g).trans (mem_filter.mp a).2.2⟩,mem_compl.mpr t⟩
  · exact card_le_card inter_subset_left
  · change S.card < (S ∩ Fᶜ).card + F.card
    have a := card_sdiff_add_card_inter S F
    have e : S \ F = S ∩ Fᶜ := by ext; simp
    rw [e] at a
    omega

theorem blue_residue (pg : IsPGroup p G) (inv : Preserves G c)
    {x : X} (hx : x ∈ frozen G X) :
    ∃ j, p ∣ j ∧ j ≤ blue c x ∧ blue c x < j+(frozen G X).card := by
  exact ⟨_,blue_moves pg inv hx⟩

end Book.Motion

/-! ## MotionEnergy -/

/-!
# Two inequalities for a repeated rectangle

A set of r rows each with the same diagonal and with identical entries
on f other columns costs at least r² f in the squared norm of their sum.
The total squared diagonal is bounded by applying the same argument to
all rows and completing the square.
-/

namespace Book.Motion
open Degree Finset PageParity MulAction

variable {X : Type} [Fintype X] {A : X → X → ℤ} {k : ℤ}
variable (w : Window A k)
include w

theorem repeated (R F : Finset X) {d : ℤ} (pos : R.Nonempty)
    (flat : ∀ i ∈ R, A i i = d)
    (same : ∀ j ∈ F, ∃ b, Sign b ∧ ∀ i ∈ R, A j i = b) :
    (R.card:ℤ) * F.card ≤ (Fintype.card X:ℤ)-1+d^2 := by
  classical
  let a (i : X) : ℤ := if i ∈ R then 1 else 0
  have b := upper w a (fun i => by unfold a; split <;> decide)
  have cost : (∑ i, a i ^ 2 * ((Fintype.card X:ℤ)-1+A i i ^ 2)) =
      (R.card:ℤ) * ((Fintype.card X:ℤ)-1+d^2) := by
    simp only [a,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),ite_mul,one_mul,
      zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact (sum_congr rfl (fun i hi => by rw [flat i hi])).trans (by simp)
  have col (j : X) (hj : j ∈ F) : (mv A a j)^2 = (R.card:ℤ)^2 := by
    obtain ⟨z,hz,eq⟩ := same j hj
    have e : mv A a j = (R.card:ℤ)*z := by
      simp only [mv,a,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
      exact (sum_congr rfl eq).trans (by simp)
    rcases hz with rfl|rfl <;> rw [e] <;> ring
  have t := sum_le_sum_of_subset_of_nonneg (f:= fun x => (mv A a x)^2)
    (subset_univ F) (fun _ _ _ => sq_nonneg _)
  rw [sum_congr rfl col,sum_const,nsmul_eq_mul] at t
  rw [cost] at b
  have h : (0:ℤ)<R.card := by exact_mod_cast card_pos.mpr pos
  apply le_of_mul_le_mul_left _ h
  exact (show (R.card:ℤ)*((R.card:ℤ)*F.card) = (F.card:ℤ)*(R.card:ℤ)^2 by ring).le.trans
    (t.trans b)

theorem budget :
    11*(∑ i, (A i i)^2) ≤
      4*((Fintype.card X:ℤ)-1+15*k^2)*(Fintype.card X:ℤ) := by
  have a := upper w (fun _ => 1) (by simp)
  have e (i : X) : mv A (fun _ => 1) i = 2*A i i+k := by
    simpa only [mv,mul_one] using (show (∑ j, A i j) = 2*A i i + k from w.total i)
  simp only [e,one_pow,one_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at a
  have b (i : X) :
      15*(A i i)^2 ≤ 4*(2*A i i+k)^2 + 60*k^2 := by
    linarith only [sq_nonneg (A i i + 8*k)]
  have c := sum_le_sum (s:= univ) (fun i _ => b i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at c
  linarith only [a,c]

theorem collective (S : Finset X) (s : ℤ) (lb : ∀ i ∈ S, s ≤ (A i i)^2) :
    11*s*S.card ≤ 4*((Fintype.card X:ℤ)-1+15*k^2)*(Fintype.card X:ℤ) := by
  have a := sum_le_sum lb
  rw [sum_const,nsmul_eq_mul] at a
  have b := sum_le_sum_of_subset_of_nonneg (f:= fun i => (A i i)^2)
    (subset_univ S) (fun _ _ _ => sq_nonneg _)
  linarith only [a,b,budget w]

end Book.Motion

/-! ## MotionOrbit -/

/-!
# Estimating the number of fixed vertices using an orbit of moving vertices

This does not require regularity. A uniform estimate uses the absolute
diagonal bound, and a mean estimate uses all moving vertices at once.
-/

namespace Book.Motion
open Finset Degree MulAction PageParity

variable {G X : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
  {c : X → X → Bool} {k : ℤ} {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem diagonal (inv : Preserves G c) (k : ℤ) (x : X) (g : G) :
    offset c k (g • x) (g • x) = offset c k x x := by
  have f (y) : (if g • x = g • y then (0 : ℤ) else val (c (g • x) (g • y))) =
      if x = y then 0 else val (c x y) := by
    by_cases e : x=y
    · simp [e]
    · have t : g • x ≠ g • y := (MulAction.toPerm g).injective.ne e
      rw [ite_eq_right t,ite_eq_right e,inv g x y e]
  simp only [offset,ite_true]
  rw [← Equiv.sum_comp (MulAction.toPerm g) (fun y => if g • x=y then (0:ℤ) else val (c (g • x) y))]
  exact congrArg (· - k) (sum_congr rfl fun y _ => f y)

omit hp in
theorem orbit_cost (inv : Preserves G c) (w : Window (offset c k) k)
    {x : X} (ne : x ∉ frozen G X) :
    ((orbit G x).ncard:ℤ)*(frozen G X).card ≤ (Fintype.card X:ℤ)-1+(offset c k x x)^2 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  apply repeated w
  · exact ⟨x,Set.mem_toFinset.mpr (mem_orbit_self x)⟩
  · intro i hi
    obtain ⟨g,rfl⟩ := (show i ∈ orbit G x from Set.mem_toFinset.mp hi)
    exact diagonal inv k x g
  · intro j hj
    refine ⟨val (c j x),by cases c j x <;> unfold Sign val <;> decide,?_⟩
    intro i hi
    obtain ⟨g,rfl⟩ := (show i ∈ orbit G x from Set.mem_toFinset.mp hi)
    have m : j ≠ g • x := fun e => moved_stays ne g (e ▸ hj)
    rw [tint _ _ _ _ m,fixed_link inv hj ne g]

theorem pointwise (pg : IsPGroup p G) (inv : Preserves G c) (w : Window (offset c k) k)
    {x : X} (ne : x ∉ frozen G X) :
    (p:ℤ)*(frozen G X).card ≤ (Fintype.card X:ℤ)-1+(offset c k x x)^2 := by
  exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (orbit_lower pg ne)) (by positivity)).trans
    (orbit_cost inv w ne)

theorem overall (pg : IsPGroup p G) (inv : Preserves G c) (w : Window (offset c k) k) :
    11*((p:ℤ)*(frozen G X).card-((Fintype.card X:ℤ)-1))*((frozen G X)ᶜ).card ≤
      4*((Fintype.card X:ℤ)-1+15*k^2)*(Fintype.card X:ℤ) := by
  apply collective w
  intro i hi
  have h := pointwise pg inv w (mem_compl.mp hi)
  omega

end Book.Motion

/-! ## MotionCode -/

/-!
# A binary code on the moved vertices

Record the colours from each fixed vertex to all moving vertices.
For a given ordered pair of records, the number of coordinates
blue in the first and red in the second is divisible by p.
Counting over all ordered pairs gives a Plotkin-type bound.
-/

namespace Book.Motion
open Finset Degree MulAction PageParity BookPair

variable {X : Type} [Fintype X] [DecidableEq X] {c : X → X → Bool}

def code (c : X → X → Bool) (M : Finset X) (i j : X) : Finset X :=
  M.filter fun y => c i y=true ∧ c j y=false

omit [Fintype X] [DecidableEq X] in
theorem width (c : X → X → Bool) (F : Finset X) (u : X) :
    4 * (∑ i ∈ F, ∑ j ∈ F, (if c i u=true ∧ c j u=false then (1:ℤ) else 0))
      ≤ (F.card:ℤ)^2 := by
  let b (i : X) := if c i u then (1:ℤ) else 0
  have each (i j) : (if c i u=true ∧ c j u=false then (1:ℤ) else 0) = b i * (1-b j) := by
    unfold b
    cases c i u <;> cases c j u <;> decide
  simp only [each,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [sq_nonneg ((F.card:ℤ) - 2*∑ i ∈ F, b i)]

omit [Fintype X] [DecidableEq X] in
theorem plotkin (M F : Finset X) {d : ℕ}
    (h : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → d ≤ (code c M i j).card) :
    4*(F.card:ℤ)*(F.card-1:ℤ)*d ≤ (M.card:ℤ)*(F.card:ℤ)^2 := by
  classical
  have low (i : X) (hi : i ∈ F) :
      ((F.card:ℤ)-1)*d ≤ ∑ j ∈ F, ((code c M i j).card : ℤ) := by
    have a (j) (hj : j ∈ F) :
        (d:ℤ) - (if i=j then (d:ℤ) else 0) ≤ ((code c M i j).card:ℤ) := by
      by_cases ne : i=j
      · simp [ne]
      rw [ite_eq_right ne,sub_zero]
      exact_mod_cast h i hi j hj ne
    have t := sum_le_sum a
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,hi,ite_true] at t
    rw [sub_mul,one_mul]
    exact t
  have a := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at a
  have b := sum_le_sum (s := M) (fun u _ => width c F u)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at b
  have eq : (∑ i ∈ F, ∑ j ∈ F, ((code c M i j).card : ℤ)) =
      ∑ u ∈ M, ∑ i ∈ F, ∑ j ∈ F, (if c i u=true ∧ c j u=false then (1:ℤ) else 0) := by
    simp only [code,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm (s:=M)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq] at a
  linarith only [a,b]

variable {G : Type} [Group G] [MulAction G X] {p : ℕ} [hp : Fact p.Prime]

theorem code_dvd (pg : IsPGroup p G) (inv : Preserves G c)
    {i j : X} (a : i ∈ frozen G X) (b : j ∈ frozen G X) :
    p ∣ (code c (frozen G X)ᶜ i j).card := by
  apply divides pg
  · exact fun _ h => mem_compl.mp (mem_filter.mp h).1
  · intro g y hy
    obtain ⟨m,r,t⟩ := mem_filter.mp hy
    have u := mem_compl.mp m
    exact mem_filter.mpr ⟨mem_compl.mpr (moved_stays u g),
      (fixed_link inv a u g).trans r,(fixed_link inv b u g).trans t⟩

omit hp in
theorem code_size (F : Finset X) (i j : X) :
    (sector c true i j).card ≤ (code c Fᶜ i j).card + F.card := by
  have e : sector c true i j ⊆ code c Fᶜ i j ∪ F := by
    intro y hy
    by_cases a : y ∈ F
    · exact mem_union_right _ a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr a,(mem_sector.mp hy).2.2⟩)
  exact (card_le_card e).trans (card_union_le _ _)

end Book.Motion

/-! ## MotionCriteria -/

/-!
# Constraints in terms of just p and the number of fixed points
-/

namespace Book.Motion
open Degree PageParity Finset

/-- N vertices, shift k, diagonal limit d, blue degree interval [l,u].
The argument m is the number of moving vertices divided by p. -/
abbrev Test (N k d l u p m : ℕ) : Prop :=
  0 < m ∧ p*m ≤ N ∧
  (p:ℤ) * (↑(N-p*m):ℤ) ≤ (N:ℤ)-1+(d:ℤ)^2 ∧
  11*((p:ℤ)*(↑(N-p*m):ℤ)-((N:ℤ)-1))*(↑(p*m):ℤ) ≤
    4*((N:ℤ)-1+15*(k:ℤ)^2)*(N:ℤ) ∧
  (N-p*m = 0 ∨ l < p*(u/p)+(N-p*m))

variable {G X : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
  {c : X → X → Bool} {p : ℕ} [hp : Fact p.Prime]

theorem constraints (pg : IsPGroup p G) (inv : Preserves G c)
    (act : ∃ x, x ∉ frozen G X) {N k d l u : ℕ}
    (w : Window (offset c (k:ℤ)) (k:ℤ))
    (sz : Fintype.card X=N)
    (diag : ∀ i, -(d:ℤ) ≤ offset c (k:ℤ) i i ∧ offset c (k:ℤ) i i ≤ d)
    (deg : ∀ i, l ≤ blue c i ∧ blue c i ≤ u) :
    ∃ m, Test N k d l u p m ∧ (frozen G X).card = N-p*m := by
  obtain ⟨x,hx⟩ := act
  have non : ((frozen G X)ᶜ).Nonempty := ⟨x,mem_compl.mpr hx⟩
  obtain ⟨m,s⟩ := moved_dvd (X:=X) pg
  have t : (frozen G X).card ≤ N := by rw [← sz];exact card_le_univ _
  have n := card_pos.mpr non
  rw [s] at n
  have e := s
  rw [card_compl,sz] at e
  have fixed : (frozen G X).card=N-p*m := by omega
  refine ⟨m,⟨Nat.pos_of_mul_pos_left n,by omega,?_,?_,?_⟩,fixed⟩
  · rw [← fixed,← sz]
    have a := pointwise pg inv w hx
    have b := diag x
    exact a.trans (add_le_add_right (sq_le_sq' b.1 b.2) _)
  · rw [← fixed,← s,← sz]
    exact overall pg inv w
  · rw [← fixed]
    by_cases z : (frozen G X).card = 0
    · exact Or.inl z
    right
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
    obtain ⟨j,⟨a,rfl⟩,hj,jb⟩ := blue_residue pg inv hy
    obtain ⟨low,high⟩ := deg y
    have r : a ≤ u/p := (Nat.le_div_iff_mul_le hp.out.pos).mpr
      (by rw [Nat.mul_comm];exact hj.trans high)
    have ne := Nat.mul_le_mul_left p r
    omega

omit hp in
theorem no_eight_41 (pg : IsPGroup 41 G) (inv : Preserves G c) (sz : Fintype.card X = 254)
    (red : ¬ Contains c false 63) (b : ¬ Contains c true 64)
    (sym : ∀ i j, c i j = c j i) : (frozen G X).card ≠ 8 := by
  intro e
  have h : ∀ i ∈ frozen G X, ∀ j ∈ frozen G X, i ≠ j →
      82 ≤ (code c (frozen G X)ᶜ i j).card := by
    intro i hi j hj ne
    have p := sector_254 sym sz red b ne
    have u := code_size (c:=c) (frozen G X) i j
    let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
    have v := code_dvd pg inv hi hj
    omega
  have r := plotkin _ _ h
  rw [card_compl,e,sz] at r
  exact absurd r (by decide)

end Book.Motion

/-! ## MotionBalanced -/

/-!
# A stronger distance bound from balanced rows at the fixed vertices

The number of moving vertices adjacent in blue to a fixed vertex
is a multiple of p. If those links split evenly between the two
colours, the number of common moving neighbours in either colour
is the same. The colour of the edge joining the fixed vertices then
gives one bound for both numbers.
-/

namespace Book.Motion
open Finset Degree PageParity

variable {X : Type} [Fintype X] [DecidableEq X] {c : X → X → Bool}
  {F : Finset X} {i j : X} {a b : ℕ}

theorem traffic_mem (hi : i ∈ F) {x : X} :
    x ∈ traffic c F i ↔ x ∈ Fᶜ ∧ c i x = true := by
  have t : x ∈ Fᶜ → i ≠ x := fun h e => mem_compl.mp h (e ▸ hi)
  simp only [traffic,mem_inter,mem_filter,mem_univ,true_and]
  tauto

theorem blue_lower (bno : ¬ Contains c true b) (ne : i ≠ j) (col : c i j = true)
    (hi : i ∈ F) (hj : j ∈ F) :
    (traffic c F i).card < (code c Fᶜ i j).card + b := by
  let H := traffic c F i ∩ traffic c F j
  have lt : H.card < b := by
    by_contra! h
    obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin b) (s := H) (by simpa)
    refine bno ⟨i,j,ne,col,e,fun y => ?_⟩
    obtain ⟨m,n⟩ := mem_inter.mp (he ⟨y,rfl⟩)
    obtain ⟨_,t,p⟩ := mem_filter.mp (mem_inter.mp m).1
    obtain ⟨_,u,q⟩ := mem_filter.mp (mem_inter.mp n).1
    exact ⟨Ne.symm t,Ne.symm u,p,q⟩
  have diff : traffic c F i \ traffic c F j = code c Fᶜ i j := by
    ext x
    rw [mem_sdiff,traffic_mem hi,traffic_mem hj,code,mem_filter]
    cases c i x <;> cases c j x <;> simp
  have e := card_sdiff_add_card_inter (traffic c F i) (traffic c F j)
  rw [diff] at e
  unfold H at lt
  omega

theorem red_lower (rno : ¬ Contains c false a) (ne : i ≠ j) (col : c i j = false)
    (hi : i ∈ F) (hj : j ∈ F) :
    (Fᶜ).card < (code c Fᶜ i j).card + (traffic c F j).card + a := by
  let H := Fᶜ \ (code c Fᶜ i j ∪ traffic c F j)
  have lt : H.card < a := by
    by_contra! h
    obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin a) (s := H) (by simpa)
    refine rno ⟨i,j,ne,col,e,fun y => ?_⟩
    obtain ⟨m,n⟩ := mem_sdiff.mp (he ⟨y,rfl⟩)
    have q : c j (e y) = false := by
      cases t : c j (e y)
      · rfl
      exact (n (mem_union_right _ ((traffic_mem hj).mpr ⟨m,t⟩))).elim
    have p : c i (e y) = false := by
      cases t : c i (e y)
      · rfl
      exact (n (mem_union_left _ (mem_filter.mpr ⟨m,t,q⟩))).elim
    exact ⟨fun h => mem_compl.mp m (h.symm ▸ hi),fun h => mem_compl.mp m (h.symm ▸ hj),p,q⟩
  have e := card_sdiff_add_card_inter Fᶜ (code c Fᶜ i j ∪ traffic c F j)
  have u : (Fᶜ ∩ (code c Fᶜ i j ∪ traffic c F j)).card ≤
      (code c Fᶜ i j).card + (traffic c F j).card :=
    (card_le_card inter_subset_right).trans (card_union_le _ _)
  unfold H at lt
  omega

theorem half_lower (r : ¬ Contains c false a) (u : ¬ Contains c true b) (le : a ≤ b)
    (ne : i ≠ j) (hi : i ∈ F) (hj : j ∈ F) {n : ℕ} (size : (Fᶜ).card = 2*n)
    (left : (traffic c F i).card = n) (right : (traffic c F j).card = n) :
    n < (code c Fᶜ i j).card + b := by
  cases e : c i j
  · have h := red_lower r ne e hi hj
    omega
  · have h := blue_lower u ne e hi hj
    omega

end Book.Motion
