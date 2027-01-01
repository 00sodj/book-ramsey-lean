import BookRamsey
import BookCorner

/-! ## EvenConferenceBase -/

/-!
# Preserving the blue edges of a conference graph

At order 4n−3 each original blue edge has n−2 blue pages. Each red
edge already has n−1 common blue neighbours. In an extension avoiding
both books, any original red edges recoloured blue therefore form a
matching for even n. A putative pair of changes at one vertex would
give three independent vertices with no common blue neighbour.
-/

namespace Book.EvenConference
open Finset
variable {X : Type} [Fintype X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ}

def plus (C : X → X → ℤ) (x : X) := univ.filter fun y => C x y = 1
def redSide (c : Option X → Option X → Bool) := univ.filter fun x => c none (some x) = false
def Change (C : X → X → ℤ) (c : Option X → Option X → Bool) (x y : X) :=
  C x y = -1 ∧ c (some x) (some y) = true

@[simp] theorem mem_plus {x y : X} : y ∈ plus C x ↔ C x y = 1 := by simp [plus]
@[simp] theorem mem_redSide {x : X} : x ∈ redSide c ↔ c none (some x) = false := by
  simp [redSide]

structure Data (C : X → X → ℤ) (c : Option X → Option X → Bool) (n : ℕ) : Prop where
  conf : Conference C
  size : Fintype.card X + 3 = 4*n
  large : 2 ≤ n
  even : n % 2 = 0
  symm : ∀ x y, c x y = c y x
  keep : ∀ x y, C x y = 1 → c (some x) (some y) = true
  red : ¬ Contains c false (n-1)
  blue : ¬ Contains c true n

namespace Data
variable (a : Data C c n)
include a

theorem pos_ne {x y : X} (e : C x y = 1) : x ≠ y := by
  rintro rfl
  rw [a.conf.diag] at e
  contradiction

theorem neg_ne {x y : X} (e : C x y = -1) : x ≠ y := by
  rintro rfl
  rw [a.conf.diag] at e
  contradiction

theorem rev {x y : X} (h : Change C c x y) : Change C c y x := by
  simpa only [Change,a.conf.valid.1 y x,a.symm (some y) (some x)] using h

theorem limit {x y : Option X} (ne : x ≠ y) {t : Bool} (col : c x y = t)
    (s : Finset X) (h : ∀ i ∈ s, some i ≠ x ∧ some i ≠ y ∧
      c x (some i) = t ∧ c y (some i) = t) :
    s.card < if t then n else n-1 := by
  let k := if t then n else n-1
  by_contra! bad
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin k) (s := s) (by simpa [k])
  have v : Contains c t k := by
    refine ⟨x,y,ne,col,⟨fun i => some (f i),fun i j e => f.injective (Option.some.inj e)⟩,?_⟩
    exact fun i => h _ (hf ⟨i,rfl⟩)
  cases t
  · exact a.red v
  · exact a.blue v

variable [DecidableEq X]

theorem degree (x : X) : (plus C x).card + 2 = 2*n := by
  have d := degree_eq a.conf.valid a.conf.diag x
  rw [a.conf.balanced,← sum_filter] at d
  simp only [sum_const,nsmul_eq_mul,mul_one] at d
  have sz := a.size
  unfold plus
  omega

theorem intersection {x y : X} (ne : x ≠ y) :
    (plus C x ∩ plus C y).card + (if C x y = 1 then 2 else 1) = n := by
  let f (z : X) : ℤ := if C x z = 1 ∧ C y z = 1 then 4 else 0
  have v (z : X) : f z = 1 + C x z + C y z + C x z * C y z -
      (if z = x then 1 + C x y else 0) - (if z = y then 1 + C x y else 0) := by
    by_cases u : z=x
    · subst z
      simp [f,a.conf.diag,ne,a.conf.valid.1 y x]
    by_cases w : z=y
    · subst z
      simp [f,a.conf.diag,ne.symm]
    rcases a.conf.valid.2 x z (Ne.symm u) with s|s <;>
      rcases a.conf.valid.2 y z (Ne.symm w) with t|t <;> simp [f,u,w,s,t]
  have count : ∑ z, f z = (plus C x ∩ plus C y).card * (4:ℤ) := by
    have e : plus C x ∩ plus C y = univ.filter (fun z => C x z = 1 ∧ C y z = 1) := by
      ext z
      simp
    rw [e]
    simp [f,← sum_filter]
  have r : ∑ z, C x z = 0 := a.conf.balanced _
  have s : ∑ z, C y z = 0 := a.conf.balanced _
  have d : ∑ z, C x z * C y z = -1 := a.conf.corr _ _ ne
  simp only [v,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,r,s,d,
    sum_const,card_univ,nsmul_eq_mul] at count
  have sz := a.size
  rcases a.conf.valid.2 x y ne with t|t <;> rw [t] at count ⊢ <;> norm_num at count ⊢ <;> omega

theorem common_red {x y : X} (e : C x y = -1) :
    (plus C x ∩ plus C y).card + 1 = n := by
  simpa [e] using a.intersection (a.neg_ne e)

private theorem common_blue {x y : X} (e : C x y = 1) :
    (plus C x ∩ plus C y).card + 2 = n := by
  simpa [e] using a.intersection (a.pos_ne e)

private theorem triangle {x y z : X} (xy : Change C c x y) (xz : Change C c x z)
    (yz : y ≠ z) : C y z = -1 := by
  rcases a.conf.valid.2 y z yz with u|u
  · exact u
  have k := a.limit (x := some x) (y := some y) (by simpa using a.neg_ne xy.1)
    xy.2 (insert z (plus C x ∩ plus C y)) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨by simpa using (a.neg_ne xz.1).symm,by simpa using yz.symm,xz.2,a.keep _ _ u⟩
      obtain ⟨hx,hy⟩ := mem_inter.mp hi
      rw [mem_plus] at hx hy
      exact ⟨by simpa using (a.pos_ne hx).symm,by simpa using (a.pos_ne hy).symm,
        a.keep _ _ hx,a.keep _ _ hy⟩)
  rw [card_insert_of_notMem (by simp [xz.1])] at k
  have := a.common_red xy.1
  simp at k
  omega

private theorem no_triple {x y z : X} (xy : Change C c x y) (xz : Change C c x z)
    (yz : y ≠ z) (i : X) (hx : i ∈ plus C x) (hy : i ∈ plus C y) (hz : i ∈ plus C z) :
    False := by
  rw [mem_plus] at hx hy hz
  have u : C i y = 1 := (a.conf.valid.1 _ _).trans hy
  have v : C i z = 1 := (a.conf.valid.1 _ _).trans hz
  have k := a.limit (x := some x) (y := some i) (by simpa using a.pos_ne hx)
    (a.keep _ _ hx) (insert y (insert z (plus C x ∩ plus C i))) (by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨by simpa using (a.neg_ne xy.1).symm,by simpa using a.pos_ne hy,
          xy.2,a.keep _ _ u⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨by simpa using (a.neg_ne xz.1).symm,by simpa using a.pos_ne hz,
          xz.2,a.keep _ _ v⟩
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      rw [mem_plus] at h₁ h₂
      exact ⟨by simpa using (a.pos_ne h₁).symm,by simpa using (a.pos_ne h₂).symm,
        a.keep _ _ h₁,a.keep _ _ h₂⟩)
  rw [card_insert_of_notMem (by simp [yz,xy.1]),card_insert_of_notMem (by simp [xz.1])] at k
  have := a.common_blue hx
  simp at k
  omega

private theorem halve {u v w : X} (uv : C u v = -1) (uw : C u w = -1)
    (ht : ∀ i ∈ plus C u, i ∈ plus C v → i ∈ plus C w → False) (s : Finset X) :
    (s ∩ plus C u).card = (s ∩ plus C u ∩ plus C v).card +
      (s ∩ plus C u ∩ plus C w).card := by
  let p := plus C u ∩ plus C v
  let q := plus C u ∩ plus C w
  have dj : Disjoint p q := disjoint_left.mpr fun i hi hk =>
    ht i (mem_inter.mp hi).1 (mem_inter.mp hi).2 (mem_inter.mp hk).2
  have eq : p ∪ q = plus C u := by
    refine eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) ?_
    rw [card_union_of_disjoint dj]
    have r := a.common_red uv
    have t := a.common_red uw
    have d := a.degree u
    unfold p q
    omega
  have eq' : s ∩ plus C u = (s ∩ p) ∪ (s ∩ q) := by rw [← inter_union_distrib_left,eq]
  conv => lhs; rw [eq']
  rw [card_union_of_disjoint (dj.mono inter_subset_right inter_subset_right)]
  simp only [p,q,inter_assoc]

/-- Any two changed edges have disjoint endpoints. -/
theorem matching {x y z : X} (xy : Change C c x y) (xz : Change C c x z) : y=z := by
  by_contra yz
  have r := a.triangle xy xz yz
  have no := a.no_triple xy xz yz
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (plus C x ∩ plus C y).card by
    have := a.common_red xy.1
    have := a.large
    omega)
  obtain ⟨hx,hy⟩ := mem_inter.mp hi
  have nz : i ∉ plus C z := fun hz => no i hx hy hz
  have hz : C z i = -1 := by
    have iz : i ≠ z := by
      rintro rfl
      simp [xz.1] at hx
    exact (a.conf.valid.2 z i iz.symm).resolve_right (mt mem_plus.mpr nz)
  have hx' := a.common_blue (show C i x = 1 from (a.conf.valid.1 _ _).trans (mem_plus.mp hx))
  have hy' := a.common_blue (show C i y = 1 from (a.conf.valid.1 _ _).trans (mem_plus.mp hy))
  have hz' := a.common_red (show C i z = -1 from (a.conf.valid.1 _ _).trans hz)
  have p := a.halve xy.1 xz.1 no (plus C i)
  have q := a.halve ((a.conf.valid.1 _ _).trans xy.1) r
    (fun j b d e => no j d b e) (plus C i)
  have t := a.halve ((a.conf.valid.1 _ _).trans xz.1) ((a.conf.valid.1 _ _).trans r)
    (fun j b d e => no j d e b) (plus C i)
  rw [inter_assoc,inter_comm (plus C y) (plus C x),← inter_assoc] at q
  rw [inter_assoc,inter_comm (plus C z) (plus C x),← inter_assoc,
    inter_assoc (plus C i) (plus C z),inter_comm (plus C z) (plus C y),← inter_assoc] at t
  have := a.even
  omega

end Data
end Book.EvenConference

/-! ## EvenConferenceMoment -/

/-!
# The first two moments force a conference neighbourhood

For B the red neighbours of the added vertex, set z = C 1_B and
h = 2n−2−|B|. Suppose z is at least h off B and at least −h−1 on B.
The Gram identity gives ||z||² = |B|·(|X|−|B|). The nonnegative excess
above those two lower bounds has positive total for even n. Its second
moment forces all the excess to occur at a single vertex v. Consequently
B with v removed is precisely the original blue neighbourhood of v.
-/

namespace Book.EvenConference
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ} {n : ℕ}

def slice (C : X → X → ℤ) (B : Finset X) (x : X) := ∑ y ∈ B, C x y

theorem slice_eq (h : Conference C) (B : Finset X) (x : X) :
    slice C B x = 2 * ((plus C x ∩ B).card : ℤ) - B.card + if x ∈ B then 1 else 0 := by
  have f (y : X) : C x y = (if C x y = 1 then 2 else 0) - 1 + (if x=y then 1 else 0) := by
    by_cases e : x=y
    · subst y
      simp [h.diag]
    rcases h.valid.2 x y e with z|z <;> simp [e,z]
  have w : B.filter (fun y => C x y = 1) = plus C x ∩ B := by
    ext y
    simp [and_comm]
  unfold slice
  rw [sum_congr rfl fun y _ => f y,sum_add_distrib,sum_sub_distrib,← sum_filter,w]
  simp [mul_comm]

omit [DecidableEq X] in
private theorem first (h : Conference C) (B : Finset X) :
    ∑ x, slice C B x = 0 := by
  have col (y : X) : ∑ x, C x y = 0 := by
    simp_rw [h.valid.1 _ y]
    exact h.balanced y
  unfold slice
  rw [sum_comm]
  simp [col]

private theorem second (h : Conference C) (B : Finset X) :
    ∑ x, (slice C B x)^2 = B.card * ((Fintype.card X : ℤ) - B.card) := by
  have gr (i j : X) : (∑ x, C x i * C x j) =
      (if i=j then (Fintype.card X : ℤ) else 0) - 1 := by
    simp_rw [h.valid.1 _ i,h.valid.1 _ j]
    change dot C i j = _
    by_cases e : i=j
    · subst j
      rw [square_diag h.valid h.diag,ite_eq_left rfl]
    rw [h.corr i j e,ite_eq_right e]
    rfl
  calc
    _ = ∑ i ∈ B, ∑ j ∈ B, ∑ x, C x i * C x j := by
      simp only [slice,sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_comm _ _
    _ = _ := by
      rw [sum_congr rfl fun i (hi : i ∈ B) => by
        show (∑ j ∈ B, ∑ x, C x i * C x j) = (Fintype.card X : ℤ) - B.card
        simp [gr,sum_sub_distrib,hi]]
      simp
      ring

def floorAt (B : Finset X) (h : ℤ) (i : X) : ℤ := if i ∈ B then -h-1 else h

private theorem floors (B : Finset X) (h : ℤ) :
    (∑ i, floorAt B h i) = Fintype.card X * h - B.card * (2*h+1) ∧
    (∑ i, (floorAt B h i)^2) = Fintype.card X * h^2 + B.card * (2*h+1) := by
  have one (i : X) : floorAt B h i = h - if i ∈ B then 2*h+1 else 0 := by
    unfold floorAt
    split <;> ring
  have two (i : X) : (floorAt B h i)^2 = h^2 + if i ∈ B then 2*h+1 else 0 := by
    unfold floorAt
    split <;> ring
  constructor
  · simp [one,sum_sub_distrib]
  · simp [two,sum_add_distrib]

private theorem mass_positive (n : ℕ) (ev : n%2=0) (b q h s : ℤ)
    (card : q+3 = 4*n) (hh : h = 2*n-2-b) (hs : s = b*(2*h+1) - q*h)
    (pos : 0 ≤ s) : 0 < s := by
  have e : s = 2*((n:ℤ)-1-h*(h+1)) := by
    rw [hs, show q = 4*n-3 by omega, show b = 2*n-2-h by omega]
    ring
  have v : (h*(h+1))%2=0 := by
    rw [Int.mul_emod]
    rcases (show h%2=0 ∨ h%2=1 by omega) with w|w <;> rw [w] <;> omega
  omega

private theorem algebra (b q h u s : ℤ) (card : q = 2*b+2*h+1)
    (hs : s = b*(2*h+1)-q*h) (hu : u = h ∨ u = -h-1) :
    (s+2*u)*s - b*(q-b) + (q*h^2+b*(2*h+1)) = -2*u^2*s := by
  rcases hu with rfl|rfl <;> rw [hs,card] <;> ring

private theorem point_mass (B : Finset X) (z : X → ℤ) (h : ℤ)
    (sz : Fintype.card X + 3 = 4*n) (ev : n%2=0) (hh : h = 2*n-2-B.card)
    (one : ∑ i, z i = 0) (two : ∑ i, (z i)^2 = B.card * ((Fintype.card X : ℤ)-B.card))
    (lo : ∀ i, floorAt B h i ≤ z i) :
    ∃ v, floorAt B h v = 0 ∧ z v = 2*n-2 ∧ ∀ i, i ≠ v → z i = floorAt B h i := by
  let f i := z i - floorAt B h i
  let s := ∑ i, f i
  let u := max h (-h-1)
  have fn (i : X) : 0 ≤ f i := sub_nonneg.mpr (lo i)
  have hs : s = B.card*(2*h+1) - Fintype.card X*h := by
    unfold s f
    rw [sum_sub_distrib,one,(floors B h).1]
    ring
  have pos : 0 < s := mass_positive n ev _ _ _ _ (by omega) hh hs
    (sum_nonneg fun i _ => fn i)
  have hu : u = h ∨ u = -h-1 := max_choice _ _
  have le (i : X) : floorAt B h i ≤ u := by
    unfold floorAt u
    split
    · exact le_max_right _ _
    · exact le_max_left _ _
  have upper (i : X) : f i ≤ s := single_le_sum (fun j _ => fn j) (mem_univ i)
  let gap i := (s+2*u)*f i - (z i)^2 + (floorAt B h i)^2
  have gap_eq (i : X) : gap i = f i * (s - f i + 2*(u-floorAt B h i)) := by
    unfold gap f
    ring
  have nonneg (i : X) (_ : i ∈ univ) : 0 ≤ gap i := by
    rw [gap_eq]
    exact mul_nonneg (fn i) (by have := le i; have := upper i; omega)
  have tot : ∑ i, gap i = -2*u^2*s := by
    unfold gap
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,two,(floors B h).2]
    exact algebra _ _ _ _ _ (by omega) hs hu
  have good := sum_nonneg nonneg
  rw [tot] at good
  have zero : u=0 := by
    by_contra hu0
    have p := mul_pos (sq_pos_of_ne_zero hu0) pos
    linarith
  have total : ∑ i, gap i = 0 := by rw [tot,zero]; ring
  obtain ⟨v,pv⟩ : ∃ v, 0 < f v := by
    by_contra! no
    exact pos.not_ge (sum_nonpos fun i _ => no i)
  have hv := mem_univ v
  have k := (sum_eq_zero_iff_of_nonneg nonneg).mp total v hv
  rw [gap_eq] at k
  have w := (mul_eq_zero.mp k).resolve_left pv.ne'
  have hv₁ := upper v
  have hv₂ := le v
  have full : f v = s := by omega
  have floor : floorAt B h v = 0 := by omega
  refine ⟨v,floor,?_,?_⟩
  · have eq : z v = s := by simpa [f,floor] using full
    rw [eq,hs]
    rcases hu with a|a
    · rw [show h=0 by omega]
      omega
    · rw [show h = -1 by omega]
      omega
  intro i ne
  have rest : ∑ j ∈ univ.erase v, f j = 0 := by
    rw [sum_erase_eq_sub hv,full]
    exact sub_self s
  have p := (sum_eq_zero_iff_of_nonneg (fun j _ => fn j)).mp rest i
    (mem_erase.mpr ⟨ne,mem_univ _⟩)
  exact sub_eq_zero.mp p

theorem concentration (hC : Conference C) (B : Finset X) (h : ℤ)
    (sz : Fintype.card X + 3 = 4*n) (ev : n%2=0) (hh : h = 2*n-2-B.card)
    (lo : ∀ i, floorAt B h i ≤ slice C B i) :
    ∃ v, B.erase v = plus C v ∧ ∀ i ∈ plus C v, slice C B i = -h-1 := by
  obtain ⟨v,hv,top,eq⟩ := point_mass B (slice C B) h sz ev hh (first hC B) (second hC B) lo
  have de : (plus C v).card + 2 = 2*n := by
    have d := degree_eq hC.valid hC.diag v
    rw [hC.balanced,← sum_filter] at d
    simp only [sum_const,nsmul_eq_mul,mul_one] at d
    unfold plus
    omega
  have z := slice_eq hC B v
  have di : v ∉ plus C v := by simp [hC.diag]
  have sub : plus C v ∩ B = plus C v := by
    refine eq_of_subset_of_card_le inter_subset_left ?_
    unfold floorAt at hv
    split at hv <;> rename_i e
    · rw [ite_eq_left e] at z
      omega
    · rw [ite_eq_right e] at z
      omega
  have incl : plus C v ⊆ B.erase v := by
    intro i hi
    have b : i ∈ plus C v ∩ B := by rwa [sub]
    exact mem_erase.mpr ⟨fun e => di (e ▸ hi),(mem_inter.mp b).2⟩
  have final : plus C v = B.erase v := by
    refine eq_of_subset_of_card_le incl ?_
    unfold floorAt at hv
    split at hv <;> rename_i e
    · rw [card_erase_of_mem e]
      omega
    · rw [erase_eq_of_notMem e]
      omega
  refine ⟨v,final.symm,?_⟩
  intro i hi
  have p := mem_erase.mp (incl hi)
  rw [eq i p.1,floorAt,ite_eq_left p.2]

end Book.EvenConference

/-! ## EvenConferenceMatch -/

/-!
# What the new vertex forces

An old vertex joined in blue to the new one cannot have n original
blue neighbours on the blue side. On the red side, every vertex loses
at most one of its original red neighbours. The moment identity then
forces a perfect matching of changed edges on one whole neighbourhood.
-/

namespace Book.EvenConference.Data
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ} (a : Data C c n)
include a

private theorem outside_bound (x : X) (hx : x ∉ redSide c) :
    2*(n:ℤ)-2-(redSide c).card ≤ slice C (redSide c) x := by
  let y := plus C x
  let B := redSide c
  have blue : c none (some x) = true := by simpa using hx
  have bound := a.limit (x := none) (y := some x) (by simp) blue
    (y.filter (fun i => i ∉ B)) (by
      intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      have e : C x i = 1 := mem_plus.mp u
      exact ⟨by simp,by simpa using (a.pos_ne e).symm,by simpa [B] using v,a.keep _ _ e⟩)
  have card := card_filter_add_card_filter_not (s := y) (fun i => i ∈ B)
  have d : y.card + 2 = 2*n := a.degree x
  have eq : y.filter (fun i => i ∈ B) = plus C x ∩ redSide c := by
    ext i
    simp [y,B]
  rw [eq] at card
  rw [slice_eq a.conf,ite_eq_right hx]
  simp only [↓reduceIte] at bound
  omega

private theorem inside_bound (x : X) (hx : x ∈ redSide c) :
    (redSide c).card - 2*(n:ℤ) + 1 ≤ slice C (redSide c) x ∧
    (slice C (redSide c) x = (redSide c).card - 2*(n:ℤ) + 1 →
      ∃ y ∈ redSide c, Change C c x y) := by
  let B := redSide c
  let old := (B.erase x).filter (fun i => ¬ C x i = 1)
  let stay (i : X) := c (some x) (some i) = false
  let changed := old.filter (fun i => ¬ stay i)
  have props (i : X) (hi : i ∈ old) : i ≠ x ∧ i ∈ B ∧ C x i = -1 := by
    obtain ⟨v,r⟩ := mem_filter.mp hi
    obtain ⟨u,w⟩ := mem_erase.mp v
    exact ⟨u,w,(a.conf.valid.2 x i u.symm).resolve_right r⟩
  have props' (i : X) (hi : i ∈ changed) : i ∈ B ∧ Change C c x i := by
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨_,w,r⟩ := props i u
    exact ⟨w,r,by simpa [stay] using v⟩
  have one : changed.card ≤ 1 := by
    by_cases e : changed.Nonempty
    · obtain ⟨i,hi⟩ := e
      have sub : changed ⊆ {i} := fun j hj =>
        mem_singleton.mpr (a.matching (props' j hj).2 (props' i hi).2)
      simpa using card_le_card sub
    rw [not_nonempty_iff_eq_empty.mp e]
    simp
  have bound := a.limit (x := none) (y := some x) (by simp) (mem_redSide.mp hx)
    (old.filter stay) (by
      intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      obtain ⟨ne,r,_⟩ := props i u
      exact ⟨by simp,by simpa using ne,mem_redSide.mp r,v⟩)
  simp only [Bool.false_eq_true,↓reduceIte] at bound
  have split : (old.filter stay).card + changed.card = old.card :=
    card_filter_add_card_filter_not stay
  have sub : (B.erase x).filter (fun i => C x i = 1) = plus C x ∩ B := by
    ext i
    simp only [mem_filter,mem_erase,mem_inter,mem_plus]
    exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨(a.pos_ne e.1).symm,e.2⟩,e.1⟩⟩
  have total : ((B.erase x).filter (fun i => C x i = 1)).card + old.card =
      (B.erase x).card := card_filter_add_card_filter_not _
  rw [sub,card_erase_of_mem hx] at total
  have z := slice_eq a.conf B x
  rw [ite_eq_left hx] at z
  change (B.card:ℤ) - 2*n + 1 ≤ slice C B x ∧
    (slice C B x = B.card - 2*(n:ℤ) + 1 → ∃ y ∈ B, Change C c x y)
  have eqB : B.card = (redSide c).card := rfl
  have pos : 0 < B.card := card_pos.mpr ⟨x,hx⟩
  refine ⟨by omega,?_⟩
  intro eq
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < changed.card by omega)
  exact ⟨y,props' y hy⟩

/-- The red side is an old blue neighbourhood, possibly including its
centre. Every vertex of this neighbourhood must be matched inside it. -/
theorem forced :
    ∃ v, (redSide c).erase v = plus C v ∧
      ∀ x ∈ plus C v, ∃ y ∈ plus C v, Change C c x y := by
  let h : ℤ := 2*(n:ℤ)-2-(redSide c).card
  have lo (x : X) : floorAt (redSide c) h x ≤ slice C (redSide c) x := by
    unfold floorAt
    split
    · rename_i hx
      have := (a.inside_bound x hx).1
      unfold h
      omega
    · rename_i hx
      exact a.outside_bound x hx
  obtain ⟨v,eq,full⟩ := concentration a.conf (redSide c) h a.size a.even rfl lo
  refine ⟨v,eq,?_⟩
  intro x hx
  have b := mem_erase.mp (show x ∈ (redSide c).erase v by rwa [eq])
  obtain ⟨y,hy,chg⟩ := (a.inside_bound x b.2).2 (by rw [full _ hx]; unfold h; omega)
  have ne : y ≠ v := by
    intro z
    subst y
    have p := mem_plus.mp hx
    rw [a.conf.valid.1 v x,chg.1] at p
    contradiction
  exact ⟨y,by rw [← eq]; exact mem_erase.mpr ⟨ne,hy⟩,chg⟩

end Book.EvenConference.Data

/-! ## EvenConferenceParity -/

/-!
# A parity condition for a matching that reverses the remaining signs

Let A be a symmetric sign array with zero diagonal and row sums −1. If
the vertices pair up along negative entries and A(i,m(j))+A(j,m(i))≤0
for all distinct i,j, equality holds throughout. Any transversal of the
pairs then has total sign zero, so its order is 0 or 1 modulo 4.
-/

namespace Book.EvenConference
open Finset
variable {Y : Type} [Fintype Y] [DecidableEq Y] {A : Y → Y → ℤ} {m : Y → Y}

private theorem zero_parity (v : Valid A) (d : ∀ i, A i i = 0) (s : Finset Y)
    (zero : ∑ i ∈ s, ∑ j ∈ s, A i j = 0) : s.card%4 = 0 ∨ s.card%4 = 1 := by
  let o := Fintype.equivFin Y
  let f (i j : Y) : ℤ := if o i < o j ∧ A i j = 1 then 1 else 0
  have form (i j : Y) : A i j = 2*f i j + 2*f j i - 1 + if i = j then 1 else 0 := by
    by_cases ne : i=j
    · subst j
      simp [d,f]
    rcases lt_or_gt_of_ne (o.injective.ne ne) with u|u <;>
      rcases v.2 i j ne with w|w <;> simp [f,v.1 j i,u,not_lt_of_ge u.le,w,ne]
  have eq : (∑ i ∈ s, ∑ j ∈ s, A i j) =
      4 * (∑ i ∈ s, ∑ j ∈ s, f i j) - (s.card:ℤ)*s.card + s.card := by
    have one (i : Y) (hi : i ∈ s) : (∑ j ∈ s, A i j) =
        2*(∑ j ∈ s, f i j)+2*(∑ j ∈ s, f j i) - s.card + 1 := by
      simp [form,sum_add_distrib,sum_sub_distrib,← mul_sum,hi]
    rw [sum_congr rfl one]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    rw [sum_comm (f := fun i j => f j i)]
    ring
  have pe : ((s.card:ℤ)*s.card)%4 = s.card%4 := by omega
  rw [Int.mul_emod] at pe
  rcases (show (s.card:ℤ)%4=0 ∨ (s.card:ℤ)%4=1 ∨ (s.card:ℤ)%4=2 ∨
      (s.card:ℤ)%4=3 by omega) with h|h|h|h <;> rw [h] at pe <;> omega

private theorem section_of_pairs (inv : Function.Involutive m)
    (free : ∀ x, m x ≠ x) :
    ∃ s : Finset Y, s.card+s.card = Fintype.card Y ∧
      ∀ f : Y → ℤ, (∑ i, f i) = (∑ i ∈ s, f i) + ∑ i ∈ s, f (m i) := by
  let o := Fintype.equivFin Y
  let s := univ.filter fun i => o i < o (m i)
  have mem (i : Y) : i ∈ s ↔ o i < o (m i) := by simp [s]
  have opposite (i : Y) : m i ∈ s ↔ i ∉ s := by
    rw [mem,mem,inv,not_lt]
    exact ⟨le_of_lt,fun e => lt_of_le_of_ne e (o.injective.ne (free i))⟩
  have dis : Disjoint s (s.image m) := by
    refine disjoint_left.mpr ?_
    intro i hi hmi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hmi
    exact (opposite _).mp hi hj
  have total : s ∪ s.image m = univ := by
    ext i
    rw [mem_union]
    refine iff_of_true ?_ (mem_univ i)
    exact or_iff_not_imp_left.mpr fun h =>
      mem_image.mpr ⟨m i,(opposite i).mpr h,inv i⟩
  refine ⟨s,?_,?_⟩
  · have q := congrArg Finset.card total
    rw [card_union_of_disjoint dis,card_image_of_injective _ inv.injective,card_univ] at q
    exact q
  · intro f
    rw [← total,sum_union dis,sum_image inv.injective.injOn]

theorem matching_parity (v : Valid A) (d : ∀ i, A i i = 0)
    (r : ∀ i, row A i = -1) (inv : Function.Involutive m)
    (neg : ∀ i, A i (m i) = -1)
    (le : ∀ i j, i ≠ j → A i (m j) + A j (m i) ≤ 0) :
    Fintype.card Y % 8 = 0 ∨ Fintype.card Y % 8 = 2 := by
  have free (i : Y) : m i ≠ i := by
    intro e
    have := neg i
    rw [e,d] at this
    contradiction
  have anti (i j : Y) : A i (m j)+A j (m i) = if i=j then -2 else 0 := by
    let g j := A i (m j) + A j (m i) - if i=j then -2 else 0
    have up (j : Y) (_ : j ∈ univ) : g j ≤ 0 := by
      unfold g
      by_cases e : i=j
      · subst j
        rw [neg,ite_eq_left rfl]
        decide
      simpa [e] using le i j e
    let p : Y ≃ Y := ⟨m,m,inv,inv⟩
    have a : ∑ j, A i (m j) = -1 := (p.sum_comp (A i)).trans (r _)
    have b : ∑ j, A j (m i) = -1 := by
      simp_rw [v.1 _ (m i)]
      exact r _
    have tot : ∑ j, g j = 0 := by
      simp [g,sum_add_distrib,sum_sub_distrib,a,b]
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonpos up).mp tot j (mem_univ _))
  obtain ⟨s,sz,split⟩ := section_of_pairs inv free
  have top : ∑ i ∈ s, ∑ j ∈ s, (A i (m j)+A j (m i)) = -2*(s.card:ℤ) := by
    have e (i : Y) (hi : i ∈ s) : ∑ j ∈ s, (A i (m j)+A j (m i)) = -2 := by
      simp [anti,hi]
    rw [sum_congr rfl e]
    simp [mul_comm]
  simp only [sum_add_distrib] at top
  rw [sum_comm (f := fun i j => A j (m i))] at top
  have low : ∑ i ∈ s, ((∑ j ∈ s, A i j) + ∑ j ∈ s, A i (m j)) = -(s.card:ℤ) := by
    have e (i : Y) (_ : i ∈ s) : (∑ j ∈ s, A i j) + (∑ j ∈ s, A i (m j)) = -1 :=
      (split _).symm.trans (r i)
    rw [sum_congr rfl e]
    simp
  rw [sum_add_distrib] at low
  have := zero_parity v d s (by omega)
  omega

end Book.EvenConference

/-! ## EvenConference -/

/-!
# A conference graph cannot survive on all but one vertex

Suppose n is a positive multiple of 4. Start with any conference graph
on 4n−3 points, colour its edges blue and all nonedges red. Recolour
arbitrarily many red edges blue and adjoin one point in any way. The
result contains a red book with n−1 pages or a blue one with n pages.
No regularity is assumed of the new colouring.
-/

namespace Book.EvenConference
open Finset
variable {X : Type} [Fintype X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ}

namespace Data
variable [DecidableEq X] (a : Data C c n)

private def signed (c : Option X → Option X → Bool) (x y : Option X) : ℤ :=
  if x=y then 0 else val (c x y)

include a

private theorem tight : RowDefect.Tight (signed c) := by
  have valid : Valid (signed c) := by
    constructor
    · intro x y
      simp only [signed,a.symm x y,eq_comm (a:=x) (b:=y)]
    · intro x y ne
      simp only [signed,ite_eq_right ne]
      cases c x y <;> unfold Sign <;> decide
  refine RowDefect.of_avoid valid (fun x => by simp [signed]) ?_
    (fun i j ne => by simp [signed,ne]) a.red a.blue
  rw [Fintype.card_option]
  have := a.size
  omega

private theorem entries {x y : X} (ch : Change C c x y) (i : X) :
    signed c (some x) (some i) = C x i + if y=i then 2 else 0 := by
  have xy := a.neg_ne ch.1
  by_cases e : x=i
  · subst i
    simp [signed,a.conf.diag,xy.symm]
  by_cases f : y=i
  · subst i
    simp [signed,e,ch.1,ch.2,val]
  rcases a.conf.valid.2 x i e with r|r
  · have red : c (some x) (some i) = false := by
      cases k : c (some x) (some i)
      · rfl
      exact (f (a.matching ch ⟨r,k⟩)).elim
    simp [signed,e,f,r,red,val]
  simp [signed,e,f,r,a.keep _ _ r,val]

private theorem special {x : X} (hx : x ∈ redSide c) :
    signed c (some x) none = -1 := by
  simp [signed,a.symm (some x) none,mem_redSide.mp hx,val]

private theorem regular {x y : X} (hx : x ∈ redSide c) (ch : Change C c x y) :
    row (signed c) (some x) = 1 := by
  have r : ∑ i, C x i = 0 := a.conf.balanced x
  rw [row,Fintype.sum_option,a.special hx]
  simp [a.entries ch,sum_add_distrib,r]

private theorem between {x y z w : X} (hx : x ∈ redSide c) (hz : z ∈ redSide c)
    (xy : Change C c x y) (zw : Change C c z w) (ne : x ≠ z) :
    C x w + C z y ≤ 0 := by
  have yw : y ≠ w := by
    rintro rfl
    exact ne (a.matching (a.rev xy) (a.rev zw))
  have t := a.tight (some x) (some z) (by simpa using ne)
  unfold RowDefect.dev at t
  rw [a.regular hx xy,a.regular hz zw] at t
  have q : (∑ i, C x i * C z i) = -1 := a.conf.corr x z ne
  rw [dot,Fintype.sum_option,a.special hx,a.special hz] at t
  simp only [a.entries xy,a.entries zw,add_mul,mul_add,sum_add_distrib,q,mul_ite,ite_mul,
    mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,ite_eq_right yw] at t
  omega

private theorem local_row {v x : X} (hx : x ∈ plus C v) :
    (∑ y : ↥(plus C v), C x y) = -1 := by
  have e : C x v = 1 := (a.conf.valid.1 x v).trans (mem_plus.mp hx)
  have count := a.intersection (a.pos_ne e)
  rw [ite_eq_left e] at count
  have d := a.degree v
  have z : slice C (plus C v) x = -1 := by
    rw [slice_eq a.conf,ite_eq_left hx]
    omega
  exact (sum_attach (plus C v) (C x)).trans z

/-- For an even page count, retaining all the original blue edges
forces the page count to be 2 modulo 4. -/
theorem residue : n % 4 = 2 := by
  obtain ⟨v,eq,h⟩ := a.forced
  let Y := ↥(plus C v)
  have r (x : Y) : (x : X) ∈ redSide c :=
    (mem_erase.mp (show (x:X) ∈ (redSide c).erase v by rw [eq]; exact x.property)).2
  have ex (x : Y) : ∃ y : Y, Change C c x.val y.val := by
    obtain ⟨y,hy,ch⟩ := h x x.property
    exact ⟨⟨y,hy⟩,ch⟩
  let m (x : Y) := Classical.choose (ex x)
  have mc (x : Y) : Change C c x.val (m x).val := Classical.choose_spec (ex x)
  have inv : Function.Involutive m := fun x =>
    Subtype.ext (a.matching (mc (m x)) (a.rev (mc x)))
  let A (x y : Y) := C x y
  have va : Valid A :=
    ⟨fun x y => a.conf.valid.1 _ _,fun x y ne => a.conf.valid.2 _ _ (mt Subtype.ext ne)⟩
  have res := matching_parity va (fun x => a.conf.diag _) (fun x => a.local_row x.property)
    inv (fun x => (mc x).1) (fun x y ne => a.between (r x) (r y) (mc x) (mc y)
      (mt Subtype.ext ne))
  have order : Fintype.card Y + 2 = 2*n := by
    unfold Y
    rw [Fintype.card_coe]
    exact a.degree v
  have := a.even
  omega

end Data

theorem preserve_blue (h : Conference C) (sz : Fintype.card X + 3 = 4*n) (mult : n%4=0)
    (sym : ∀ x y, c x y = c y x)
    (keep : ∀ x y, C x y = 1 → c (some x) (some y) = true) :
    Contains c false (n-1) ∨ Contains c true n := by
  classical
  by_contra! bad
  have data : Data C c n := ⟨h,sz,by omega,by omega,sym,keep,bad.1,bad.2⟩
  have := data.residue
  omega

theorem preserve_paley {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (sz : Fintype.card F + 3 = 4*n) (mult : n%4=0)
    {c : Option F → Option F → Bool} (sym : ∀ x y, c x y = c y x)
    (keep : ∀ x y, paley x y = 1 → c (some x) (some y) = true) :
    Contains c false (n-1) ∨ Contains c true n :=
  preserve_blue (paley_conference (by omega)) sz mult sym keep

section Examples
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
local instance : Fact (Nat.Prime 269) := ⟨by decide⟩
local instance : Fact (Nat.Prime 317) := ⟨by decide⟩

theorem at_68 {c : Option (ZMod 269) → Option (ZMod 269) → Bool}
    (sym : ∀ x y, c x y = c y x)
    (keep : ∀ x y, paley x y = 1 → c (some x) (some y) = true) :
    Contains c false 67 ∨ Contains c true 68 :=
  preserve_paley (n := 68) (by rw [ZMod.card]) (by decide) sym keep

theorem at_80 {c : Option (ZMod 317) → Option (ZMod 317) → Bool}
    (sym : ∀ x y, c x y = c y x)
    (keep : ∀ x y, paley x y = 1 → c (some x) (some y) = true) :
    Contains c false 79 ∨ Contains c true 80 :=
  preserve_paley (n := 80) (by rw [ZMod.card]) (by decide) sym keep

end Examples
end Book.EvenConference
