import BookRamsey
import BookWave71
import BookWaveMoments
import BookWaveCases

/-! ## PageTen -/

/-!
# The ten-element subgroup in the field with 71 elements

In this subgroup a nonzero difference determines its ordered pair
up to simultaneous negation and reversal. No difference of two
members belongs to the subgroup.
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71

def digit (i : Fin 10) : Z :=
  match i.val with
  | 0 => 1
  | 1 => 5
  | 2 => 14
  | 3 => 17
  | 4 => 25
  | 5 => 46
  | 6 => 54
  | 7 => 57
  | 8 => 66
  | _ => 70

theorem digit_mem : ∀ i : Fin 10, (digit i)^10=1 := by decide +kernel
theorem digits : ∀ t : Z, t^10=1 → ∃ i : Fin 10, digit i=t := by decide +kernel
theorem digit_inj : Function.Injective digit := by
  unfold Function.Injective
  decide +kernel

def ten := univ.image digit

theorem ten_card : ten.card=10 := by rw [ten,card_image_of_injective _ digit_inj,card_univ,Fintype.card_fin]

theorem mem_ten (t : Z) : t ∈ ten ↔ t^10=1 := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact digit_mem i
  intro h
  obtain ⟨i,rfl⟩ := digits t h
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem ten_negative : ∀ t : Z, t ∈ ten → -t ∈ ten := by decide +kernel

theorem ten_nonzero : ∀ t : Z, t ∈ ten → t ≠ 0 := by decide +kernel

theorem triangle_free {x y : Z} (hx : x ∈ ten) (hy : y ∈ ten) : x-y ∉ ten := by
  have h : ∀ i j : Fin 10, (digit i-digit j)^10≠1 := by decide +kernel
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact fun m => h i j ((mem_ten _).mp m)

set_option maxHeartbeats 700000 in
private theorem table : ∀ i j k l : Fin 10, digit i ≠ digit j →
    digit k-digit l=digit i-digit j → digit k=digit i ∨ digit k= -digit j := by
  decide +kernel

theorem twice {x y u v : Z} (hx : x ∈ ten) (hy : y ∈ ten) (hu : u ∈ ten)
    (hv : v ∈ ten) (ne : x ≠ y) (eq : u-v=x-y) : u=x ∨ u= -y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  obtain ⟨l,_,rfl⟩ := mem_image.mp hv
  exact table i j k l ne eq

theorem ten_orbit {A : Type} (v : Z → A) {q : Z} (ne : q ≠ 1) (order : q^5=1)
    (fix : ∀ t, v (q*t)=v t) (even : ∀ t, v (-t)=v t) {h : Z} (m : h ∈ ten)
    (u : Z) : v (h*u)=v u := by
  have cover : ∀ z : Z, z ≠ 1 → z^5=1 → ∀ i : Fin 10, ∃ j : Fin 5,
      digit i=z^j.val ∨ digit i= -(z^j.val) := by decide +kernel
  have a (n : ℕ) : v (q^n*u)=v u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,fix,ih]
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  obtain ⟨j,e⟩ := cover q ne order i
  rcases e with e|e
  · rw [e,a]
  rw [e,neg_mul,even,a]

theorem ten_unique (A : Finset Z) (sub : A ⊆ ten) {p q : Z}
    (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∀ u ∈ A, ∀ v ∈ A, u-v=i-j → u=i := by
  by_cases h : -q ∈ A
  · have nq := ten_nonzero q (sub hq)
    have n : q ≠ -q := fun e => nq ((show ∀ x : Z, x= -x → x=0 by decide +kernel) q e)
    refine ⟨q,hq,-q,h,n,fun u hu v hv e => ?_⟩
    simpa only [neg_neg,or_self] using twice (sub hq) (sub h) (sub hu) (sub hv) n e
  refine ⟨p,hp,q,hq,ne,fun u hu v hv e => ?_⟩
  exact (twice (sub hp) (sub hq) (sub hu) (sub hv) ne e).resolve_right (fun r => h (r ▸ hu))

end Book.PageParity.Wave

/-! ## PageTenGraph -/

/-!
# The ten-regular graph on one cycle

There are no triangles and distinct vertices have at most two
common neighbours. A nonempty induced subgraph of minimum degree
eight has more than half of the vertices.
-/
namespace Book.PageParity.Wave.Ten
open Finset
attribute [local instance] prime71

def link (m x y : Z) : ℤ := if (y-x)/m ∈ ten then 1 else 0

theorem binary (m x y : Z) : link m x y=0 ∨ link m x y=1 := by
  unfold link
  split <;> simp

theorem nonneg (m x y : Z) : 0 ≤ link m x y := by
  rcases binary m x y with h|h <;> omega

theorem sym (m x y : Z) : link m x y=link m y x := by
  have flip (u v : Z) (h : (v-u)/m ∈ ten) : (u-v)/m ∈ ten := by
    simpa only [← neg_div,neg_sub] using ten_negative _ h
  unfold link
  simp only [show ((y-x)/m ∈ ten) = ((x-y)/m ∈ ten) from propext ⟨flip x y,flip y x⟩]

theorem self (m x : Z) : link m x x=0 := by
  have e : (0:Z) ∉ ten := fun h => ten_nonzero 0 h rfl
  simp [link,e]

variable {m : Z}

theorem degree (nz : m ≠ 0) (x : Z) : row (link m) x=10 := by
  let e := (Equiv.mulRight₀ m nz).trans (Equiv.addRight x)
  have a (y : Z) : link m x (e y)=if y ∈ ten then 1 else 0 := by
    change (if (y*m+x-x)/m ∈ ten then (1:ℤ) else 0)=_
    rw [add_sub_cancel_right,mul_div_cancel_right₀ _ nz]
  rw [row,← Equiv.sum_comp e (link m x)]
  simp_rw [a]
  rw [← sum_filter,show univ.filter (fun i => i ∈ ten)=ten by ext; simp]
  simp [ten_card]

private theorem same (nz : m ≠ 0) {x y z w : Z} (ne : x ≠ y)
    (h : (z-x)/m ∈ ten ∧ (z-y)/m ∈ ten)
    (k : (w-x)/m ∈ ten ∧ (w-y)/m ∈ ten) :
    w=z ∨ w=x+y-z := by
  have n : (z-x)/m ≠ (z-y)/m := by
    intro q
    apply ne
    exact sub_right_injective ((div_left_inj₀ nz).mp q)
  have e : (w-x)/m-(w-y)/m=(z-x)/m-(z-y)/m := by ring
  rcases twice h.1 h.2 k.1 k.2 n e with a|a
  · exact Or.inl (sub_left_injective ((div_left_inj₀ nz).mp a))
  right
  rw [← neg_div,neg_sub] at a
  have b := (div_left_inj₀ nz).mp a
  linear_combination b

theorem overlap (nz : m ≠ 0) (x y : Z) :
    dot (link m) x y ≤ (if y=x then 8 else 0)+2-2*link m x y := by
  by_cases e : x=y
  · subst y
    rw [ite_eq_left rfl,self]
    have q (z : Z) : link m x z*link m x z=link m x z := by
      rcases binary m x z with h|h <;> rw [h] <;> decide
    rw [dot,sum_congr rfl (fun i _ => q i),show (∑ i,link m x i)=10 from degree nz x]
    decide
  rw [ite_eq_right (Ne.symm e)]
  let A := univ.filter (fun u : Z => (u-x)/m ∈ ten ∧ (u-y)/m ∈ ten)
  have f (u : Z) : link m x u*link m y u=if (u-x)/m ∈ ten ∧ (u-y)/m ∈ ten then 1 else 0 := by
    unfold link
    split_ifs <;> simp_all
  have d : dot (link m) x y=(A.card:ℤ) := by
    rw [dot,sum_congr rfl (fun u _ => f u),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [d]
  rcases eq_empty_or_nonempty A with h|⟨z,hz⟩
  · rw [h,card_empty]
    have b := binary m x y
    omega
  have c := (mem_filter.mp hz).2
  have ban : (y-x)/m ∉ ten := by
    have q := triangle_free c.1 c.2
    rwa [show (z-x)/m-(z-y)/m=(y-x)/m by ring] at q
  have sub : A ⊆ {z,x+y-z} := by
    intro w hw
    simpa only [mem_insert,mem_singleton] using same nz e c (mem_filter.mp hw).2
  have b := (card_le_card sub).trans card_le_two
  rw [link,ite_eq_right ban]
  omega

theorem half (nz : m ≠ 0) (A : Finset Z) (ne : A.Nonempty)
    (min : ∀ x ∈ A, 8 ≤ ∑ y ∈ A, link m x y) : 36 ≤ A.card := by
  obtain ⟨x,hx⟩ := ne
  let n := ∑ y ∈ A, link m x y
  have lo : 8 ≤ n := min x hx
  have step (z : Z) :
      (∑ y ∈ A, link m x y*link m y z) ≤
        (if z=x then 8 else 0)+2-2*link m x z := by
    apply le_trans _ (overlap nz x z)
    simp_rw [sym m _ z]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
      mul_nonneg (nonneg _ _ _) (nonneg _ _ _))
  have h := sum_le_sum (s:=A) (fun y hy => mul_le_mul_of_nonneg_left
    (min y hy) (nonneg m x y))
  rw [← sum_mul] at h
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  have k := h.trans (sum_le_sum (fun z _ => step z))
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left hx,sum_const,nsmul_eq_mul,← mul_sum] at k
  unfold n at lo
  omega

end Book.PageParity.Wave.Ten

/-! ## PageHeavy -/

/-!
# Offsets of weight at least two in a cycle block
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

omit [Fintype X] in
theorem move {M : X → X → ℤ} (h : Symmetry G M) (i j : I) (x y : Z) :
    M (F.e (i,x)) (F.e (j,y)) = M (base F i) (F.e (j,y-x)) := by
  have u := h (r x) (F.e (i,0)) (F.e (j,y-x))
  rw [F.shift,F.shift,add_zero,add_sub_cancel] at u
  exact u

abbrev weight (i j : I) (t : Z) := D.W (base F i) (F.e (j,t))

def heavy (i j : I) := univ.filter (fun t : Z => t ≠ 0 ∧ 2 ≤ weight F D i j t)

theorem mem_heavy (i j : I) (t : Z) :
    t ∈ heavy F D i j ↔ t ≠ 0 ∧ 2 ≤ weight F D i j t := by
  simp [heavy]

theorem heavy_bound (i j : I) : 2*((heavy F D i j).card:ℤ) ≤ U F D i j := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum (fun t h => ((mem_heavy F D i j t).mp h).2))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => D.nonneg _ _)

private theorem count_heavy (i j : I) :
    (∑ x : Z, if x ∈ heavy F D i j then (1:ℤ) else 0)- 
      (if (0:Z) ∈ heavy F D i j then 1 else 0)=((heavy F D i j).card:ℤ) := by
  have z : (0:Z) ∉ heavy F D i j := by simp [mem_heavy]
  rw [← sum_filter,show univ.filter (fun x => x ∈ heavy F D i j)=heavy F D i j by ext; simp]
  simp [z]

include T in
theorem five_heavy (i j : I) : 5 ∣ ((heavy F D i j).card:ℤ) := by
  rw [← count_heavy]
  have u := multiple (p:=5) (by decide) T.nz T.ne T.power
    (fun x => if x ∈ heavy F D i j then (1:ℤ) else 0)
    (fun t => by simp [mem_heavy,T.nz,weight,dilated F T D.invW])
  exact u

theorem two_heavy (i : I) : 2 ∣ ((heavy F D i i).card:ℤ) := by
  rw [← count_heavy]
  exact symmetric_sum (fun x => if x ∈ heavy F D i i then (1:ℤ) else 0)
    (fun t => by simp [mem_heavy,weight,reflected F D.invW D.symW])

include T in
theorem heavy_within (i : I) : (heavy F D i i).card ≤ 10 := by
  have e := five_heavy F D T i i
  have d := two_heavy F D i
  have b := heavy_bound F D i i
  have l : ∃ j : I, i ≠ j := (exists_ne i).imp (fun _ h => Ne.symm h)
  obtain ⟨j,n⟩ := l
  have w := shapes F D T n
  omega

include T in
theorem stable_ten (i : I) {a : Z} (ha : a ∈ ten) (t : Z) :
    weight F D i i (a*t)=weight F D i i t :=
  ten_orbit (weight F D i i) T.ne T.power (dilated F T D.invW i i)
    (reflected F D.invW D.symW i) ha t

include T in
theorem single_coset (i : I) {x y : Z} (hx : x ∈ heavy F D i i) (hy : y ∈ heavy F D i i) :
    y/x ∈ ten := by
  obtain ⟨n,e⟩ := (mem_heavy F D i i x).mp hx
  let A := ten.image (· * x)
  have count : A.card=10 := (card_image_of_injective _ (mul_left_injective₀ n)).trans ten_card
  have sub : A ⊆ heavy F D i i := by
    intro u h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (mem_heavy _ _ _ _ _).mpr ⟨mul_ne_zero (ten_nonzero _ ha) n,by
      rw [stable_ten F D T i ha]
      exact e⟩
  have eq := eq_of_subset_of_card_le sub (by rw [count]; exact heavy_within F D T i)
  rw [← eq] at hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  rw [mul_div_cancel_right₀ _ n]
  exact ha

end Book.PageParity.Wave

/-! ## PageCoincide -/

/-!
# Intrinsically recognizing the 71 sets of four points

For either remaining diagonal, the edges of weight at least two
which lie on triangles are exactly the edges with equal second coordinate.
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Fintype X] {r : Z → G}
    (F : Frame r X) (D : Data G X) (T : Dilates F.e 5 G)

include T in
theorem heavy_cross (d : D.d ≠ -1) {i j : I} (ne : i ≠ j) (x y : Z) :
    2 ≤ D.W (F.e (i,x)) (F.e (j,y)) ↔ x=y := by
  have s := shapes F D T ne
  rw [move F D.invW]
  constructor
  · intro a
    by_contra n
    have m := (mem_heavy F D i j (y-x)).mpr ⟨sub_ne_zero.mpr (Ne.symm n),a⟩
    have h := card_pos.mpr (show (heavy F D i j).Nonempty from ⟨_,m⟩)
    have u := heavy_bound F D i j
    have v := five_heavy F D T i j
    omega
  intro e
  rw [e,sub_self]
  have u := fixed_residue F T (by decide) D.invW i j
  change (5:ℤ) ∣ U F D i j-D.W (base F i) (F.e (j,0)) at u
  have a := D.nonneg (base F i) (F.e (j,0))
  omega

theorem heavy_inside {i : I} {x y : Z} (h : 2 ≤ D.W (F.e (i,x)) (F.e (i,y))) :
    y-x ∈ heavy F D i i := by
  have n : y ≠ x := by intro e; rw [e,D.zeroW] at h; omega
  exact (mem_heavy F D i i _).mpr ⟨sub_ne_zero.mpr n,by rwa [move F D.invW] at h⟩

include T in
theorem no_heavy_triangle {i : I} {x y z : Z}
    (a : 2 ≤ D.W (F.e (i,x)) (F.e (i,y)))
    (b : 2 ≤ D.W (F.e (i,x)) (F.e (i,z)))
    (c : 2 ≤ D.W (F.e (i,y)) (F.e (i,z))) : False := by
  have m := heavy_inside F D a
  have v := single_coset F D T i m (heavy_inside F D b)
  have w := single_coset F D T i m (heavy_inside F D c)
  have u := single_coset F D T i m m
  apply triangle_free v w
  rwa [← sub_div,show z-x-(z-y)=y-x by ring]

def together (x y : X) := x=y ∨
  (2 ≤ D.W x y ∧ ∃ z, 2 ≤ D.W x z ∧ 2 ≤ D.W y z)

theorem together_inv (g : G) {x y : X} (h : together D x y) : together D (g • x) (g • y) := by
  rcases h with rfl|⟨a,z,b,c⟩
  · exact Or.inl rfl
  exact Or.inr ⟨by rwa [D.invW],g • z,by rwa [D.invW],by rwa [D.invW]⟩

include T in
theorem together_iff (d : D.d ≠ -1) (i j : I) (x y : Z) :
    together D (F.e (i,x)) (F.e (j,y)) ↔ x=y := by
  constructor
  · rintro (e|⟨a,z,b,c⟩)
    · exact congrArg Prod.snd (F.e.injective e)
    by_cases n : i=j
    · subst j
      obtain ⟨⟨k,t⟩,rfl⟩ := F.e.surjective z
      by_cases h : i=k
      · subst k
        exact (no_heavy_triangle F D T a b c).elim
      have p := (heavy_cross F D T d h x t).mp b
      have q := (heavy_cross F D T d h y t).mp c
      exact p.trans q.symm
    exact (heavy_cross F D T d n x y).mp a
  rintro rfl
  by_cases e : i=j
  · exact Or.inl (by rw [e])
  obtain ⟨k,l,h⟩ := All.extend i j e
  exact Or.inr ⟨(heavy_cross F D T d h.ij x x).mpr rfl,F.e (k,x),
    (heavy_cross F D T d h.ik x x).mpr rfl,(heavy_cross F D T d h.jk x x).mpr rfl⟩

end Book.PageParity.Wave
