import BookRamsey
import Mathlib.Data.ZMod.Basic

/-! ## Plane5Act -/

/-!
# Five-layer conference matrices, action on centred line indicators

At each parallel class in an affine plane of order q², the nonconstant
part uses just two of the four off-diagonal blocks. The inner Paley matrix
and a permutation reversing its signs produce a cancelling pair. This
argument works over the integers without Fourier analysis.
-/

namespace Book.Plane5
open Finset

abbrev Layer := ZMod 5

variable {R V K : Type}

def lin [Fintype R] (w f : R → ℤ) := ∑ i, w i * f i

theorem split [Fintype R] (w : R → ℤ) (a b c d e : ℤ)
    (f g h j k : R → ℤ) :
    lin w (fun i => a*f i + b*g i + c*h i + d*j i + e*k i) =
      a*lin w f + b*lin w g + c*lin w h + d*lin w j + e*lin w k := by
  unfold lin
  simp only [mul_add,sum_add_distrib,mul_sum]
  repeat' apply congrArg₂ (· + ·)
  all_goals exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem swap [Fintype R] [Fintype K] (w : R → ℤ) (v : K → ℤ) (f : K → R → ℤ) :
    lin v (fun t => lin w (f t)) = lin w (fun i => lin v (fun t => f t i)) := by
  simp only [lin,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype K] [DecidableEq K]
variable (π : V → K) (P : K → K → ℤ)

def blk (a : Layer) (x : Layer × V) : ℤ := if x.1 = a then 1 else 0

def point (a : Layer) (u : K) (x : Layer × V) : ℤ :=
  blk a x * (if π x.2 = u then 1 else 0)

def center (a : Layer) (u : K) (x : Layer × V) : ℤ :=
  (Fintype.card K : ℤ) * point π a u x - blk a x

def wave (a : Layer) (u : K) (x : Layer × V) : ℤ :=
  blk a x * P (π x.2) u

private theorem full (hp : Conference P) (u t : K) :
    dot P u t = (Fintype.card K:ℤ) * (if u=t then 1 else 0) - 1 := by
  by_cases e : u=t
  · subst t
    have sq (v : K) : P u v * P u v = 1 - (if u=v then 1 else 0) := by
      by_cases h : u=v
      · simp [h,hp.diag]
      rcases hp.valid.2 u v h with h'|h' <;> simp [h,h']
    simp [dot,sq,sum_sub_distrib]
  · simp [e,hp.corr u t e]

private theorem center_pair (hp : Conference P) (s : K ≃ K) (r : ℤ)
    (hs : ∀ i j, P i j = r * P (s i) (s j)) (a : Layer) (t : K) (x : Layer × V) :
    lin (P t) (fun u => center π a (s u) x) =
      r * Fintype.card K * wave π P a (s t) x := by
  have z : ∑ u, P t u = 0 := hp.balanced t
  unfold lin center point wave
  simp only [mul_sub,sum_sub_distrib,←sum_mul,z,zero_mul,sub_zero]
  simp only [mul_ite,mul_one,mul_zero,← s.symm_apply_eq]
  rw [sum_ite_eq, ite_eq_left (mem_univ _),hs, s.apply_symm_apply,hp.valid.1]
  ring

private theorem wave_pair (hp : Conference P) (s : K ≃ K) (r : ℤ)
    (hs : ∀ i j, P i j = r * P (s i) (s j)) (a : Layer) (t : K) (x : Layer × V) :
    lin (P t) (fun u => wave π P a (s u) x) =
      r * center π a (s t) x := by
  have f (u : K) : P t u * (blk a x * P (π x.2) (s u)) =
      r * blk a x * (P (π x.2) (s u) * P (s t) (s u)) := by
    rw [hs t u]
    ring
  simp only [lin,wave,f,←mul_sum]
  rw [s.sum_comp (fun u => P (π x.2) u * P (s t) u)]
  change r * blk a x * dot P (π x.2) (s t) = _
  rw [full P hp]
  unfold center point
  ring

variable [Fintype V] (M : Layer × V → Layer × V → ℤ)

/-- The two directions connecting layer b to its neighbours along a fixed class. -/
def Action (s : K ≃ K) (i : Layer) (c k d : ℤ) : Prop :=
  ∀ (b : Layer) (t : K) (x : Layer × V),
    lin (M x) (center π b t) =
      (c*Fintype.card K)*wave π P b t x +
      d*center π (b-i) (s t) x + (k*Fintype.card K)*wave π P (b-i) (s t) x +
      d*center π (b+i) (s.symm t) x + (-k*Fintype.card K)*wave π P (b+i) (s.symm t) x

private theorem wave_action (hp : Conference P) (s : K ≃ K)
    (hs : ∀ i j, P i j = -1 * P (s i) (s j))
    (i : Layer) (c k d : ℤ) (h : Action π P M s i c k d)
    (b : Layer) (t : K) (x : Layer × V) :
    lin (M x) (wave π P b t) =
      c*center π b t x +
      (-d)*wave π P (b-i) (s t) x + (-k)*center π (b-i) (s t) x +
      (-d)*wave π P (b+i) (s.symm t) x + k*center π (b+i) (s.symm t) x := by
  have hi (i j : K) : P i j = 1 * P ((Equiv.refl K) i) ((Equiv.refl K) j) := by simp
  have ht (i j : K) : P i j = -1 * P (s.symm i) (s.symm j) := by
    rw [hs (s.symm i) (s.symm j)]
    simp
  have ni : (Fintype.card K : ℤ) ≠ 0 := by
    have : Nonempty K := ⟨t⟩
    exact_mod_cast Fintype.card_ne_zero
  have z := congrArg (lin (P t)) (funext fun u => h b u x)
  rw [swap (M x) (P t) (center π b)] at z
  have zc (y : Layer × V) :
      lin (P t) (fun u => center π b u y) = (Fintype.card K : ℤ)*wave π P b t y := by
    simpa using center_pair π P hp _ _ hi b t y
  have zw : lin (P t) (fun u => wave π P b u x) = center π b t x := by
    simpa using wave_pair π P hp _ _ hi b t x
  have zz : lin (M x) (fun y => lin (P t) (fun u => center π b u y)) =
      (Fintype.card K : ℤ) * lin (M x) (wave π P b t) := by
    simp_rw [zc]
    simp only [lin,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [zz, split, zw, center_pair π P hp _ _ hs, wave_pair π P hp _ _ hs,
    center_pair π P hp _ _ ht, wave_pair π P hp _ _ ht] at z
  apply mul_left_cancel₀ ni
  rw [z]
  ring

set_option maxHeartbeats 500000 in
theorem center_square (hp : Conference P) (s : K ≃ K)
    (hs : ∀ i j, P i j = -1 * P (s i) (s j))
    (i : Layer) (c k d : ℤ) (hc : c^2 = Fintype.card K)
    (hk : k^2 = Fintype.card K) (hd : d^2 = (Fintype.card K:ℤ)^2)
    (h : Action π P M s i c k d) (b : Layer) (t : K) (x : Layer × V) :
    lin (M x) (fun y => lin (M y) (center π b t)) =
      5*(Fintype.card K:ℤ)^2 * center π b t x := by
  have hw := wave_action π P M hp s hs i c k d h
  simp_rw [h b t]
  rw [split,hw,h (b-i),hw,h (b+i),hw]
  simp only [s.apply_symm_apply,s.symm_apply_apply,sub_add_cancel,add_sub_cancel_right]
  ring_nf
  simp only [hc,hk,hd]
  ring

end Book.Plane5

/-! ## Plane5Check -/

/-!
# Reconstruction from the parallel classes

The centred indicators on a finite affine plane add to a multiple of
each point indicator minus the constant function. The action on constants
is the order-five conference matrix times the order of the plane.
-/

namespace Book.Plane5
open Finset

def pent (a b : Layer) : ℤ :=
  if a = b then 0 else if b = a+1 ∨ a = b+1 then 1 else -1

private theorem pent_sum : ∀ a, ∑ b, pent a b = 0 := by decide +kernel
private theorem pent_dot : ∀ a b, ∑ j, pent a j * pent j b =
    5 * (if a=b then 1 else 0) - 1 := by decide +kernel

variable {R V K I : Type}

theorem lin_sum [Fintype R] [Fintype I] (w : R → ℤ) (f : I → R → ℤ) :
    ∑ i, lin w (f i) = lin w (fun x => ∑ i, f i x) := by
  simp only [lin,mul_sum]
  rw [sum_comm]

variable [Fintype V] [Fintype K] [DecidableEq K]
variable (M : Layer × V → Layer × V → ℤ)

def Rows (n : ℤ) : Prop :=
  ∀ (x : Layer × V) (b : Layer), ∑ y : V, M x (b,y) = n * pent x.1 b

private theorem rows_zero (n : ℤ) (h : Rows M n) (x : Layer × V) :
    row M x = 0 := by
  unfold Rows at h
  rw [row,Fintype.sum_prod_type]
  simp_rw [h]
  rw [← mul_sum,pent_sum,mul_zero]

private theorem blk_square (n : ℤ) (h : Rows M n) (x : Layer × V) (a : Layer) :
    lin (M x) (fun y => lin (M y) (blk a)) =
      n^2 * (5 * blk a x - 1) := by
  unfold Rows at h
  have b (y : Layer × V) : lin (M y) (blk a) = n * pent y.1 a := by
    rw [lin,Fintype.sum_prod_type]
    simp [blk,mul_ite,h]
  simp_rw [b]
  rw [lin,Fintype.sum_prod_type]
  simp only [←sum_mul,h]
  have p (i : Layer) : n * pent x.1 i * (n * pent i a) =
      n^2 * (pent x.1 i * pent i a) := by ring
  simp_rw [p]
  rw [←mul_sum,pent_dot]
  rfl

variable [DecidableEq V] [Fintype I]

/-- Every two distinct points lie together in one parallel class. -/
def Classes (π : I → V → K) : Prop :=
  ∀ u v : V, ∑ i, (if π i u = π i v then (1:ℤ) else 0) =
    1 + (Fintype.card K:ℤ) * (if u=v then 1 else 0)

omit [Fintype V] in
private theorem recover (π : I → V → K) (hc : Classes π)
    (hi : Fintype.card I = Fintype.card K + 1)
    (y x : Layer × V) :
    ∑ i, center (π i) y.1 (π i y.2) x =
      (Fintype.card K:ℤ)^2 * (if x=y then 1 else 0) - blk y.1 x := by
  unfold Classes at hc
  simp only [center,point,sum_sub_distrib,←mul_sum,hc,sum_const,card_univ,hi,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,blk,Prod.ext_iff]
  by_cases h : x.1 = y.1 <;> by_cases v : x.2 = y.2 <;> simp [h,v]; ring

private theorem recovered_dot (π : I → V → K) (hc : Classes π)
    (hi : Fintype.card I = Fintype.card K + 1)
    (hs : ∀ u v, M u v = M v u) (rows : Rows M (Fintype.card K))
    (y x : Layer × V) :
    ∑ i, lin (M x) (fun z => lin (M z) (center (π i) y.1 (π i y.2))) =
      (Fintype.card K:ℤ)^2 * (dot M x y - (5 * blk y.1 x - 1)) := by
  rw [lin_sum (M x) (fun i z => lin (M z) (center (π i) y.1 (π i y.2)))]
  simp_rw [lin_sum _ (fun i => center (π i) y.1 (π i y.2)),recover π hc hi]
  have f (z : Layer × V) :
      lin (M z) (fun v => (Fintype.card K:ℤ)^2*(if v=y then 1 else 0) - blk y.1 v) =
      M y z*(Fintype.card K:ℤ)^2 - lin (M z) (blk y.1) := by
    simp [lin,mul_sub,sum_sub_distrib,mul_ite,hs z y]
  simp_rw [f]
  rw [mul_sub, ←blk_square M _ rows]
  simp only [lin,mul_sub,sum_sub_distrib,dot,←mul_assoc,←sum_mul]
  ring

/-- A common line-wise action suffices to prove the conference identity. -/
theorem checked (π : I → V → K) (hc : Classes π)
    (hi : Fintype.card I = Fintype.card K + 1)
    (hv : Valid M) (diag : ∀ x, M x x = 0) (rows : Rows M (Fintype.card K))
    (P : K → K → ℤ) (hp : Conference P) (s : K ≃ K)
    (hs : ∀ i j, P i j = -1 * P (s i) (s j))
    (acts : ∀ m, ∃ i c k d, c^2 = (Fintype.card K:ℤ) ∧ k^2 = (Fintype.card K:ℤ) ∧
      d^2 = (Fintype.card K:ℤ)^2 ∧ Action (π m) P M s i c k d) [Nonempty K] :
    Conference M := by
  refine ⟨hv,diag,rows_zero M _ rows,?_⟩
  intro x y ne
  have a (m : I) : lin (M x) (fun z => lin (M z) (center (π m) y.1 (π m y.2))) =
      5*(Fintype.card K:ℤ)^2 * center (π m) y.1 (π m y.2) x := by
    obtain ⟨i,c,k,d,hc,hk,hd,h⟩ := acts m
    exact center_square (π m) P M hp s hs i c k d hc hk hd h _ _ _
  have z := sum_congr (s₁ := univ) rfl (fun m _ => a m)
  rw [recovered_dot M π hc hi hv.1 rows,←mul_sum,recover π hc hi,ite_eq_right ne] at z
  have nz : (Fintype.card K : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  linear_combination z

end Book.Plane5

/-! ## Plane5Cone -/

/-!
# Sums on the lines of an affine plane

A direction l is a point of the projective line K ∪ {∞}, with ∞ encoded
by none. Each line through zero carries a constant w(l) plus a multiple
a(l) of the quadratic character of the line parameter.
-/

namespace Book.Plane5
open Finset
noncomputable section

variable {K : Type} [Field K]
abbrev Plane (K : Type) := K × K
abbrev Dir (K : Type) := Option K

def ray : Dir K → K → Plane K
  | none, t => (0,t)
  | some l, t => (t,l*t)

def proj : Dir K → Plane K → K
  | none, x => x.1
  | some m, x => x.2 - m*x.1

def det : Dir K → Dir K → K
  | none, none => 0
  | some _, none => 1
  | none, some _ => 1
  | some m, some l => l-m

theorem proj_sub (m : Dir K) (x y : Plane K) :
    proj m (x-y) = proj m x - proj m y := by
  cases m <;> simp [proj]; ring

def dilation (s : K) (x : Plane K) : Plane K := (s*x.1,s*x.2)

theorem proj_mul (m : Dir K) (x : Plane K) (s : K) :
    proj m (dilation s x) = s * proj m x := by
  cases m <;> simp [proj,dilation]; ring

theorem dilate (s : K) (hs : s ≠ 0) : ∃ e : Plane K ≃ Plane K, ∀ x, e x = dilation s x :=
  ⟨Equiv.prodCongr (Equiv.mulLeft₀ s hs) (Equiv.mulLeft₀ s hs), fun _ => rfl⟩

private theorem coord (m l : Dir K) (u : K) :
    proj m (ray l u) = det m l * u := by
  cases m <;> cases l <;> simp [det,proj,ray,sub_mul]

private theorem det_zero (m l : Dir K) : det m l = 0 ↔ m=l := by
  cases m <;> cases l <;> simp [det,sub_eq_zero,eq_comm]

private theorem ray_zero (l : Dir K) (u : K) : ray l u = 0 ↔ u = 0 := by
  cases l <;> simp [ray,Prod.ext_iff]; exact fun h => Or.inr h

private theorem on_ray (x : Plane K) (hx : x ≠ 0) :
    ∃ (l : Dir K) (t : K), t ≠ 0 ∧ ray l t = x := by
  rcases x with ⟨a,b⟩
  by_cases h : a = 0
  · subst a
    exact ⟨none,b,fun e => hx (by rw [e]; rfl),rfl⟩
  · exact ⟨some (b/a),a,h,Prod.ext rfl (div_mul_cancel₀ b h)⟩

private theorem ray_eq (l i : Dir K) (u t : K) (ht : t ≠ 0) :
    ray i u = ray l t ↔ l = i ∧ t = u := by
  constructor
  · intro h
    have z : det i l * t = 0 := by
      rw [←coord,←h,coord,(det_zero i i).mpr rfl,zero_mul]
    have he := (det_zero i l).mp ((mul_eq_zero.mp z).resolve_right ht)
    subst i
    cases l <;> simp [ray] at h ⊢ <;> simp [h]
  · rintro ⟨rfl,rfl⟩
    rfl

variable [Fintype K] [DecidableEq K]

theorem classes : Classes (proj (K := K)) := by
  intro u v
  by_cases h : u = v
  · simp [h,Dir,Fintype.card_option,add_comm]
  obtain ⟨l,t,ht,hl⟩ := on_ray (u-v) (sub_ne_zero.mpr h)
  have e (i : Dir K) : proj i u = proj i v ↔ i=l := by
    rw [← sub_eq_zero,←proj_sub,←hl,coord,mul_eq_zero,or_iff_left ht,det_zero]
  simp [e,h]

def cone (a w : Dir K → ℤ) (x : Plane K) : ℤ :=
  ∑ l : Dir K, ∑ u : K, if ray l u = x then a l * quadraticChar K u + w l else 0

theorem cone_zero (a w : Dir K → ℤ) : cone a w 0 = ∑ l, w l := by
  simp [cone,ray_zero]

theorem cone_ray (a w : Dir K → ℤ) (l : Dir K) (t : K) (ht : t ≠ 0) :
    cone a w (ray l t) = a l * quadraticChar K t + w l := by
  simp only [cone,ray_eq l _ _ t ht,ite_and]
  rw [sum_eq_single l]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

theorem cone_sign (a w : Dir K → ℤ)
    (coeff : ∀ l, (Sign (a l) ∧ w l = 0) ∨ (a l = 0 ∧ Sign (w l))) (x : Plane K)
    (hx : x ≠ 0) : Sign (cone a w x) := by
  obtain ⟨l,t,ht,rfl⟩ := on_ray x hx
  rw [cone_ray a w l t ht]
  rcases coeff l with ⟨h,z⟩|⟨z,h⟩
  · rcases h with h|h <;> rcases quadraticChar_dichotomy ht with d|d <;> simp [Sign,h,z,d]
  · simpa [z] using h

theorem cone_even (h : Fintype.card K % 4 = 1) (a w : Dir K → ℤ) (x : Plane K) :
    cone a w (-x) = cone a w x := by
  by_cases hx : x=0
  · simp [hx]
  obtain ⟨l,t,ht,rfl⟩ := on_ray x hx
  have e : -ray l t = ray l (-t) := by cases l <;> simp [ray]
  have p := (paley_conference h).valid.1 t 0
  rw [e,cone_ray a w l _ (neg_ne_zero.mpr ht),cone_ray a w l _ ht]
  rw [show quadraticChar K (-t) = quadraticChar K t by simpa [paley] using p.symm]

private theorem cone_sum (a w : Dir K → ℤ) (f : Plane K → ℤ) :
    ∑ x : Plane K, cone a w x * f x =
    ∑ l : Dir K, ∑ u : K, (a l * quadraticChar K u + w l) * f (ray l u) := by
  simp only [cone,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro l _
  rw [sum_comm]
  simp [ite_mul]

theorem cone_total (h : Fintype.card K % 4 = 1) (a w : Dir K → ℤ) :
    ∑ x, cone a w x = (Fintype.card K:ℤ) * ∑ l, w l := by
  have hc : ringChar K ≠ 2 := by
    rw [Ne,FiniteField.even_card_iff_char_two]
    omega
  have z := cone_sum a w (fun _ => 1)
  simpa only [sum_add_distrib,←mul_sum,quadraticChar_sum_zero hc,mul_one,mul_zero,zero_add,
    sum_const,card_univ,nsmul_eq_mul] using z

def transform (a : Dir K → ℤ) (m : Dir K) : ℤ :=
  ∑ l, a l * quadraticChar K (det m l)
 
def along (f : Plane K → ℤ) (m : Dir K) (t : K) : ℤ :=
  ∑ x, f x * (if proj m x = t then 1 else 0)

private theorem single_ray (h : Fintype.card K % 4 = 1) (a w : Dir K → ℤ)
    (m l : Dir K) (t : K) :
    ∑ u : K, (a l * quadraticChar K u + w l) * (if proj m (ray l u) = t then 1 else 0) =
      (a l * quadraticChar K (det m l)) * quadraticChar K t + w l +
      (if m=l then w l * ((Fintype.card K:ℤ) * (if t=0 then 1 else 0) - 1) else 0) := by
  by_cases e : m=l
  · subst l
    have hc : ringChar K ≠ 2 := by
      rw [Ne,FiniteField.even_card_iff_char_two]
      omega
    simp only [coord,(det_zero m m).mpr rfl,zero_mul,←sum_mul,sum_add_distrib,←mul_sum,
      quadraticChar_sum_zero hc,quadraticChar_zero,sum_const,card_univ,nsmul_eq_mul,↓reduceIte]
    simp only [eq_comm (a:=(0 : K)) (b:=t)]
    ring
  · have ne := mt (det_zero m l).mp e
    have d (u : K) : det m l * u = t ↔ u = t / det m l := by rw [mul_comm,eq_div_iff ne]
    simp only [coord,d,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,ite_eq_right e,
      add_zero]
    have z : quadraticChar K (t / det m l) = quadraticChar K (det m l) * quadraticChar K t := by
      rw [←one_mul (quadraticChar K (t / det m l)), ←quadraticChar_sq_one ne,
        pow_two,mul_assoc,←map_mul,mul_div_cancel₀ _ ne]
    rw [z]
    ring

theorem cone_along (h : Fintype.card K % 4 = 1) (a w : Dir K → ℤ) (m : Dir K) (t : K) :
    along (cone a w) m t = transform a m * quadraticChar K t + (∑ l, w l) +
      w m * ((Fintype.card K:ℤ) * (if t=0 then 1 else 0) - 1) := by
  rw [along,cone_sum a w (fun x => if proj m x = t then 1 else 0)]
  simp only [single_ray h,sum_add_distrib,←sum_mul,transform,sum_ite_eq,mem_univ,↓reduceIte]

end
end Book.Plane5

/-! ## Plane5Masks -/

/-!
# Two sign eigenvectors on the projective line

Take sign eigenvectors a,b of the symmetric bordered Paley matrix of
order q²+1, for the eigenvalues q and −q. Their agreement and disagreement
sets have the same odd size. On either set one can choose signs summing
to one, which supplies the constant part of an off-diagonal block.
-/

namespace Book.Plane5
open Finset
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

structure Pair (K : Type) [Field K] [Fintype K] [DecidableEq K] (q : ℤ) where
  a : Dir K → ℤ
  b : Dir K → ℤ
  sa : ∀ l, Sign (a l)
  sb : ∀ l, Sign (b l)
  ta : ∀ m, transform a m = q * a m
  tb : ∀ m, transform b m = -q * b m

theorem sign_sq {x : ℤ} (h : Sign x) : x^2 = 1 := by rcases h with h|h <;> rw [h] <;> decide

variable {q : ℤ}

private theorem swap_transform (hc : Fintype.card K % 4 = 1) (a b : Dir K → ℤ) :
    ∑ m, a m * transform b m = ∑ l, transform a l * b l := by
  have e (m l : Dir K) : quadraticChar K (det m l) = quadraticChar K (det l m) := by
    cases m <;> cases l <;> try rfl
    exact (paley_conference hc).valid.1 _ _
  simp only [transform,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  rw [e m l]
  ring

namespace Pair
variable (r : Pair K q)

theorem perp (hc : Fintype.card K % 4 = 1) (hq : 0 < q) :
    ∑ l, r.a l * r.b l = 0 := by
  have z := swap_transform hc r.a r.b
  simp_rw [r.ta,r.tb,mul_assoc,mul_left_comm (r.a _) (-q),←mul_sum] at z
  have : 2*q * (∑ l, r.a l * r.b l) = 0 := by linear_combination -z
  exact (mul_eq_zero.mp this).resolve_left (by omega)

def mask (e : ℤ) (l : Dir K) : ℤ := if r.b l = e * r.a l then r.a l else 0

theorem twice {e : ℤ} (he : Sign e) (l : Dir K) :
    2*r.mask e l = r.a l + e*r.b l := by
  rcases he with h|h <;> rcases r.sa l with s|s <;> rcases r.sb l with t|t <;>
    simp [mask,s,t,h]

theorem transform_mask {e : ℤ} (he : Sign e) (m : Dir K) :
    transform (r.mask e) m = if r.b m = e * r.a m then 0 else q * r.a m := by
  have z : 2*transform (r.mask e) m = transform r.a m + e * transform r.b m := by
    simp only [transform,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [←mul_assoc,r.twice he]
    ring
  rw [r.ta,r.tb] at z
  rcases he with h|h <;> rcases r.sa m with s|s <;> rcases r.sb m with t|t <;>
    simp [s,t,h] at z ⊢ <;> omega

private theorem size {e : ℤ} (he : Sign e) (hc : Fintype.card K % 4 = 1) (hq : 0 < q) :
    2 * #{l : Dir K | r.b l ≠ e*r.a l} = Fintype.card K + 1 := by
  have z (l : Dir K) :
      2*(if r.b l ≠ e*r.a l then (1:ℤ) else 0) = 1 - e*(r.a l*r.b l) := by
    rcases he with h|h <;> rcases r.sa l with s|s <;> rcases r.sb l with t|t <;> simp [s,t,h]
  have w := sum_congr (s₁ := univ) rfl fun l _ => z l
  simp only [sum_sub_distrib,←mul_sum,r.perp hc hq,mul_zero,sub_zero] at w
  rw [←sum_filter] at w
  simp only [sum_const,card_univ,Fintype.card_option,nsmul_eq_mul,mul_one] at w
  exact_mod_cast w

structure Weight (e : ℤ) where
  w : Dir K → ℤ
  total : ∑ l, w l = 1
  zero : ∀ l, r.b l = e*r.a l → w l = 0
  sign : ∀ l, r.b l ≠ e*r.a l → Sign (w l)

theorem weight {e : ℤ} (he : Sign e) (hc : Fintype.card K % 4 = 1) (hq : 0 < q) :
    Nonempty (r.Weight e) := by
  let A : Finset (Dir K) := {l : Dir K | r.b l ≠ e*r.a l}
  have z : 2*A.card = Fintype.card K + 1 := r.size he hc hq
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq (show A.card/2 ≤ A.card by omega)
  let w (l : Dir K) : ℤ := (if l ∈ A then 1 else 0) - 2*(if l ∈ B then 1 else 0)
  refine ⟨w,?_,?_,?_⟩
  · simp only [w,sum_sub_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_one,
      filter_mem_eq_inter,univ_inter]
    omega
  · intro l hl
    have a : l ∉ A := by simp [A,hl]
    have b : l ∉ B := fun h => a (sub h)
    simp [w,a,b]
  · intro l hl
    have a : l ∈ A := by simp [A,hl]
    by_cases b : l ∈ B <;> simp [w,a,b,Sign]

end Pair
end
end Book.Plane5

/-! ## Plane5Field -/

/-!
# Opposite sign eigenvectors from an arbitrary quadratic finite extension

In coordinates x = r u + t v the sign only depends on v. On each affine
line parallel to rF the quadratic character sums to −χ(r), except on rF
itself. The exceptional sum is (q−1)χ(r). This yields an eigenvector
with eigenvalue qχ(r) after adjoining χ(r) at infinity.
-/

namespace Book.Plane5
open Finset
noncomputable section

variable {F K : Type} [Field F] [Field K]

theorem odd_square {q : ℕ} (h : Odd q) : q^2 % 4 = 1 := by
  obtain ⟨t,rfl⟩ := h
  rw [show (2*t+1)^2 = 4*(t*t+t)+1 by ring]
  omega

variable [Fintype F] [Fintype K] [DecidableEq K] (f : F →+* K)

private theorem embedded (ho : Odd (Fintype.card F))
    (hc : Fintype.card K = (Fintype.card F)^2) (u : F) (hu : u ≠ 0) :
    quadraticChar K (f u) = 1 := by
  have hn : f u ≠ 0 := (map_ne_zero_iff f f.injective).mpr hu
  have h2 : ringChar K ≠ 2 := by
    have : Fintype.card K % 4 = 1 := by rw [hc]; exact odd_square ho
    rw [Ne,FiniteField.even_card_iff_char_two]
    omega
  rw [quadraticChar_one_iff_isSquare hn,FiniteField.isSquare_iff h2 hn]
  obtain ⟨m,hm⟩ := ho
  have z : Fintype.card K / 2 = (Fintype.card F - 1) * (m+1) := by
    rw [hc,hm,Nat.add_sub_cancel,show (2*m+1)^2 = 2*(2*m*(m+1))+1 by ring]
    omega
  rw [z,pow_mul,←map_pow,FiniteField.pow_card_sub_one_eq_one u hu,map_one,one_pow]

private theorem chart (ho : Odd (Fintype.card F)) (hc : Fintype.card K = (Fintype.card F)^2)
    (r t : K) (hr : Sign (quadraticChar K r))
    (ht : quadraticChar K t = -quadraticChar K r) :
    ∃ e : (F × F) ≃ K, ∀ u v, e (u,v) = r * f u + t * f v := by
  let g (x : F × F) := r * f x.1 + t * f x.2
  have hn : r ≠ 0 := by
    intro z
    simp [z,Sign] at hr
  have inj : Function.Injective g := by
    rintro ⟨u,v⟩ ⟨a,b⟩ h
    change r * f u + t * f v = r * f a + t * f b at h
    have z : r * f (u-a) = t * f (b-v) := by
      rw [map_sub,map_sub]
      linear_combination h
    have s : b=v := by
      by_contra ne
      have d := congrArg (quadraticChar K) z
      rw [map_mul,map_mul,ht,embedded f ho hc _ (sub_ne_zero.mpr ne)] at d
      by_cases hv : u=a
      · simp only [hv,sub_self,map_zero,quadraticChar_zero,mul_zero,mul_one] at d
        rcases hr with hr|hr <;> omega
      · rw [embedded f ho hc _ (sub_ne_zero.mpr hv)] at d
        rcases hr with hr|hr <;> omega
    subst b
    have d := mul_left_cancel₀ hn (add_right_cancel h)
    rw [f.injective d]
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by rw [Fintype.card_prod,hc,pow_two]⟩
  exact ⟨Equiv.ofBijective g bij,fun _ _ => rfl⟩

variable [DecidableEq F]

private theorem line (ho : Odd (Fintype.card F)) (hc : Fintype.card K = (Fintype.card F)^2)
    (r t : K) (e : (F × F) ≃ K) (he : ∀ u v, e (u,v) = r * f u + t * f v)
    (v : F) : ∑ u, quadraticChar K (e (u,v)) =
      quadraticChar K r * ((Fintype.card F:ℤ) * (if v=0 then 1 else 0) - 1) := by
  let S (b : F) := ∑ u, quadraticChar K (e (u,b))
  have zero : S 0 = quadraticChar K r * ((Fintype.card F:ℤ) - 1) := by
    have z (u : F) : quadraticChar K (e (u,0)) =
        quadraticChar K r * (1 - if u=0 then 1 else 0) := by
      by_cases h : u=0
      · simp [he,h]
      simp only [he, map_zero,mul_zero,add_zero,map_mul,embedded f ho hc u h,ite_eq_right h,sub_zero]
    simp only [S,z,←mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,
      nsmul_eq_mul,mul_one]
  have same (b : F) (hb : b ≠ 0) : S b = S 1 := by
    have z (u : F) : e (u*b,b) = e (u,1) * f b := by
      simp only [he,map_mul,map_one]
      ring
    unfold S
    rw [←Equiv.sum_comp (Equiv.mulRight₀ b hb) (fun u => quadraticChar K (e (u,b)))]
    exact sum_congr rfl fun u _ => by
      change quadraticChar K (e (u*b,b)) = _
      rw [z,map_mul,embedded f ho hc _ hb,mul_one]
  have h2 : ringChar K ≠ 2 := by
    have : Fintype.card K % 4 = 1 := by rw [hc]; exact odd_square ho
    rw [Ne,FiniteField.even_card_iff_char_two]
    omega
  have total : ∑ b, S b = 0 := by
    rw [← quadraticChar_sum_zero h2,←e.sum_comp (quadraticChar K),Fintype.sum_prod_type,sum_comm]
  have z (b : F) : S b = S 1 + (if b=0 then S 0 - S 1 else 0) := by
    by_cases h : b=0
    · simp [h]
    · simp [h,same b h]
  have hsum := sum_congr (s₁ := univ) rfl fun b _ => z b
  rw [total,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    zero] at hsum
  have one : S 1 = -quadraticChar K r := by
    have two : 1 < Fintype.card F := Fintype.one_lt_card
    apply mul_left_cancel₀ (show (Fintype.card F:ℤ)-1 ≠ 0 by omega)
    linear_combination -hsum
  change S v = _
  by_cases h : v = 0
  · simp [h,zero]
  · simp [h,same v h,one]

include f in
private theorem eig (ho : Odd (Fintype.card F)) (hc : Fintype.card K = (Fintype.card F)^2)
    (r t : K) (hr : Sign (quadraticChar K r)) (ht : quadraticChar K t = -quadraticChar K r) :
    ∃ a : Dir K → ℤ, (∀ l, Sign (a l)) ∧
      ∀ m, transform a m = quadraticChar K r * Fintype.card F * a m := by
  obtain ⟨e,he⟩ := chart f ho hc r t hr ht
  let g (v : F) : ℤ := quadraticChar F v + if v=0 then 1 else 0
  have gs (v : F) : Sign (g v) := by
    by_cases h : v=0
    · simp [g,h,Sign]
    simpa [g,h,Sign] using (quadraticChar_dichotomy h).symm
  have h2 : ringChar F ≠ 2 := by
    rw [Ne,FiniteField.even_card_iff_char_two]
    obtain ⟨m,hm⟩ := ho
    omega
  have total : ∑ v, g v = 1 := by
    simp only [g,sum_add_distrib,quadraticChar_sum_zero h2,sum_ite_eq',mem_univ,↓reduceIte,zero_add]
  let a : Dir K → ℤ := fun l => match l with
    | none => quadraticChar K r
    | some x => g (e.symm x).2
  refine ⟨a,?_,?_⟩
  · rintro (_|l)
    · exact hr
    exact gs _
  have ap (u v : F) : a (some (e (u,v))) = g v := by simp [a]
  rintro (_|m)
  · rw [transform,Fintype.sum_option,←e.sum_comp (fun l => a (some l) * quadraticChar K (det none (some l))),
      Fintype.sum_prod_type]
    simp only [ap,det,quadraticChar_zero,mul_zero,zero_add,map_one,mul_one,total,sum_const,
      card_univ,nsmul_eq_mul]
    change (Fintype.card F:ℤ) = quadraticChar K r * Fintype.card F * quadraticChar K r
    rcases hr with h|h <;> rw [h] <;> ring
  · obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective m
    have l (v : F) : ∑ u, g v * quadraticChar K (det (some (e (x,y))) (some (e (u,v)))) =
        g v * (quadraticChar K r * ((Fintype.card F:ℤ) * (if v=y then 1 else 0) - 1)) := by
      have d (u : F) : det (some (e (x,y))) (some (e (u,v))) = e (u-x,v-y) := by
        simp only [det,he,map_sub]
        ring
      rw [←mul_sum]
      have row := line f ho hc r t e he (v-y)
      simp only [sub_eq_zero] at row
      rw [←row]
      simp_rw [d]
      exact congrArg (g v * ·) (Equiv.sum_comp (Equiv.subRight x) (fun u => quadraticChar K (e (u,v-y))))
    rw [transform,Fintype.sum_option,←e.sum_comp (fun l =>
      a (some l) * quadraticChar K (det (some (e (x,y))) (some l))),Fintype.sum_prod_type,sum_comm]
    simp only [ap,l,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
      ↓reduceIte,←sum_mul,total]
    change quadraticChar K r * quadraticChar K 1 + _ = _
    rw [map_one]
    ring

include f in
theorem pair_exists (ho : Odd (Fintype.card F)) (hc : Fintype.card K = (Fintype.card F)^2) :
    Nonempty (Pair K (Fintype.card F)) := by
  have h2 : ringChar K ≠ 2 := by
    have : Fintype.card K % 4 = 1 := by rw [hc]; exact odd_square ho
    rw [Ne,FiniteField.even_card_iff_char_two]
    omega
  obtain ⟨s,hs⟩ := quadraticChar_exists_neg_one h2
  obtain ⟨a,sa,ta⟩ := eig f ho hc 1 s (by simp [Sign]) (by simpa using hs)
  obtain ⟨b,sb,tb⟩ := eig f ho hc s 1 (by simp [hs,Sign]) (by simp [hs])
  exact ⟨a,b,sa,sb,by simpa using ta,by simpa [hs] using tb⟩

end
end Book.Plane5
