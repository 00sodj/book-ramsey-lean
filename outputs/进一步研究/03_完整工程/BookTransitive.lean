import BookRamsey
import BookPrimeCycles
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import BookSymmetry

/-! ## PrimeMotion -/

/-!
# Prime-order motions and normalized automorphisms

We count permutations sending one vertex to a specified vertex. This
gives both a nontrivial prime-order motion and the fixed-point argument
for normalized automorphisms, without any classification of groups.
-/

namespace Book.PrimeCycle
open Equiv Finset
variable {X : Type} {r : X → X → ℤ}
variable {e f : Perm X} {p : ℕ}

theorem preserves.mul (h : preserves r e) (k : preserves r f) :
    preserves r (e*f) := by
  intro x y
  rw [Perm.mul_apply,Perm.mul_apply,h,k]

theorem preserves.inv (h : preserves r e) : preserves r e⁻¹ := by
  intro x y
  simpa using (h (e⁻¹ x) (e⁻¹ y)).symm

theorem preserves.pow (h : preserves r e) (n : ℕ) : preserves r (e^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ]; exact ih.mul h

def autos (r : X → X → ℤ) : Subgroup (Perm X) where
  carrier := {e | preserves r e}
  mul_mem' := fun h k => preserves.mul h k
  one_mem' := fun _ _ => rfl
  inv_mem' := fun h => preserves.inv h

def stabilizer (r : X → X → ℤ) (a : X) : Subgroup (Perm X) where
  carrier := {e | preserves r e ∧ e a = a}
  mul_mem' := by
    intro x y hx hy
    exact ⟨hx.1.mul hy.1,by rw [Perm.mul_apply,hy.2,hx.2]⟩
  one_mem' := ⟨fun _ _ => rfl,rfl⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.1.inv,by exact (Equiv.symm_apply_eq x).mpr hx.2.symm⟩

abbrev Sends (r : X → X → ℤ) (a b : X) := {e : Perm X // preserves r e ∧ e a = b}

private noncomputable def normalized (h : homogeneous r) (a b : X) :
    Sends r a b ≃ stabilizer r a := by
  let k := (h a b).choose
  have w : preserves r k ∧ k a = b := (h a b).choose_spec
  exact {
    toFun := fun u => ⟨k⁻¹ * u.val,w.1.inv.mul u.property.1,by
      rw [Perm.mul_apply,u.property.2,← w.2]; simp⟩
    invFun := fun u => ⟨k * u.val,w.1.mul u.property.1,by
      rw [Perm.mul_apply,u.property.2,w.2]⟩
    left_inv := fun u => Subtype.ext (by change k*(k⁻¹*u.val) = _; simp)
    right_inv := fun u => Subtype.ext (by change k⁻¹*(k*u.val) = _; simp) }

private noncomputable def orbitSize (h : homogeneous r) (a : X) :
    autos r ≃ X × stabilizer r a where
  toFun u := (u.val a,normalized h a (u.val a) ⟨u.val,u.property,rfl⟩)
  invFun z := ⟨((normalized h a z.1).symm z.2).val,((normalized h a z.1).symm z.2).property.1⟩
  left_inv u := Subtype.ext (by simp)
  right_inv := by
    rintro ⟨b,y⟩
    let v := (normalized h a b).symm y
    have t : v.val a = b := v.property.2
    apply Prod.ext
    · exact t
    · change normalized h a (v.val a) ⟨v.val,v.property.1,rfl⟩ = y
      have w (g : Perm X) (ag : preserves r g) (k : g a = b) :
          normalized h a (g a) ⟨g,ag,rfl⟩ = normalized h a b ⟨g,ag,k⟩ := by
        subst b
        rfl
      rw [w v.val v.property.1 t]
      exact (normalized h a b).apply_symm_apply y

/-- All nonidentity motions with p-th power one have no fixed vertices. -/
def Free (p : ℕ) (r : X → X → ℤ) : Prop :=
  ∀ e : Perm X, preserves r e → e^p = 1 → e ≠ 1 → ∀ x, e x ≠ x

variable [hp : Fact p.Prime]

theorem prime_fixed [Fintype X] (σ : Perm X) (order : σ ^ p = 1)
    (size : ¬ p ∣ Fintype.card X) : ∃ x, σ x = x := by
  classical
  by_contra! g
  have t : σ.support = univ := by
    ext i
    simp [Perm.mem_support,g i]
  apply size
  rw [← card_univ,← t,← Perm.sum_cycleType,
    Perm.cycleType_of_pow_prime_eq_one order,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  exact dvd_mul_left _ _

theorem homogeneous.motion [Fintype X] (h : homogeneous r)
    (size : Fintype.card X = 2*p) :
    ∃ e : Perm X, preserves r e ∧ e ^ p = 1 ∧ e ≠ 1 := by
  classical
  have pos := hp.out.pos
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have factor : p ∣ Fintype.card (autos r) := by
    rw [Fintype.card_congr (orbitSize h a),Fintype.card_prod,size]
    exact dvd_mul_of_dvd_left (dvd_mul_left p 2) _
  obtain ⟨u,d⟩ := exists_prime_orderOf_dvd_card p factor
  have pow : u^p = 1 := by rw [← d,pow_orderOf_eq_one]
  refine ⟨u.val,u.property,congrArg Subtype.val pow,?_⟩
  intro eq
  have b : u = 1 := Subtype.ext eq
  rw [b,orderOf_one] at d
  exact hp.out.ne_one d.symm

theorem Free.coprime [Fintype X] (free : Free p r) (h : homogeneous r)
    (a b : X) : ¬ p ∣ Nat.card (Sends r a b) := by
  classical
  rw [Nat.card_congr (normalized h a b),Nat.card_eq_fintype_card]
  intro d
  obtain ⟨e,g⟩ := exists_prime_orderOf_dvd_card p d
  have v : e ^ p = 1 := by rw [← g,pow_orderOf_eq_one]
  have nz : e.val ≠ 1 := by
    intro k
    have u : e = 1 := Subtype.ext k
    rw [u,orderOf_one] at g
    exact hp.out.ne_one g.symm
  exact free e.val e.property.1 (congrArg Subtype.val v) nz a e.property.2

end Book.PrimeCycle

/-! ## PrimeOrbits -/

/-!
# Coordinates on the two prime cycles of a fixed-point-free motion
-/

namespace Book.PrimeCycle
open Finset Equiv
variable {X Y : Type} {r : X → X → ℤ} {p : ℕ}

def pull (f : Y ≃ X) (r : X → X → ℤ) (i j : Y) := r (f i) (f j)

theorem homogeneous.pullback (h : homogeneous r) (f : Y ≃ X) : homogeneous (pull f r) := by
  intro x y
  obtain ⟨g,a,b⟩ := h (f x) (f y)
  refine ⟨f.symm.permCongr g,?_,?_⟩
  · intro i j
    change r (f (f.symm (g (f i)))) (f (f.symm (g (f j)))) = _
    rw [f.apply_symm_apply,f.apply_symm_apply,a]
    rfl
  · change f.symm (g (f x)) = y
    rw [b,f.symm_apply_apply]

theorem Free.pullback (h : Free p r) (f : Y ≃ X) : Free p (pull f r) := by
  intro g a b n x w
  have t : preserves r (f.permCongrHom g) := by
    intro i j
    change r (f (g (f.symm i))) (f (g (f.symm j))) = _
    simpa only [pull,f.apply_symm_apply] using a (f.symm i) (f.symm j)
  have non : f.permCongrHom g ≠ 1 := by
    rw [← map_one f.permCongrHom]
    exact f.permCongrHom.injective.ne n
  apply h _ t (by rw [← map_pow,b,map_one]) non (f x)
  change f (g (f.symm (f x))) = _
  rw [f.symm_apply_apply,w]

variable [hp : Fact p.Prime] {g : Perm X}

private def act (g : Perm X) (t : ZMod p) (x : X) := (g ^ t.val) x

private theorem act_add (o : orderOf g = p) (a b : ZMod p) (x : X) :
    act g (a+b) x = act g a (act g b x) := by
  unfold act
  have h := pow_mod_orderOf g (a.val+b.val)
  rw [o] at h
  rw [ZMod.val_add,h,pow_add,Perm.mul_apply]

private theorem act_zero (g : Perm X) (x : X) : act g (0:ZMod p) x = x := by
  simp [act]

private theorem act_injective (a : preserves r g) (o : orderOf g = p)
    (free : Free p r) (x : X) : Function.Injective (fun t : ZMod p => act g t x) := by
  intro i j q
  have k : act g (i-j) x = x := by
    rw [sub_eq_add_neg,add_comm,act_add o]
    change act g i x = act g j x at q
    rw [q,← act_add o,neg_add_cancel,act_zero]
  have d : g^(i-j).val = 1 := by
    by_contra ne
    have pow : (g^(i-j).val)^p = 1 := by
      have gp : g^p = 1 := by rw [← o,pow_orderOf_eq_one]
      rw [pow_right_comm,gp,one_pow]
    exact free _ (a.pow _) pow ne x k
  have v := orderOf_dvd_of_pow_eq_one d
  rw [o] at v
  have z : (i-j).val = 0 := Nat.eq_zero_of_dvd_of_lt v (ZMod.val_lt _)
  exact sub_eq_zero.mp (ZMod.val_injective p (by rw [z,ZMod.val_zero]))

theorem coordinates [Fintype X] (tr : homogeneous r) (free : Free p r)
    (size : Fintype.card X = 2*p) : ∃ f : Vert p ≃ X, cyclic (pull f r) := by
  classical
  obtain ⟨g,a,b,ne⟩ := tr.motion size
  have o : orderOf g = p := (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one b)).resolve_left
    (fun k => ne (orderOf_eq_one_iff.mp k))
  have pos := hp.out.pos
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have bad : ¬Function.Surjective (fun i : ZMod p => act g i x) := by
    intro h
    have w := Fintype.card_le_of_surjective _ h
    rw [size,ZMod.card] at w
    omega
  unfold Function.Surjective at bad
  push Not at bad
  obtain ⟨y,t⟩ := bad
  have dis (i j : ZMod p) : act g i x ≠ act g j y := by
    intro h
    apply t (-j+i)
    rw [act_add o,h,← act_add o,neg_add_cancel,act_zero]
  let f (z : Vert p) := act g z.2 (if z.1 then y else x)
  have inj : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,u⟩ eq
    cases i <;> cases j
    · exact Prod.ext rfl (act_injective a o free x eq)
    · exact (dis s u eq).elim
    · exact (dis u s eq.symm).elim
    exact Prod.ext rfl (act_injective a o free y eq)
  have same : Fintype.card (Vert p) = Fintype.card X := by
    rw [size,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,same⟩)
  have moved (t : ZMod p) (i : Vert p) : e (shift t i) = (g^t.val) (e i) := by
    change act g (i.2+t) (if i.1 then y else x) = act g t (act g i.2 _)
    rw [add_comm,act_add o]
  refine ⟨e,fun s i j => ?_⟩
  unfold pull
  rw [moved,moved,a.pow]

end Book.PrimeCycle

/-! ## PrimeSupport -/

/-!
# Why a prime-order symmetry of an avoiding colouring acts freely

A nontrivial p-element with a fixed point on 2p vertices is a single
p-cycle. Every outside vertex sees the entire cycle in a single colour.
At least (p+1)/2 of them see the same colour. Either a spine of that
colour is present in the cycle, or the cycle is a clique in the other.
-/

namespace Book.PrimeCycle
open Finset Equiv
variable {X : Type} {n p : ℕ} {c : X → X → Bool}

def redMatrix [DecidableEq X] (c : X → X → Bool) (x y : X) : ℤ :=
  if x = y then 0 else if c x y then 0 else 1

variable [DecidableEq X]

theorem red_bit (c : X → X → Bool) (x y : X) :
    redMatrix c x y = 0 ∨ redMatrix c x y = 1 := by
  unfold redMatrix
  split <;> simp

theorem red_sym (h : ∀ x y, c x y = c y x) (x y : X) :
    redMatrix c x y = redMatrix c y x := by
  unfold redMatrix
  simp only [h x y,eq_comm (a := x) (b := y)]

theorem red_off {x y : X} (ne : x ≠ y) :
    redMatrix c x y = if c x y then 0 else 1 := by simp [redMatrix,ne]

theorem preserves.colour {g : Perm X} (h : preserves (redMatrix c) g)
    {x y : X} (ne : x ≠ y) : c (g x) (g y) = c x y := by
  have a := h x y
  rw [red_off (g.injective.ne ne),red_off ne] at a
  cases h₁ : c (g x) (g y) <;> cases h₂ : c x y <;> simp_all

omit [DecidableEq X] in
private theorem many {x y : X} (s : Finset X) (b : Bool) (size : n ≤ s.card)
    (ne : x ≠ y) (edge : c x y = b)
    (w : ∀ z ∈ s, z ≠ x ∧ z ≠ y ∧ c x z = b ∧ c y z = b) :
    Contains c false (n-1) ∨ Contains c true n := by
  have go (m : ℕ) (le : m ≤ n) : Contains c b m := by
    obtain ⟨f,t⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (s := s)
      (by rw [Fintype.card_fin]; omega)
    exact ⟨x,y,ne,edge,f,fun i => w _ (t ⟨i,rfl⟩)⟩
  cases b
  · exact .inl (go (n-1) (by omega))
  exact .inr (go n le_rfl)

private theorem rectangle (s t : Finset X) (b : Bool)
    (big : n+2 ≤ s.card) (enough : n ≤ t.card)
    (dis : ∀ x ∈ s, ∀ y ∈ t, y ≠ x) (shade : ∀ x ∈ s, ∀ y ∈ t, c x y = b) :
    Contains c false (n-1) ∨ Contains c true n := by
  by_cases h : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c x y = b
  · obtain ⟨x,hx,y,hy,ne,edge⟩ := h
    exact many t b enough ne edge fun z hz =>
      ⟨dis x hx z hz,dis y hy z hz,shade x hx z hz,shade y hy z hz⟩
  push Not at h
  have k (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) (xy : x ≠ y) :
      c x y = !b := by
    have z := h x hx y hy xy
    cases b <;> cases w : c x y <;> simp_all
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp (show 1 < s.card by omega)
  have cnt : n ≤ ((s.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    omega
  apply many _ (!b) cnt ne (k x hx y hy ne)
  intro z hz
  obtain ⟨zy,zx,zs⟩ := show z ≠ y ∧ z ≠ x ∧ z ∈ s by simpa using hz
  exact ⟨zx,zy,k x hx z zs zx.symm,k y hy z zs zy.symm⟩

theorem support_free [Fintype X] [hp : Fact p.Prime] (size : Fintype.card X = 2*p)
    (hn : 3 ≤ n) (sz : p+1=2*n)
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) :
    Free p (redMatrix c) := by
  classical
  intro g a per ne z fixed
  have order : orderOf g = p :=
    (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one per)).resolve_left
      (fun k => ne (orderOf_eq_one_iff.mp k))
  have short : g.support.card < Fintype.card X := by
    apply card_lt_univ_of_notMem (x := z)
    simp [Perm.mem_support,fixed]
  have cyc := Perm.isCycle_of_prime_order
    (show (orderOf g).Prime by rw [order]; exact hp.out) (by rw [order,← size]; exact short)
  have inside : g.support.card = p := cyc.orderOf.symm.trans order
  have outside : (g.supportᶜ).card = p := by rw [card_compl,size,inside]; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < g.support.card by omega)
  have dis (i : X) (hi : i ∈ g.support) (j : X) (hj : j ∈ g.supportᶜ) : j ≠ i := by
    rintro rfl
    exact mem_compl.mp hj hi
  have all (i : X) (hi : i ∈ g.support) (j : X) (hj : j ∈ g.supportᶜ) : c i j = c x j := by
    obtain ⟨k,w⟩ := cyc.exists_pow_eq (Perm.mem_support.mp hx) (Perm.mem_support.mp hi)
    have f : g j = j := by simpa [Perm.mem_support] using hj
    have e := (a.pow k).colour (dis x hx j hj).symm
    rw [w,Perm.pow_apply_eq_self_of_apply_eq_self f] at e
    exact e
  have choose : ∃ b : Bool, n ≤ (g.supportᶜ.filter (fun y => c x y = b)).card := by
    have ht := card_filter_add_card_filter_not (s := g.supportᶜ) (fun y => c x y = true)
    simp only [Bool.not_eq_true] at ht
    by_cases t : n ≤ (g.supportᶜ.filter fun y => c x y = true).card
    · exact ⟨true,t⟩
    exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := choose
  have bad := rectangle (c := c) g.support _ b (by omega) hb
    (fun i hi j hj => dis i hi j (mem_filter.mp hj).1)
    (fun i hi j hj => (all i hi j (mem_filter.mp hj).1).trans (mem_filter.mp hj).2)
  exact bad.elim red blue

end Book.PrimeCycle

/-! ## PrimeSwap -/

/-!
# A symmetry exchanging the two cycles

Normalize a map interchanging the two parts by fixing the image of
the first basepoint. Translations act on these normalized maps. When
their number is prime to p there is a normalized fixed map, with the
same multiplier on both cycles. For p ≡ 3 mod 4 an odd power of the
multiplier is ±1. Symmetry then identifies the internal graphs.
-/

namespace Book.PrimeCycle
open Equiv
variable {p : ℕ} [hp : Fact p.Prime] {r : Rel p}

private abbrev Swaps (r : Rel p) := Sends r (false,0) (true,0)

private def Whole (r : Rel p) : Prop :=
  ∀ e : Perm (Vert p), preserves r e → ¬Mix e

private theorem in_top (h : Whole r) (u : Swaps r) (a : ZMod p) :
    (u.val (false,a)).1 = true := by
  have k := not_not.mp (h u.val u.property.1)
  have w := k a
  change spin (u.val (false,a)).1 = spin (u.val (false,0)).1 at w
  rw [u.property.2] at w
  cases z : (u.val (false,a)).1 <;> simp [spin,z] at w ⊢

private theorem in_bottom (h : Whole r) (u : Swaps r) (a : ZMod p) :
    (u.val (true,a)).1 = false := by
  let y := fun x : ZMod p => (u.val (false,x)).2
  have inj : Function.Injective y := by
    intro x z d
    have b : u.val (false,x) = u.val (false,z) := Prod.ext (by
      rw [in_top h,in_top h]) d
    exact congrArg Prod.snd (u.val.injective b)
  obtain ⟨z,w⟩ := Finite.surjective_of_injective inj (u.val (true,a)).2
  cases c : (u.val (true,a)).1
  · rfl
  have b : u.val (false,z) = u.val (true,a) := Prod.ext ((in_top h u z).trans c.symm) w
  simpa using u.val.injective b

private def step (cy : cyclic r) (h : Whole r) (a : ZMod p) (u : Swaps r) : Swaps r :=
  ⟨turn (-(u.val (false,a)).2) * u.val * turn a, by
    have t (x : ZMod p) : preserves r (turn x) := cy x
    exact ((t _).mul u.property.1).mul (t _), by
    simp [Perm.mul_apply,turn,shift,in_top h]⟩

private theorem step_add (cy : cyclic r) (h : Whole r) (a b : ZMod p) (u : Swaps r) :
    step cy h a (step cy h b u) = step cy h (a+b) u := by
  apply Subtype.ext
  apply Perm.ext
  intro x
  apply Prod.ext <;> simp [step,turn,shift,add_assoc]

private theorem step_zero (cy : cyclic r) (h : Whole r) (u : Swaps r) :
    step cy h 0 u = u := by
  apply Subtype.ext
  apply Perm.ext
  intro x
  simp [step,turn,shift,u.property.2]

private theorem normalized_swap (cy : cyclic r) (h : Whole r)
    (tr : homogeneous r) (free : Free p r) : ∃ u : Swaps r, step cy h 1 u = u := by
  classical
  let k : Perm (Swaps r) :=
    { toFun := step cy h 1
      invFun := step cy h (-1)
      left_inv := fun u => by rw [step_add,neg_add_cancel,step_zero]
      right_inv := fun u => by rw [step_add,add_neg_cancel,step_zero] }
  have pow (n : ℕ) (u : Swaps r) : (k^n) u = step cy h (n : ZMod p) u := by
    induction n with
    | zero => simp [step_zero]
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply,ih]
      change step cy h 1 _ = _
      rw [step_add,Nat.cast_succ,add_comm]
  have ord : k^p = 1 := by
    apply Perm.ext
    intro u
    rw [pow,ZMod.natCast_self,step_zero]
    rfl
  exact prime_fixed k ord (by
    rw [← Nat.card_eq_fintype_card]
    exact free.coprime tr _ _)

private theorem multiplier (cy : cyclic r) (h : Whole r)
    (tr : homogeneous r) (free : Free p r) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ x, left r x = right r (x*d) ∧ right r x = left r (x*d) := by
  obtain ⟨u,e⟩ := normalized_swap cy h tr free
  let d := (u.val (false,1)).2
  have adv (i : Bool) (x : ZMod p) :
      (u.val (i,x+1)).2 = (u.val (i,x)).2 + d := by
    have z := congrArg (fun w : Swaps r => (w.val (i,x)).2) e
    change (u.val (i,x+1)).2 + -d = (u.val (i,x)).2 at z
    rw [← sub_eq_add_neg] at z
    exact sub_eq_iff_eq_add.mp z
  have affine (i : Bool) (x : ZMod p) :
      (u.val (i,x)).2 = (u.val (i,0)).2 + x*d := by
    have a (n : ℕ) : (u.val (i,n)).2 = (u.val (i,0)).2 + (n:ZMod p)*d := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,adv,ih,add_mul,one_mul,add_assoc]
    simpa using a x.val
  have top (x : ZMod p) : u.val (false,x) = (true,x*d) := by
    exact Prod.ext (in_top h u x) (by rw [affine,u.property.2]; simp)
  have bot (x : ZMod p) : u.val (true,x) = (false,(u.val (true,0)).2 + x*d) :=
    Prod.ext (in_bottom h u x) (affine true x)
  have d0 : d ≠ 0 := by
    intro z
    have bad : u.val (false,1) = u.val (false,0) := by rw [top,top,z]; simp
    simpa using u.val.injective bad
  refine ⟨d,d0,fun x => ⟨?_,?_⟩⟩
  · change r (false,x) (false,0) = _
    rw [← u.property.1,top,top,zero_mul]
    rfl
  · change r (true,x) (true,0) = _
    rw [← u.property.1,bot x,bot 0,cy.entry]
    simp [left]

theorem internal_equal (mod4 : p%4 = 3) (cy : cyclic r) (tr : homogeneous r)
    (free : Free p r) (sym : ∀ i j, r i j = r j i)
    (diag : ∀ i, r i i = 0) (bit : ∀ i j, r i j = 0 ∨ r i j = 1) :
    left r = right r := by
  by_cases h : Whole r
  · obtain ⟨d,nz,swap⟩ := multiplier cy h tr free
    have a (x : ZMod p) (k : ℕ) : left r x = right r (x*d^(2*k+1)) := by
      induction k with
      | zero => simpa using (swap x).1
      | succ k ih =>
        rw [ih,(swap (x*d^(2*k+1))).2,(swap _).1]
        rw [show 2*(k+1)+1=2*k+1+1+1 by omega,pow_succ,pow_succ,mul_assoc,mul_assoc]
        ring_nf
    let k := p/4
    have sq : (d^(2*k+1))^2 = 1 := by
      rw [← pow_mul,show (2*k+1)*2=p-1 by unfold k; omega]
      exact ZMod.pow_card_sub_one_eq_one nz
    funext x
    rw [a x k]
    rcases sq_eq_one_iff.mp sq with q|q
    · rw [q,mul_one]
    rw [q,mul_neg_one]
    have form : Form (1 : Perm (Vert p)) r := ⟨sym,cy,fun _ _ => rfl,tr.regular⟩
    exact congrFun (internal_rev form true) x
  unfold Whole at h
  push Not at h
  obtain ⟨e,k,m⟩ := h
  exact mixed_equal mod4 tr (e := e) ⟨⟨sym,cy,k,tr.regular⟩,diag,bit⟩ m

end Book.PrimeCycle

/-! ## TransitiveBook -/

/-!
# A necessary condition for vertex-transitive consecutive-book witnesses

Only colours of distinct pairs need be preserved by the automorphisms.
The argument includes the reduction to two prime cycles and proves the
required cyclic alignment directly for the avoiding colouring.
-/

namespace Book
open Finset
variable {X : Type}

/-- Transitivity of colour-preserving permutations on the vertices.
The diagonal is immaterial. -/
def VertexTransitive (c : X → X → Bool) : Prop :=
  ∀ x y, ∃ e : Equiv.Perm X, e x = y ∧ ∀ i j, i ≠ j → c (e i) (e j) = c i j

namespace PrimeCycle
variable {p : ℕ} [hp : Fact p.Prime] {r : Rel p}

def signed (r : Rel p) (x y : Vert p) : ℤ := if x=y then 0 else 1-2*r x y

private theorem signed_form (cy : cyclic r) (tr : homogeneous r)
    (sym : ∀ x y, r x y = r y x) : Form (1 : Equiv.Perm (Vert p)) (signed r) := by
  have retain (e : Equiv.Perm (Vert p)) (a : preserves r e) : preserves (signed r) e := by
    intro i j
    simp [signed,a i j]
  have t : homogeneous (signed r) := by
    intro i j
    obtain ⟨e,a,v⟩ := tr i j
    exact ⟨e,retain e a,v⟩
  refine ⟨?_,fun x => retain (turn x) (cy x),fun _ _ => rfl,t.regular⟩
  intro i j
  unfold signed
  simp only [sym i j,eq_comm (a := i) (b := j)]

private theorem exchange (cy : cyclic r) (tr : homogeneous r)
    (sym : ∀ x y, r x y = r y x) (bits : ∀ x y, r x y = 0 ∨ r x y = 1)
    (same : left r = right r) :
    Bifold.Uniform (signed r) (internal (signed r)) (external (signed r)) ∧
      Bifold.Exchange (signed r) := by
  have h := signed_form cy tr sym
  have u : Bifold.Uniform (signed r) (internal (signed r)) (external (signed r)) := by
    refine ⟨⟨h.symm,?_⟩,fun x => by simp [signed],fun i x j => h.parts i j x⟩
    intro i j ne
    rcases bits i j with z|z <;> simp [signed,ne,z,Sign]
  have eq : block (signed r) false false = block (signed r) true true := by
    funext x
    have w : r (false,x) (false,0) = r (true,x) (true,0) := congrFun same x
    simp [block,signed,w]
  refine ⟨u,fun x y => ⟨Equiv.subLeft (x+y),fun z => ⟨?_,?_⟩⟩⟩
  · rw [h.symm (true,y),h.trans.entry,h.trans.entry,eq,Equiv.subLeft_apply]
    congr 1
    abel
  · rw [h.symm (true,y),h.trans.entry,h.trans.entry,Equiv.subLeft_apply]
    congr 1
    abel

variable [Fintype X] {c : X → X → Bool} {n : ℕ}

theorem necessary (size : Fintype.card X = 2*p) (mod4 : p%4=3)
    (sz : p+1=2*n) (hn : 3 ≤ n)
    (sym : ∀ i j, c i j = c j i) (trans : VertexTransitive c)
    (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) :
    Bifold.Possible n := by
  classical
  have tr : homogeneous (redMatrix c) := by
    intro x y
    obtain ⟨e,w,a⟩ := trans x y
    refine ⟨e,?_,w⟩
    intro i j
    by_cases d : i=j
    · subst j
      simp [redMatrix]
    rw [red_off (e.injective.ne d),red_off d,a i j d]
  have free := support_free size hn sz red blue
  obtain ⟨e,cy⟩ := coordinates tr free size
  let r : Rel p := pull e (redMatrix c)
  have tr' := tr.pullback e
  have rs : ∀ i j, r i j = r j i := fun i j => red_sym sym (e i) (e j)
  have rd : ∀ i, r i i = 0 := fun i => by simp [r,pull,redMatrix]
  have bit : ∀ i j, r i j = 0 ∨ r i j = 1 := fun i j => red_bit c (e i) (e j)
  have same := internal_equal mod4 cy tr' (free.pullback e) rs rd bit
  obtain ⟨h,flip⟩ := exchange cy tr' rs bit same
  have parity := Bifold.Exchange.even h flip
  have sz' : Fintype.card (ZMod p) + 1 = 2*n := by rw [ZMod.card,sz]
  let g : Vert p → Vert p → Bool := fun i j => c (e i) (e j)
  have colouring (i j : Vert p) (ne : i ≠ j) : signed r i j = val (g i j) := by
    change signed r i j = val (c (e i) (e j))
    cases w : c (e i) (e j) <;> simp [signed,ne,r,pull,redMatrix,e.injective.ne ne,w,val]
  have avoid : Bifold.Avoid (signed r) n := by
    intro i j ne
    rcases h.valid.2 i j ne with u|u
    · have bound : (pages (signed r) (-1) i j).card < n-1 := by
        by_contra! b
        exact red (Contains.map e.toEmbedding ((contains_iff colouring false (n-1)).mpr
          ⟨i,j,ne,u,b⟩))
      rw [u]
      norm_num
      omega
    · have bound : (pages (signed r) 1 i j).card < n := by
        by_contra! b
        exact blue (Contains.map e.toEmbedding ((contains_iff colouring true n).mpr
          ⟨i,j,ne,u,b⟩))
      rw [u]
      simp
      omega
  have u := Bifold.refined h sz' avoid parity
  rwa [show (Fintype.card (ZMod p) : ℤ) = 2*(n:ℤ)-1 by rw [ZMod.card]; omega] at u

end PrimeCycle

/-- For even n with 2n−1 prime, the square window is necessary under
vertex transitivity, with no given group law on the vertices. -/
theorem transitive_window [Fintype X] {c : X → X → Bool} {n : ℕ}
    (size : Fintype.card X + 2 = 4*n) (hn : 3 ≤ n) (par : n%2=0)
    (prime : (2*n-1).Prime) (sym : ∀ i j, c i j = c j i)
    (tr : VertexTransitive c) (red : ¬ Contains c false (n-1)) (blue : ¬ Contains c true n) :
    Bifold.Possible n := by
  let _ : Fact (2*n-1).Prime := ⟨prime⟩
  exact PrimeCycle.necessary (p := 2*n-1) (by omega) (by omega) (by omega)
    hn sym tr red blue

/-- In particular no vertex-transitive colouring on 254 points can
witness the conjectured lower bound for 63 versus 64 pages. -/
theorem transitive_254 [Fintype X] {c : X → X → Bool} (size : Fintype.card X = 254)
    (sym : ∀ i j, c i j = c j i) (tr : VertexTransitive c) :
    Contains c false 63 ∨ Contains c true 64 := by
  by_contra! bad
  exact Bifold.excluded_interval (n := 64) (by decide) (by decide)
    (transitive_window (n := 64) (by omega) (by decide) (by decide)
      (by decide) sym tr bad.1 bad.2)

end Book
