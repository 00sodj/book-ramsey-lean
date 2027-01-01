import BookRamsey
import BookPageSimple
import BookWaveLower
import Mathlib.GroupTheory.Perm.Sign

/-! ## PageWheel -/

/-!
# Coordinates on the four 71-cycles
-/
namespace Book.PageParity.Wave
open Subgroup MulAction
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X]

structure Wheel (P : Subgroup G) where
  r : Z → G
  add : ∀ u v, r (u+v)=r u*r v
  inj : Function.Injective r
  ran : ∀ y, y ∈ P ↔ ∃ x, r x=y

structure Frame (r : Z → G) (X : Type) [MulAction G X] where
  e : Fin 4 × Z ≃ X
  shift : ∀ t i u, r t • e (i,u)=e (i,t+u)

theorem wheel [Finite G] (P : Subgroup G) (cp : Nat.card P=71) :
    Nonempty (Wheel P) := by
  obtain ⟨a,oa⟩ := exists_prime_orderOf_dvd_card' (G := P) 71 (by rw [cp])
  have o : orderOf a.val=71 := by simpa using oa
  have ne : a ≠ 1 := by intro h; rw [h,orderOf_one] at oa; omega
  let r (i : Z) := a.val^i.val
  refine ⟨⟨r,?_,?_,?_⟩⟩
  · intro u v
    unfold r
    rw [← pow_add,pow_eq_pow_iff_modEq,o,← ZMod.natCast_eq_natCast_iff]
    simp
  · intro u v h
    unfold r at h
    rw [pow_eq_pow_iff_modEq,o,← ZMod.natCast_eq_natCast_iff] at h
    simpa using h
  intro y
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := mem_powers_of_prime_card (g' := (⟨y,hy⟩ : P)) cp ne
    refine ⟨k,?_⟩
    unfold r
    rw [ZMod.val_natCast,← o,pow_mod_orderOf]
    exact congrArg Subtype.val hk
  rintro ⟨i,rfl⟩
  exact P.pow_mem a.property i.val

theorem frame [Fintype X] (sz : Fintype.card X=284)
    (P : Subgroup G) (W : Wheel P) (op : ∀ x : X, (orbit P x).ncard=71) :
    Nonempty (Frame W.r X) := by
  classical
  let Q := orbitRel.Quotient P X
  let _ := Fintype.ofFinite Q
  have n (x : X) : Fintype.card (orbit P x)=71 :=
    (Nat.card_eq_fintype_card.symm).trans (op x)
  have card : Fintype.card Q=4 := by
    have t := Fintype.card_congr (selfEquivSigmaOrbits P X)
    rw [sz,Fintype.card_sigma] at t
    simp only [n,Finset.sum_const,Finset.card_univ,smul_eq_mul] at t
    change 284=Fintype.card Q*71 at t
    omega
  let q : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq card).symm
  let f (i : Fin 4 × Z) := W.r i.2 • (q i.1).out
  have sur : Function.Surjective f := by
    intro x
    let u := (Quotient.mk (orbitRel P X) x)
    obtain ⟨i,hi⟩ := q.surjective u
    have same : Quotient.mk (orbitRel P X) x=Quotient.mk (orbitRel P X) (q i).out := by
      rw [Quotient.out_eq,hi]
    obtain ⟨g,hg⟩ := show x ∈ orbit P (q i).out from Quotient.exact same
    obtain ⟨t,ht⟩ := (W.ran g.val).mp g.property
    refine ⟨(i,t),?_⟩
    change W.r t • (q i).out=x
    rw [ht]
    exact hg
  have c : Fintype.card (Fin 4 × Z)=Fintype.card X := by simp [Z,ZMod.card,sz]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,c⟩)
  refine ⟨⟨e,fun t i u => ?_⟩⟩
  change W.r t • W.r u • (q i).out=W.r (t+u) • (q i).out
  rw [W.add,mul_smul]

end Book.PageParity.Wave

/-! ## PageControl -/

/-!
# Controlling scalar actions of conjugate cycles
-/
namespace Book.PageParity.Wave
open Subgroup MulAction Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
variable {G X : Type} [Group G] [MulAction G X]

def projective (G : Type) [Group G] [MulAction G X] (f : Space X) : Subgroup G where
  carrier := {g | ∃ a : Closure, a ≠ 0 ∧ ∀ x, f (g • x)=a*f x}
  one_mem' := ⟨1,one_ne_zero,fun x => by rw [one_smul,one_mul]⟩
  mul_mem' := by
    rintro g h ⟨a,na,u⟩ ⟨b,nb,v⟩
    exact ⟨a*b,mul_ne_zero na nb,fun x => by rw [mul_smul,u,v,mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨a,na,u⟩
    refine ⟨a⁻¹,inv_ne_zero na,fun x => ?_⟩
    apply mul_left_cancel₀ na
    rw [← u,smul_inv_smul,mul_inv_cancel_left₀ na]

def fixes (G : Type) [Group G] [MulAction G X] (f : Space X) : Subgroup G where
  carrier := {g | ∀ x, f (g • x)=f x}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := fun {g h} (u : ∀ x, f (g • x)=f x) (v : ∀ x, f (h • x)=f x) x => by
    rw [mul_smul,u,v]
  inv_mem' := fun {g} (u : ∀ x, f (g • x)=f x) x => by
    simpa using (u (g⁻¹ • x)).symm

theorem scalar_constant [IsSimpleGroup G] [IsPretransitive G X] (na : ¬IsMulCommutative G)
    (f : Space X) (all : projective G f=⊤) : ∀ x y, f x=f y := by
  have scale (g : G) : ∃ a : Closure, ∀ x, f (g • x)=a*f x := by
    obtain ⟨a,_,h⟩ := show g ∈ projective G f by rw [all]; exact mem_top _
    exact ⟨a,h⟩
  let D := fixes G f
  have n : D.Normal := by
    constructor
    intro x hx g y
    obtain ⟨a,h⟩ := scale g
    change ∀ z, f (x • z)=f z at hx
    rw [mul_smul,mul_smul,h,hx,← h,smul_inv_smul]
  have full : D=⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal D).resolve_left
    intro bot
    apply na
    apply isMulCommutative_iff.mpr
    intro g h
    obtain ⟨a,u⟩ := scale g
    obtain ⟨b,v⟩ := scale h
    have m : g*h*(h*g)⁻¹ ∈ D := by
      intro x
      rw [mul_smul,mul_smul,u,v,mul_left_comm,← u,← v,← mul_smul,smul_inv_smul]
    rw [bot,mem_bot] at m
    exact mul_inv_eq_one.mp m
  intro x y
  obtain ⟨g,rfl⟩ := exists_smul_eq G y x
  exact (show g ∈ D by rw [full]; exact mem_top _) y

theorem control [Fintype X] [IsSimpleGroup G] [IsPretransitive G X] (na : ¬IsMulCommutative G)
    {P : Subgroup G} (W : Wheel P) (F : Frame W.r X) : Control W.r X := by
  refine ⟨W.add,?_,?_⟩
  · intro f fix
    let h (i : Fin 4) := f (F.e (i,0))
    have subset : univ.image f ⊆ univ.image h := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨i,t⟩,rfl⟩ := F.e.surjective x
      exact mem_image.mpr ⟨i,mem_univ _,by simpa only [F.shift,add_zero,h] using
        (fix t (F.e (i,0))).symm⟩
    simpa using (card_le_card subset).trans card_image_le
  intro f a
  by_cases z : f=0
  · rw [z]
    exact fun _ _ => rfl
  obtain ⟨x,hx⟩ := Function.ne_iff.mp z
  let K := projective G f
  have incl : P ≤ K.normalCore := by
    intro y hy g
    obtain ⟨i,rfl⟩ := (W.ran _).mp hy
    obtain ⟨b,h⟩ := a g i
    have eq (u : X) : f ((g*W.r i*g⁻¹) • u)=b*f u := by
      rw [mul_smul,mul_smul,h,smul_inv_smul]
    refine ⟨b,fun e => hx ?_,eq⟩
    simpa only [smul_inv_smul,e,zero_mul,Pi.zero_apply] using eq ((g*W.r i*g⁻¹)⁻¹ • x)
  have full : K.normalCore=⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro bot
    rw [bot] at incl
    have t := mem_bot.mp (incl ((W.ran _).mpr ⟨1,rfl⟩))
    exact one_ne_zero (W.inj (t.trans (identity W.r W.add).symm))
  exact scalar_constant na f (top_unique (full ▸ K.normalCore_le))

end Book.PageParity.Wave

/-! ## PageTurns -/

/-!
# Even permutations induced on four cycles
-/
namespace Book.PageParity.Wave
open Subgroup MulAction Equiv Equiv.Perm
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X]

theorem trivial_hom [IsSimpleGroup G] {A : Type} [CommGroup A]
    (na : ¬IsMulCommutative G) (f : G →* A) (g : G) : f g=1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h|h
  · apply (na (isMulCommutative_iff.mpr ?_)).elim
    intro a b
    apply (f.ker_eq_bot_iff.mp h)
    rw [map_mul,map_mul,mul_comm]
  exact show g ∈ f.ker by rw [h]; exact mem_top _

private theorem odd_length (x : ℤˣ) : x^71=x := by
  rcases Int.units_eq_one_or x with h|h <;> rw [h] <;> decide

private theorem translate_sign (a : Z) : sign (Equiv.addRight a)=1 := by
  let f : Equiv.Perm Z := Equiv.addRight a
  have k (n : ℕ) (i : Z) : (f^n) i=i+n*a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply,ih,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      rfl
  have e : f^71=1 := by
    ext i
    simp [k,show (71:Z)=0 by decide]
  have h := congrArg sign e
  rwa [map_pow,odd_length,map_one] at h

theorem even_turn [IsSimpleGroup G] [Fintype X] (na : ¬IsMulCommutative G)
    {r : Z → G} (F : Frame r X) (g : G) (p : Perm (Fin 4))
    (b : Fin 4 → Z) (act : ∀ i t, g • F.e (i,t)=F.e (p i,t+b i)) :
    sign p=1 := by
  classical
  let t : Perm (Fin 4 × Z) := Equiv.prodCongrRight (fun i => Equiv.addRight (b i))
  let u : Perm (Fin 4 × Z) := Equiv.prodCongrLeft (fun _ => p)
  have a : sign t=1 := by
    rw [show t=Equiv.prodCongrRight (fun i => Equiv.addRight (b i)) from rfl,
      sign_prodCongrRight]
    simp [translate_sign]
  have d : sign u=sign p := by
    rw [show u=Equiv.prodCongrLeft (fun _ => p) from rfl,sign_prodCongrLeft]
    simp [Z,ZMod.card,odd_length]
  let q : G →* Perm X := MulAction.toPermHom G X
  have h : sign (u*t)=sign (q g) :=
    sign_eq_sign_of_equiv _ _ F.e (fun ⟨i,v⟩ => (act i v).symm)
  rw [map_mul,d,a,mul_one] at h
  exact h.trans (trivial_hom na (sign.comp q) g)

theorem fix_two {p : Perm (Fin 4)} (a : sign p=1) {x y : Fin 4}
    (ne : x ≠ y) (u : p x=x) (v : p y=y) : p=1 := by
  by_contra e
  have h : p.support ⊆ ({x,y} : Finset (Fin 4))ᶜ := by
    intro i hi
    simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> simp [u,v] at hi
  have b := Finset.card_le_card h
  have k := two_le_card_support_of_ne_one e
  simp [Finset.card_compl,ne] at b
  have f := (card_support_eq_two.mp (show p.support.card=2 by omega)).sign_eq
  rw [a] at f
  exact (by decide : (1:ℤˣ) ≠ -1) f

end Book.PageParity.Wave

/-! ## PageLayers -/

/-!
# A point with trivial stabilizer in the centralizer of the prime cycle
-/
namespace Book.PageParity.Wave
open Subgroup MulAction Equiv Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X]

theorem choose_layer (A : Finset (Fin 4)) (ne : A.Nonempty) (sm : A ≠ univ) :
    ∃ i, ∀ p : Perm (Fin 4), Perm.sign p=1 → (∀ j, p j ∈ A ↔ j ∈ A) → p i=i → p=1 := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz⟩ := not_forall.mp (show ¬ ∀ z, z ∈ A from fun h => sm (eq_univ_of_forall h))
  have zx : z ≠ x := by intro e; subst z; exact hz hx
  by_cases one : A.card ≤ 1
  · refine ⟨z,fun p e u f => fix_two e zx f ?_⟩
    exact card_le_one_iff.mp one ((u _).mpr hx) hx
  by_cases two : A.card ≤ 2
  · obtain ⟨y,hy,yx⟩ := exists_mem_ne (by omega : 1 < A.card) x
    refine ⟨x,fun p e u f => fix_two e yx.symm f ?_⟩
    have k : (A.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
    exact card_le_one_iff.mp k
      (mem_erase.mpr ⟨fun w => yx (p.injective (w.trans f.symm)),(u _).mpr hy⟩)
      (mem_erase.mpr ⟨yx,hy⟩)
  refine ⟨x,fun p e u f => fix_two e zx.symm f ?_⟩
  have k : Aᶜ.card ≤ 1 := by rw [card_compl,Fintype.card_fin]; omega
  exact card_le_one_iff.mp k (mem_compl.mpr (fun h => hz ((u _).mp h))) (mem_compl.mpr hz)

theorem affine {r : Z → G} (F : Frame r X) {g : G} {q : Z} (nq : q ≠ 0)
    (eq : ∀ t, g*r t*g⁻¹=r (q*t)) :
    ∃ (p : Perm (Fin 4)) (b : Fin 4 → Z), ∀ i t, g • F.e (i,t)=F.e (p i,q*t+b i) := by
  let u (i : Fin 4) := F.e.symm (g • F.e (i,0))
  let a (i : Fin 4) := (u i).1
  let b (i : Fin 4) := (u i).2
  have act (i : Fin 4) (t : Z) : g • F.e (i,t)=F.e (a i,q*t+b i) := by
    have z : g • F.e (i,0)=F.e (a i,b i) := (F.e.apply_symm_apply _).symm
    calc
      _ = g • r t • F.e (i,0) := by rw [F.shift,add_zero]
      _ = _ := by rw [← mul_smul,mul_inv_eq_iff_eq_mul.mp (eq t),mul_smul,z,F.shift]
  have inject : Function.Injective a := by
    intro i j h
    let t := (b j-b i)/q
    have e : q*t+b i=b j := by rw [show q*t=b j-b i by exact mul_div_cancel₀ _ nq,sub_add_cancel]
    have v : g • F.e (i,t)=g • F.e (j,0) := by rw [act,act,h,e,mul_zero,zero_add]
    exact congrArg Prod.fst (F.e.injective (MulAction.injective g v))
  exact ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨inject,rfl⟩),b,act⟩

theorem leaf [FaithfulSMul G X] (S : Sylow 71 G)
    (W : Wheel (S : Subgroup G)) (F : Frame W.r X) (g : G)
    (cen : g ∈ centralizer (S : Set G)) (b : Fin 4 → Z)
    (act : ∀ i t, g • F.e (i,t)=F.e (i,t+b i))
    (i : Fin 4) (fix : g • F.e (i,0)=F.e (i,0)) : g=1 := by
  have power (n : ℕ) (k : Fin 4) (x : Z) :
      g^n • F.e (k,x)=F.e (k,x+n*b k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,ih,act,Nat.cast_succ,add_mul,one_mul,← add_assoc]
  have pow : g^71=1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨⟨k,t⟩,rfl⟩ := F.e.surjective y
    simp [power,show (71:Z)=0 by decide]
  have pg : IsPGroup 71 (zpowers g) := IsPGroup.of_card_dvd_pow (n := 1)
    (by rw [Nat.card_zpowers,pow_one]; exact orderOf_dvd_iff_pow_eq_one.mpr pow)
  have both : g ∈ zpowers g ⊓ normalizer (S : Set G) :=
    ⟨mem_zpowers g,centralizer_le_normalizer _ cen⟩
  rw [pg.inf_normalizer_sylow S] at both
  obtain ⟨t,rfl⟩ := (W.ran _).mp both.2
  rw [F.shift,add_zero] at fix
  rw [show t=0 from congrArg Prod.snd (F.e.injective fix),identity W.r W.add]

end Book.PageParity.Wave

/-! ## PageCentralSize -/

/-!
# The centralizer of the prime cycle has order at most 213
-/
namespace Book.PageParity.Wave
open Subgroup MulAction Finset
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Finite G]
  [Fintype X] [FaithfulSMul G X] [IsSimpleGroup G] {c : X → X → Bool}

theorem central_size (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (na : ¬IsMulCommutative G) (S : Sylow 71 G)
    (cp : Nat.card S=71) (W : Wheel (S : Subgroup G)) (F : Frame W.r X) :
    Nat.card (centralizer (S : Set G)) ≤ 213 := by
  classical
  let P : Subgroup G := S
  let C := centralizer (S : Set G)
  let _ := isCyclic_of_prime_card cp
  have le : P ≤ C := P.le_centralizer
  have norm : (P.subgroupOf C).Normal :=
    (normal_subgroupOf_iff_le_normalizer le).mpr (centralizer_le_normalizer _)
  have small (x : X) : (orbit C x).ncard ≤ 213 := by
    have a := Small.not_full sz hs red blue inv P C cp le norm x
    have b := Small.orbit_divisor P C le norm x
    rw [Small.prime_orbit sz hs red blue inv P cp] at b
    omega
  let z := F.e (0,0)
  let A := univ.filter (fun j => F.e (j,0) ∈ orbit C z)
  have m (g : G) (hg : g ∈ C) (x : X) : g • x ∈ orbit C z ↔ x ∈ orbit C z := by
    change (⟨g,hg⟩ : C) • x ∈ orbit C z ↔ _
    rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  have mem (i : Fin 4) (t : Z) : i ∈ A ↔ F.e (i,t) ∈ orbit C z := by
    have h := m (W.r t) (le ((W.ran _).mpr ⟨t,rfl⟩)) (F.e (i,0))
    rw [F.shift,add_zero] at h
    simpa only [A,mem_filter,mem_univ,true_and] using h.symm
  have sm : A ≠ univ := by
    intro e
    have big : orbit C z=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨⟨i,t⟩,rfl⟩ := F.e.surjective x
      exact (mem i t).mp (e.symm ▸ mem_univ _)
    have b := small z
    rw [big,Set.ncard_univ,Nat.card_eq_fintype_card,sz] at b
    omega
  obtain ⟨i,k⟩ := choose_layer A ⟨0,(mem 0 0).mpr (mem_orbit_self z)⟩ sm
  let y := F.e (i,0)
  have free (g : G) (hg : g ∈ C) (h : g • y=y) : g=1 := by
    have eq (t : Z) : g*W.r t*g⁻¹=W.r (1*t) := by
      rw [one_mul,mul_inv_eq_iff_eq_mul]
      exact (mem_centralizer_iff.mp hg _ ((W.ran _).mpr ⟨t,rfl⟩)).symm
    obtain ⟨p,b,w⟩ := affine F one_ne_zero eq
    simp only [one_mul] at w
    have one : p=1 := by
      apply k p (even_turn na F g p b w)
      · intro j
        rw [mem (p j) (0+b j),← w,m g hg,← mem]
      exact congrArg Prod.fst (F.e.injective ((w i 0).symm.trans h))
    rw [one] at w
    exact leaf S W F g hg b w i h
  have inj : Function.Injective (fun g : C => g • y) := by
    intro g h e
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply free _ (C.mul_mem (C.inv_mem g.property) h.property)
    rw [mul_smul,← show g.val • y=h.val • y from e,inv_smul_smul]
  have b := small y
  rw [show (orbit C y).ncard=Nat.card C from Set.ncard_range_of_injective inj] at b
  exact b

end Book.PageParity.Wave
