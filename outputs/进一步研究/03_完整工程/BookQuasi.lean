import BookRamsey
import BookNormal
import BookPerfect
import BookOrbitBounds

/-! ## ConfNormalQuotient -/

/-!
# Homogeneity of quotients by normal-subgroup orbits
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle MulAction
variable {X I J : Type} {S : X → X → ℤ} {G : Subgroup (Perm X)}
    {A : Subgroup G}

theorem normal_layers [Fintype X] (a : Acts S G) (norm : A.Normal) (x : X) :
    ∃ (e : orbitRel.Quotient A X × Fin (Nat.card (orbit A x)) ≃ X)
      (f : orbitRel.Quotient A X → A →* Perm (Fin (Nat.card (orbit A x)))), LayerAction A e f := by
  classical
  let d := Nat.card (orbit A x)
  let I := orbitRel.Quotient A X
  let _ := Fintype.ofFinite I
  have same (y : X) : Nat.card (orbit A y) = d := OrbitLimit.same A norm a.trans y x
  let phi (i : I) : Fin d ≃ orbit A i.out := (Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card,same])).symm
  let point (z : I × Fin d) := (phi z.1 z.2).val
  have tag (i : I) (t : Fin d) : (Quotient.mk'' (point (i,t)) : I) = i := by
    apply orbitRel.Quotient.mem_orbit.mp
    rw [orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq']
    exact (phi i t).property
  have inj : Function.Injective point := by
    rintro ⟨i,t⟩ ⟨j,u⟩ h
    have q : i = j := by rw [← tag i t,h,tag]
    subst j
    exact Prod.ext rfl ((phi i).injective (Subtype.ext h))
  have cnt : Fintype.card (I × Fin d) = Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card,OrbitLimit.degree same]
  let e := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card point).mpr ⟨inj,cnt⟩)
  let f (i : I) := (phi i).symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom A (orbit A i.out))
  refine ⟨e,f,⟨?_,?_⟩⟩
  · intro i y z
    obtain ⟨b,w⟩ := MulAction.exists_smul_eq A (phi i y) (phi i z)
    refine ⟨b,?_⟩
    change (phi i).symm (b • phi i y) = z
    rw [w,Equiv.symm_apply_apply]
  intro i b y
  change b • (phi i y).val = (phi i ((phi i).symm (b • phi i y))).val
  rw [Equiv.apply_symm_apply]
  rfl

theorem LayerAction.homogeneous [Fintype I] [Fintype J] {e : I × J ≃ X}
    {f : I → A →* Perm J} (l : LayerAction A e f)
    (a : Acts S G) (norm : A.Normal) (x : J) :
    PrimeCycle.homogeneous (fun i j => ∑ u, S (e (i,x)) (e (j,u))) := by
  classical
  have part := l.partition (fun b => a.keep b.val) x
  intro i j
  obtain ⟨g,t⟩ := a.trans (e (i,x)) (e (j,x))
  change g.val (e (i,x)) = e (j,x) at t
  let v (k : I) := (e.symm (g.val (e (k,x)))).1
  let h (k : I) (u : J) := (e.symm (g.val (e (k,u)))).2
  have tag (b : A) (z : X) : (e.symm (b.val.val z)).1 = (e.symm z).1 := by
    obtain ⟨⟨k,u⟩,rfl⟩ := e.surjective z
    rw [l.act,e.symm_apply_apply,e.symm_apply_apply]
  have image (k : I) (u : J) : (e.symm (g.val (e (k,u)))).1 = v k := by
    obtain ⟨b,rfl⟩ := l.trans k x u
    let c : A := ⟨g*b.val*g⁻¹,norm.conj_mem _ b.property g⟩
    rw [← l.act]
    have eq : g.val (b.val.val (e (k,x))) = c.val.val (g.val (e (k,x))) := by
      change _ = (g.val * b.val.val * g.val⁻¹) (g.val (e (k,x)))
      simp
    rw [eq,tag]
  have good (k : I) (u : J) : e (v k,h k u) = g.val (e (k,u)) := by
    rw [← image k u]
    exact e.apply_symm_apply _
  have onto : Function.Surjective v := by
    intro k
    obtain ⟨z,w⟩ := g.val.surjective (e (k,x))
    obtain ⟨⟨m,u⟩,rfl⟩ := e.surjective z
    exact ⟨m,by rw [← image m u,w,e.symm_apply_apply]⟩
  let w := Equiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,rfl⟩)
  have inj (k : I) : Function.Injective (h k) := by
    intro u y q
    have b := good k u
    rw [q,good] at b
    exact (Prod.mk.inj (e.injective (g.val.injective b))).2.symm
  refine ⟨w,?_,?_⟩
  · intro k m
    change (∑ u, S (e (v k,x)) (e (v m,u))) = ∑ u, S (e (k,x)) (e (m,u))
    rw [← part.sum (v k) (v m) (h k x)]
    symm
    apply Fintype.sum_equiv (Equiv.ofBijective (h m) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj m,rfl⟩))
    intro u
    change _ = S (e (v k,h k x)) (e (v m,h m u))
    rw [good,good,a.keep]
  change (e.symm (g.val (e (i,x)))).1 = j
  rw [t,e.symm_apply_apply]

end Book.ConfPrime

/-! ## ConfQuotientDet -/

/-!
# Fourier obstruction for integer quotients

The same determinant argument works for arbitrary integral matrices
whose square has constant off-diagonal correction. When the number of
indices is a prime power, counting fixed points supplies a free motion.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {X K : Type} [Fintype X] [Field K] {S : X → X → ℤ}
    {g : Perm X} {p r k v d : ℕ} [hp : Fact p.Prime] {z : K}

omit [Fintype X] in
private theorem shift_block (a : preserves S g) (hz : z ^ p = 1) (nz : z ≠ 1)
    {e : Fin r × ZMod p ≃ X} (shift : ∀ i t d, e (i,d+t) = move g d (e (i,t)))
    (k j : Fin r) (t : ZMod p) :
    (∑ u : ZMod p, (S (e (k,t)) (e (j,u)) : K) * phase z u) =
      phase z t * block e S z k j := by
  unfold block
  rw [mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft t)
  intro u
  change phase z t * ((S (e (k,0)) (e (j,u)) : K) * phase z u) =
    (S (e (k,t)) (e (j,t+u)) : K) * phase z (t+u)
  rw [phase_add hz nz]
  have w : S (e (k,t)) (e (j,t+u)) = S (e (k,0)) (e (j,u)) := by
    have h (x y : X) : S (move g t x) (move g t y) = S x y := a.pow t.val x y
    simpa only [← shift,add_zero] using h (e (k,0)) (e (j,u))
  rw [w]
  ring

private theorem weighted_block [DecidableEq X]
    (sq : ∀ i j, (∑ u, S i u * S u j) = (if i=j then (v:ℤ) else 0) - d)
    (a : preserves S g) (hz : z ^ p = 1) (nz : z ≠ 1)
    {e : Fin r × ZMod p ≃ X} (shift : ∀ i t b, e (i,b+t) = move g b (e (i,t))) :
    block e S z * block e S z = (v : K) • (1 : Matrix (Fin r) (Fin r) K) := by
  have pair (x y : X) :
      (∑ q, (S x q : K) * (S q y : K)) = (if x=y then (v : K) else 0) - (d : K) := by
    have w := congrArg (fun t : ℤ => (t:K)) (sq x y)
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite,Int.cast_natCast,
      Int.cast_zero] using w
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ q, ∑ u : ZMod p,
          ((S (e (i,0)) q : K) * (S q (e (j,u)) : K)) * phase z u := by
      rw [← e.sum_comp (fun q => ∑ u : ZMod p,
        ((S (e (i,0)) q : K) * (S q (e (j,u)) : K)) * phase z u),Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [show block e S z i k = ∑ t : ZMod p, (S (e (i,0)) (e (k,t)) : K) * phase z t from rfl,
        sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_assoc,← shift_block a hz nz shift]
      simp only [mul_sum,mul_assoc]
    _ = ∑ u : ZMod p,
        ((if e (i,0) = e (j,u) then (v : K) else 0) - (d : K)) * phase z u := by
      rw [sum_comm]
      simp only [← sum_mul,pair]
    _ = _ := by
      simp only [sub_mul,sum_sub_distrib,← mul_sum,phase_sum hz nz,e.apply_eq_iff_eq,
        Prod.mk.injEq,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      by_cases h : i=j
      · simp [h,ite_mul,phase]
      simp [h]

theorem weighted_root [DecidableEq X]
    (sq : ∀ i j, (∑ u, S i u * S u j) = (if i=j then (v:ℤ) else 0) - d)
    (a : preserves S g) (o : orderOf g = p) (size : Fintype.card X = r*p)
    (free : ∀ x, g x ≠ x) (odd : Odd r)
    (hz : z ^ p = 1) (nz : z ≠ 1) : IsSquare (v : K) := by
  obtain ⟨e,h⟩ := coordinates o free size
  have w := congrArg Matrix.det (weighted_block sq a hz nz h)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at w
  obtain ⟨u,t⟩ := odd
  by_cases b : (v : K) = 0
  · rw [b]
    exact ⟨0,by simp⟩
  refine ⟨(block e S z).det / (v : K)^u,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (pow_ne_zero _ b) (pow_ne_zero _ b)),
    w,t,pow_succ,two_mul,pow_add]
  ring

theorem prime_degree_motion (tr : homogeneous S)
    (size : Fintype.card X = r*p) (power : Fintype.card X = p^k) (x : X) :
    ∃ g : Perm X, preserves S g ∧ orderOf g = p ∧ ∀ y, g y ≠ y := by
  classical
  obtain ⟨g,a,o,b⟩ := periodic_fixed tr (p := p)
    (by rw [size]; exact dvd_mul_left _ _) (dvd_of_eq power.symm) x
  obtain ⟨y,m⟩ : ∃ y, g y ≠ y := by
    by_contra! h
    have t : g = 1 := Perm.ext h
    rw [t,orderOf_one] at o
    exact hp.out.ne_one o.symm
  have lt : (g.supportᶜ).card < p^k := by
    have pos := card_pos.mpr ⟨y,Perm.mem_support.mpr m⟩
    rw [card_compl,← power]
    have sz := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
    omega
  have z := Nat.eq_zero_of_dvd_of_lt b lt
  refine ⟨g,a,o,?_⟩
  intro i e
  have hi : i ∈ g.supportᶜ := by simp [Perm.mem_support,e]
  exact (card_pos.mpr ⟨i,hi⟩).ne' z

theorem quotient261 [DecidableEq X] (size : Fintype.card X = 3 ∨ Fintype.card X = 9)
    (sq : ∀ i j, (∑ u, S i u * S u j) = (if i=j then ((261:ℕ):ℤ) else 0) - d) :
    ¬homogeneous S := by
  intro tr
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨t,u,m,n,b⟩ : ∃ t u, Fintype.card X = t*3 ∧ Fintype.card X = 3^u ∧ Odd t := by
    rcases size with h|h
    · exact ⟨1,1,h,h,by decide⟩
    exact ⟨3,2,h,h,by decide⟩
  obtain ⟨g,a,o,f⟩ := prime_degree_motion tr m n x
  exact nonsquare (a := 261) (q := 19) (m := 9) (by decide) (by decide) (by decide)
    (weighted_root sq a o m f b (z := (7:ZMod 19)) (by decide) (by decide))

end Book.ConfPrime

/-! ## KQuasiprimitive261 -/

/-!
# Quasiprimitivity in degree 261

Every nontrivial normal subgroup of every transitive automorphism
subgroup of a conference graph of degree 261 must itself be transitive.
-/

namespace Book
open Equiv Finset PrimeCycle MulAction
variable {X : Type} [Fintype X] {G : Subgroup (Perm X)}

theorem ConfPrime.quasiprimitive261 {S : X → X → ℤ} (size : Fintype.card X = 261)
    (s : Conference S) (a : Acts S G) (A : Subgroup G) (norm : A.Normal)
    (ne : A ≠ ⊥) (x y : X) : ∃ g : A, g • x = y := by
  classical
  let d := Nat.card (orbit A x)
  let I := orbitRel.Quotient A X
  let _ := Fintype.ofFinite I
  have large : 9 < d := normal_orbit_large size s a A norm ne x
  have same (z : X) : Nat.card (orbit A z) = d := OrbitLimit.same A norm a.trans z x
  have cnt : 261 = Fintype.card I * d := by
    rw [← size,← Nat.card_eq_fintype_card (α := I)]
    exact OrbitLimit.degree same
  have one : Fintype.card I = 1 := by
    by_contra h
    have bd : Fintype.card I < 29 := by
      by_contra! bad
      have w := Nat.mul_le_mul bad (show 10 ≤ d by omega)
      omega
    have dv : Fintype.card I ∣ 29*9 := by
      rw [show 29*9=261 by decide,cnt]
      exact dvd_mul_right _ _
    have u : ¬29 ∣ Fintype.card I :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at cnt; contradiction)) bd
    have nine : Fintype.card I ∣ 9 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 29)).mpr u).symm.dvd_of_dvd_mul_left dv
    obtain ⟨k,hk,ek⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3) (m := 2)).mp nine
    have cases : Fintype.card I = 3 ∨ Fintype.card I = 9 := by
      interval_cases k <;> norm_num at ek <;> omega
    obtain ⟨e,f,l⟩ := normal_layers a norm x
    let b : Fin d := ⟨0,by omega⟩
    have part := l.partition (fun u => a.keep u.val) b
    have sq := part.square s b
    rw [size] at sq
    exact quotient261 cases sq (l.homogeneous a norm b)
  rw [one,one_mul] at cnt
  have card : Fintype.card (orbit A x) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card,size]
    exact cnt.symm
  have v := (Fintype.bijective_iff_injective_and_card
    (Subtype.val : orbit A x → X)).mpr ⟨Subtype.val_injective,card⟩
  obtain ⟨b,rfl⟩ := v.surjective y
  exact b.property

theorem KTwo.normal_66 {c : X → X → Bool} (size : Fintype.card X = 261)
    (sym : ∀ i j, c i j = c j i) (trans : ∀ x y : X, ∃ g : G, g • x = y)
    (inv : ∀ g : G, ∀ i j, i ≠ j → c (g • i) (g • j) = c i j)
    (A : Subgroup G) (norm : A.Normal) (ne : A ≠ ⊥)
    (x y : X) (gap : ∀ b : A, b • x ≠ y) :
    KTwo.Contains c false 66 ∨ KTwo.Contains c true 66 := by
  by_contra! b
  obtain ⟨S,s,rep⟩ := KTwo.realizing (n := 66) size (by decide) sym b.1 b.2
  have act : ConfPrime.Acts S G := by
    refine ⟨trans,?_⟩
    intro g i j
    by_cases e : i=j
    · subst j
      rw [s.diag,s.diag]
    rw [rep _ _ (g.val.injective.ne e),rep i j e]
    exact congrArg val (inv g i j e)
  obtain ⟨u,w⟩ := ConfPrime.quasiprimitive261 size s act A norm ne x y
  exact gap u w

end Book
