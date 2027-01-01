import BookRamsey
import BookPageParity
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Finite.Basic

/-! ## PageFourPrime -/

/-!
# Groups of order 4p at the even two-page endpoint

For a prime p greater than four with p ≡ 3 modulo 4, conjugation on
the subgroup of order p acts by identity or inversion. A commuting
involution extends that subgroup to a cyclic subgroup of index two.
-/

namespace Book.PageParity
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private theorem normal_four (P : Subgroup G) (card : Nat.card P = p)
    (ix : P.index=4) (large : 4<p) : P.Normal := by
  have pg : IsPGroup p P := IsPGroup.of_card (card.trans (pow_one p).symm)
  let S := pg.toSylow (by rw [ix]; exact Nat.not_dvd_of_pos_of_lt (by decide) large)
  have div : Nat.card (Sylow p G) ∣ 4 := ix ▸ S.card_dvd_index
  have small : Nat.card (Sylow p G) < p := lt_of_le_of_lt (Nat.le_of_dvd (by decide) div) large
  have one : Nat.card (Sylow p G) = 1 := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt hp.out.one_lt]
      using card_sylow_modEq_one p G
  let _ : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp one).1
  exact Sylow.normal_of_subsingleton S

omit [Finite G] [Fact p.Prime] in
private theorem conjugate_pow (t a : G) {q : ℕ} (act : t*a*t⁻¹=a^q) (m : ℕ) :
    t^m*a*(t^m)⁻¹=a^(q^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' t,show t*t^m*a*(t*t^m)⁻¹=t*(t^m*a*(t^m)⁻¹)*t⁻¹ by group,ih]
    change MulAut.conj t (a^(q^m)) = _
    rw [map_pow,MulAut.conj_apply,act,← pow_mul,pow_succ' q]

private theorem sign_action (a : G) (oa : orderOf a=p)
    (ix : (zpowers a).index=4) (large : 4<p) (res : p%4=3) (t : G) :
    t*a*t⁻¹=a ∨ t*a*t⁻¹=a⁻¹ := by
  let _ : (zpowers a).Normal :=
    normal_four _ ((Nat.card_zpowers a).trans oa) ix large
  have act : t*a*t⁻¹ ∈ zpowers a :=
    (inferInstance : (zpowers a).Normal).conj_mem _ (mem_zpowers a) t
  obtain ⟨q,hq⟩ := mem_powers_iff_mem_zpowers.mpr act
  have h4 : t^4 ∈ zpowers a := by simpa [ix] using (zpowers a).pow_index_mem t
  obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr h4
  have eq : a^(q^4) = a^1 := by
    rw [← conjugate_pow t a hq.symm 4,← hm,pow_one]
    rw [((Commute.refl a).pow_left m).eq,mul_assoc,mul_inv_cancel,mul_one]
  have mo := pow_eq_pow_iff_modEq.mp eq
  rw [oa,← ZMod.natCast_eq_natCast_iff] at mo
  push_cast at mo
  have nz : (q : ZMod p) ≠ 0 := by intro h; simp [h] at mo
  have fer : (q : ZMod p)^(p-1)=1 := by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (q : ZMod p) nz
  rw [show p-1=4*(p/4)+2 by omega,pow_add,pow_mul,mo,one_pow,one_mul] at fer
  rw [← hq]
  rcases sq_eq_one_iff.mp fer with e|e
  · left
    have j : q ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using e)
    rw [← oa] at j
    exact (pow_eq_pow_iff_modEq.mpr j).trans (pow_one a)
  · right
    have j : p ∣ q+1 := (ZMod.natCast_eq_zero_iff _ p).mp (by simp [e])
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_succ]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rwa [oa])

private theorem central_involution (size : Nat.card G = 4*p) (a : G)
    (oa : orderOf a=p) (ix : (zpowers a).index=4) (large : 4<p) (res : p%4=3) :
    ∃ z : G, orderOf z=2 ∧ ∀ t : G, Commute t z := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let C := centralizer ({a} : Set G)
  have bound : C.index ≤ 2 := by
    rw [show C=centralizer ({a} : Set G) from rfl,index_centralizer_eq_ncard]
    have inc : conjugatesOf a ⊆ ({a,a⁻¹} : Set G) := by
      intro b hb
      obtain ⟨t,rfl⟩ := isConj_iff.mp hb
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using sign_action a oa ix large res t
    have h := Set.ncard_insert_le a ({a⁻¹} : Set G)
    exact (Set.ncard_le_ncard inc).trans (by simpa using h)
  have two : 2 ∣ Nat.card C := by
    have h := C.index_mul_card
    rw [size] at h
    have pos := C.index_pos
    rcases (show C.index=1 ∨ C.index=2 by omega) with e|e <;> rw [e] at h <;> omega
  obtain ⟨x,ox⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 two
  let z : G := x.val
  have oz : orderOf z=2 := by simpa [z] using ox
  have ca : Commute z a := mem_centralizer_singleton_iff.mp x.property
  have z2 : z^2=1 := by rw [← oz,pow_orderOf_eq_one]
  let P := zpowers a
  let _ : P.Normal := normal_four _ ((Nat.card_zpowers a).trans oa) ix large
  have qsize : Nat.card (G ⧸ P)=2^2 := by rw [← P.index_eq_card]; exact ix
  have comm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) qsize
  refine ⟨z,oz,fun t => ?_⟩
  let w := t*z*t⁻¹*z⁻¹
  have hw : w ∈ P := by
    apply (QuotientGroup.eq_one_iff w).mp
    change QuotientGroup.mk' P (t*z*t⁻¹*z⁻¹) = 1
    simp only [map_mul,map_inv,comm.is_comm.comm (QuotientGroup.mk' P t) (QuotientGroup.mk' P z)]
    group
  obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr hw
  have cw : Commute w z := by rw [← hm]; exact ca.symm.pow_left m
  have w2 : w^2=1 := by
    have eq : (w*z)^2=1 := by
      rw [show w*z=t*z*t⁻¹ by unfold w; group,← MulAut.conj_apply,← map_pow,z2,map_one]
    rwa [cw.mul_pow,z2,mul_one] at eq
  have ow : orderOf w = 1 := by
    have h := orderOf_dvd_of_mem_zpowers hw
    rw [oa] at h
    exact (hp.out.eq_one_or_self_of_dvd _ h).resolve_right (fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
        (e ▸ orderOf_dvd_iff_pow_eq_one.mpr w2))
  have h := orderOf_eq_one_iff.mp ow
  change t*z=z*t
  calc
    t*z = w*z*t := by unfold w; group
    _ = z*t := by rw [h,one_mul]

theorem cyclic_half (size : Nat.card G=4*p) (large : 4<p) (res : p%4=3) :
    ∃ H : Subgroup G, H.index=2 ∧ ∀ t h : G, h ∈ H → t*h*t⁻¹=h ∨ t*h*t⁻¹=h⁻¹ := by
  obtain ⟨a,oa⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [size]; simp)
  have ix : (zpowers a).index=4 := by
    have h := (zpowers a).index_mul_card
    rw [Nat.card_zpowers,oa,size] at h
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h
  obtain ⟨z,oz,central⟩ := central_involution size a oa ix large res
  have cop : (orderOf a).Coprime (orderOf z) := by
    rw [oa,oz]
    exact hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have prod := (central a).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [oa,oz] at prod
  refine ⟨zpowers (a*z),?_,?_⟩
  · have h := (zpowers (a*z)).index_mul_card
    rw [Nat.card_zpowers,prod,size,← mul_assoc] at h
    have hp0 := hp.out.pos
    have k := Nat.eq_of_mul_eq_mul_right hp0 (show (zpowers (a*z)).index*2*p=4*p by nlinarith)
    omega
  · intro t h hh
    obtain ⟨m,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hh
    change MulAut.conj t ((a*z)^m) = _ ∨ MulAut.conj t ((a*z)^m) = _
    have zt : MulAut.conj t z = z := by
      rw [MulAut.conj_apply,(central t).eq,mul_assoc,mul_inv_cancel,mul_one]
    rw [map_pow,map_mul,zt,MulAut.conj_apply]
    rcases sign_action a oa ix large res t with e|e
    · exact Or.inl (by rw [e])
    · have zi : z⁻¹=z := (mul_eq_one_iff_eq_inv.mp
        (show z*z=1 by rw [← pow_two,← oz,pow_orderOf_eq_one])).symm
      right
      rw [e,← inv_pow,mul_inv_rev,zi,(central a⁻¹).eq]

section Groups
variable {L : Type} [Group L] [Fintype L] {c : L → L → Bool}

/-- A two-page endpoint witness at n=p+1 cannot be a Cayley graph. -/
theorem four_prime (size : Fintype.card L=4*p) (large : 4<p) (res : p%4=3)
    (hs : ∀ i j, c i j = c j i) (inv : LeftInvariant c) :
    Contains c false (p-1) ∨ Contains c true (p+1) := by
  obtain ⟨H,ix,action⟩ := cyclic_half (G := L)
    ((Nat.card_eq_fintype_card (α := L)).trans size) large res
  have h := index_two (n := p+1) (by omega) (by omega) hs inv H ix action
  rwa [show p+1-2=p-1 by omega] at h

theorem group_284 (size : Fintype.card L=284)
    (hs : ∀ i j, c i j = c j i) (inv : LeftInvariant c) :
    Contains c false 70 ∨ Contains c true 72 := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  exact four_prime (p:=71) size (by decide) (by decide) hs inv

end Groups

end Book.PageParity
