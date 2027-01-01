import BookRamsey
import BookCharDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Extension
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! ## PageRoots71 -/

/-!
# Power substitutions for a root of order 71

The shift by 1 makes the relevant polynomial Eisenstein at 71.
Thus each nontrivial 71st root can be sent to any other one
inside an algebraic closure of the rationals.
-/
namespace Book.PageParity.Char
noncomputable section
open Polynomial
abbrev Closure := AlgebraicClosure ℚ

private def aux : ℤ[X] := divX ((X+1)^71-1)
private def test : ℚ[X] := aux.map (Int.castRingHom ℚ)

private theorem coeff (n : ℕ) : aux.coeff n=((71 : ℕ).choose (n+1) : ℤ) := by
  rw [aux,coeff_divX,coeff_sub,coeff_X_add_one_pow,coeff_one,ite_eq_right (Nat.succ_ne_zero n),sub_zero]

private theorem degree_aux71 : aux.natDegree=70 := by
  rw [aux,natDegree_divX_eq_natDegree_tsub_one,natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  simp

private theorem monic : aux.Monic := by
  rw [Monic,leadingCoeff,degree_aux71,coeff]
  simp

private theorem irreducible : Irreducible test := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).mp
  have hp : Prime (71:ℤ) := by
    refine ⟨by decide,fun h => (by decide : ¬(71:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp h),?_⟩
    intro a b h
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul] at h
    rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs]
    exact (show Nat.Prime 71 by decide).dvd_mul.mp h
  have z : aux ≠ 0 := monic.ne_zero
  refine irreducible_of_eisenstein_criterion (Ideal.span_singleton_prime hp.ne_zero |>.mpr hp)
    ?_ ?_ ?_ ?_ monic.isPrimitive
  · rw [monic.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [Ideal.mem_span_singleton,coeff]
    have h : n<70 := by rwa [← degree_aux71,← coe_lt_degree] 
    have dv : 71 ∣ (71 : ℕ).choose (n+1)*(n+1) := ⟨_, (Nat.add_one_mul_choose_eq 70 n).symm⟩
    have u := ((show Nat.Prime 71 by decide).dvd_mul.mp dv).resolve_right (by omega)
    exact_mod_cast u
  · rw [degree_eq_natDegree z,degree_aux71]
    decide
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff]
  norm_num

private theorem zero {x : Closure} (hx : x^71=1) (ne : x ≠ 1) :
    aeval (x-1) test=0 := by
  have eq : aux*X=((X+1)^71-1) := by
    have e := divX_mul_X_add ((X+1)^71-1 : ℤ[X])
    rw [coeff_sub,coeff_X_add_one_pow] at e
    simpa [aux] using e
  have e := congrArg (fun q : ℤ[X] => aeval (x-1) (q.map (Int.castRingHom ℚ))) eq
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,
    map_X,Polynomial.map_one,map_mul,map_pow,map_sub,map_add,aeval_X,map_one,
    sub_add_cancel,hx,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)

theorem power_substitution {x y : Closure}
    (hx : x^71=1) (nx : x ≠ 1) (hy : y^71=1) (ny : y ≠ 1) :
    ∃ σ : Closure →ₐ[ℚ] Closure, σ x=y := by
  have m := minpoly.eq_of_irreducible_of_monic irreducible (zero hx nx)
    (monic.map (Int.castRingHom ℚ))
  have h : aeval (y-1) (minpoly ℚ (x-1))=0 := by rw [← m]; exact zero hy ny
  obtain ⟨σ,e⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x => ⟨Algebra.IsIntegral.isIntegral x,IsAlgClosed.splits _⟩) h
  rw [map_sub,map_one] at e
  exact ⟨σ,sub_left_injective e⟩

end
end Book.PageParity.Char

/-! ## PageWave -/

/-!
# Finite Fourier sums on the 71-cycle
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
noncomputable section
abbrev Z := ZMod 71
local instance prime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
private def root := (Char.phase (Multiplicative Z) Closure).choose

def χ (x : Z) := root (Multiplicative.ofAdd x)

theorem zero : χ 0=1 := map_one root

theorem add (x y : Z) : χ (x+y)=χ x * χ y := map_mul root _ _

theorem inj : Function.Injective χ :=
  ((Char.phase (Multiplicative Z) Closure).choose_spec).comp Multiplicative.ofAdd.injective

theorem power (x : Z) (n : ℕ) : χ x^n=χ (n*x) := by
  induction n with
  | zero => simp [zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,add]

theorem twist (t : Z) (nt : t ≠ 0) :
    ∃ σ : Closure →ₐ[ℚ] Closure, ∀ u : Z, σ (χ u)=χ (t*u) := by
  have p (v : Z) : χ v^71=1 := by
    rw [power,show ((71:ℕ):Z)=0 by decide,zero_mul,zero]
  have e (v : Z) (hv : v ≠ 0) : χ v ≠ 1 := fun h => hv (inj (h.trans zero.symm))
  obtain ⟨σ,hσ⟩ := Char.power_substitution (p 1) (e 1 one_ne_zero) (p t) (e t nt)
  refine ⟨σ,fun u => ?_⟩
  have a := congrArg (fun z : Closure => z^u.val) hσ
  change (σ (χ 1))^u.val=(χ t)^u.val at a
  rw [← map_pow,power,power,ZMod.natCast_zmod_val,mul_one,mul_comm u t] at a
  exact a

theorem total (x : Z) : (∑ i : Z, χ (i*x)) = if x=0 then 71 else 0 := by
  by_cases e : x=0
  · simp [e,zero,Z,ZMod.card]
  let f (i : Z) := χ (i*x)
  have eq : (∑ i, f i) * χ x = ∑ i, f i := by
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro i
    simp [f,add_mul,add]
  have ne : χ x ≠ 1 := fun h => e (inj (h.trans zero.symm))
  rw [ite_eq_right e]
  exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,eq,sub_self] :
    (∑ i, f i)*(χ x-1)=0)).resolve_right (sub_ne_zero.mpr ne)

abbrev Seq := Z → Closure
def coeff (f : Seq) (i : Z) := ∑ t : Z, χ (i*t)*f t

theorem scale (f : Seq) (i : Z) (σ : Closure →ₐ[ℚ] Closure) (t : Z)
    (hs : ∀ u, σ (χ u)=χ (t*u)) :
    coeff (σ ∘ f) (t*i)=σ (coeff f i) := by
  simp only [coeff,Function.comp_apply,map_sum,map_mul,hs,mul_assoc]

theorem invert (f : Seq) (t : Z) :
    (∑ i, χ (i*(-t))*coeff f i)=71*f t := by
  have x (u : Z) :
      (∑ i : Z, χ (i*(-t))*(χ (i*u)*f u)) = if u=t then 71*f u else 0 := by
    simp only [← mul_assoc,← add,← mul_add,← sum_mul,total]
    by_cases e : u=t
    · simp [e]
    simp [neg_add_eq_zero,e,Ne.symm e]
  unfold coeff
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [x]
  simp

theorem product (f h : Seq) (i : Z) :
    (∑ u, coeff f u*coeff h (i-u)) = 71*coeff (f*h) i := by
  have a (t : Z) :
      (∑ u, coeff f u*(χ ((i-u)*t)*h t))=71*(χ (i*t)*(f t*h t)) := by
    have b (u : Z) : coeff f u*(χ ((i-u)*t)*h t) =
        χ (i*t)*h t*(χ (u*(-t))*coeff f u) := by
      rw [sub_mul,sub_eq_add_neg,← mul_neg,add]
      ring
    simp_rw [b]
    rw [← mul_sum,invert]
    ring
  change (∑ u, coeff f u * (∑ t, χ ((i-u)*t)*h t))=_
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [a]
  rw [← mul_sum]
  rfl

theorem constant_coeff (c : Closure) (i : Z) (ne : i ≠ 0) :
    coeff (fun _ => c) i = 0 := by
  unfold coeff
  simp_rw [mul_comm i]
  rw [← sum_mul,total,ite_eq_right ne,zero_mul]

end
end Book.PageParity.Wave

/-! ## PageShort -/

/-!
# Short dilates of sparse frequency sets

Four arbitrary residues, or six residues closed under negation,
can be dilated into a short interval. Pigeonholing three residues
in four boxes suffices since 4³ < 71. A nontrivial subset of such
a set has an ordered difference attained just once.
-/
namespace Book.PageParity.Wave
open Finset
attribute [local instance] prime71

def Short (T : Finset Z) :=
  ∃ a b : Z, a ≠ 0 ∧ ∀ x ∈ T, (a*x+b).val ≤ 34

private theorem small_diff (x y : Z) (h : x.val/18=y.val/18) :
    (x-y+17).val ≤ 34 := by
  have q : y.val ≤ x.val+17 := by omega
  have e : x-y+17 = (↑(x.val+17-y.val : ℕ) : Z) := by
    rw [Nat.cast_sub q,Nat.cast_add,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    ring
  rw [e,ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem boxes (T : Finset Z) (small : T.card ≤ 3) :
    ∃ a : Z, a ≠ 0 ∧ ∀ t ∈ T, (a*t+17).val ≤ 34 ∧ (a*(-t)+17).val ≤ 34 := by
  let box (x : Z) : Fin 4 := ⟨x.val/18,by have := x.val_lt; omega⟩
  let F (x : Z) (t : T) := box (x*t.val)
  have bad : ¬ Function.Injective F := by
    intro inj
    have q := Fintype.card_le_of_injective F inj
    rw [show Fintype.card Z=71 from ZMod.card _,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe] at q
    have e : 4^T.card ≤ 4^(3:ℕ) := Nat.pow_le_pow_right (by decide) small
    omega
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,e,ne⟩ := bad
  refine ⟨x-y,sub_ne_zero.mpr ne,fun t ht => ?_⟩
  have u : (x*t).val/18=(y*t).val/18 := congrArg Fin.val (congrFun e ⟨t,ht⟩)
  rw [mul_neg,sub_mul,neg_sub]
  exact ⟨small_diff _ _ u,small_diff _ _ u.symm⟩

theorem short_four (T : Finset Z) (small : T.card ≤ 4) : Short T := by
  rcases eq_empty_or_nonempty T with h|⟨x,hx⟩
  · exact ⟨1,0,one_ne_zero,by simp [h]⟩
  let U := (T.erase x).image (fun t => t-x)
  have c : U.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hx];omega)
  obtain ⟨a,ne,e⟩ := boxes U c
  refine ⟨a,17-a*x,ne,fun t ht => ?_⟩
  rw [show a*t+(17-a*x)=a*(t-x)+17 by ring]
  by_cases h : t=x
  · rw [h,sub_self,mul_zero,zero_add]; decide
  exact (e _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,ht⟩))).1

theorem short_six (T : Finset Z) (small : T.card ≤ 6)
    (rev : ∀ t ∈ T, -t ∈ T) : Short T := by
  let U := T.filter (fun t => t ≠ 0 ∧ t.val ≤ 35)
  let V := U.image Neg.neg
  have disj : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨_,nt,b⟩ := mem_filter.mp ht
    have w := (mem_filter.mp hx).2.2
    let _ := NeZero.mk nt
    rw [ZMod.val_neg_of_ne_zero] at w
    omega
  have sub : U ∪ V ⊆ T := by
    intro t h
    rcases mem_union.mp h with a|b
    · exact (mem_filter.mp a).1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp b
    exact rev y (mem_filter.mp hy).1
  have b := card_le_card sub
  rw [card_union_of_disjoint disj,
    show V.card=U.card from card_image_of_injective _ neg_injective] at b
  obtain ⟨a,ne,e⟩ := boxes U (by omega)
  refine ⟨a,17,ne,fun t ht => ?_⟩
  by_cases nz : t=0
  · subst t; rw [mul_zero,zero_add]; decide
  by_cases low : t.val ≤ 35
  · exact (e _ (mem_filter.mpr ⟨ht,nz,low⟩)).1
  let _ := NeZero.mk nz
  have k : -t ∈ U := mem_filter.mpr ⟨rev t ht,neg_ne_zero.mpr nz,by
    rw [ZMod.val_neg_of_ne_zero]; omega⟩
  simpa only [neg_neg] using (e _ k).2

theorem short_fifth (T : Finset Z) (q : Z) (ne : q ≠ 0)
    (same : ∀ t ∈ T, (q*t)^5=1) : Short T := by
  have bound : ∀ t : Z, t^5=1 → (3*t).val ≤ 34 := by decide +kernel
  refine ⟨3*q,0,mul_ne_zero (by decide) ne,fun t ht => ?_⟩
  rw [add_zero,mul_assoc]
  exact bound _ (same t ht)

end Book.PageParity.Wave

/-! ## PageSpread -/

/-!
# A four-valued function on the 71-cycle

A nonconstant function taking at most four values has at least
24 nonzero frequencies. Its substitutions by field embeddings,
modulo constants, span a space of dimension at most three. The
supports of a basis must together cover all 70 frequencies.
-/
namespace Book.PageParity.Wave
open Finset Module
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
attribute [local instance] prime71

private theorem cover {U : Type} [Fintype U] (card : Fintype.card U ≤ 3)
    (f : Seq) (k : Z) (nk : k ≠ 0) (fk : coeff f k ≠ 0)
    (v : Zˣ → U → Closure) (L : Z → (U → Closure) →ₗ[Closure] Closure)
    (mul : ∀ i : Z, i ≠ 0 → ∀ t : Zˣ, L (t.val*i) (v t)=0 ↔ coeff f i=0)
    (D : Finset Z) (few : D.card ≤ 23)
    (sup : ∀ i, i ≠ 0 → coeff f i ≠ 0 → i ∈ D) : False := by
  obtain ⟨ι,a,inj,sp,ind⟩ := exists_linearIndependent' Closure v
  let _ := Fintype.ofInjective a inj
  have bound := ind.fintype_card_le_finrank
  rw [Module.finrank_pi] at bound
  let F (j : ι) := D.image (fun i => (a j).val*i)
  have sub : (univ.erase (0 : Z)) ⊆ univ.biUnion F := by
    intro x hx
    have nx := (mem_erase.mp hx).1
    by_contra bad
    have ker : Submodule.span Closure (Set.range (v ∘ a)) ≤ LinearMap.ker (L x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      let y := (a j).val⁻¹*x
      have xy : (a j).val*y=x := mul_inv_cancel_left₀ (a j).ne_zero x
      have ny : y ≠ 0 := by intro h; rw [h,mul_zero] at xy; exact nx xy.symm
      have q : coeff f y=0 := by
        by_contra h
        exact bad (mem_biUnion.mpr ⟨j,mem_univ j,mem_image.mpr ⟨y,sup y ny h,xy⟩⟩)
      have e := (mul y ny (a j)).mpr q
      rw [xy] at e
      exact e
    rw [sp] at ker
    let t : Zˣ := Units.mk0 (x/k) (div_ne_zero nx nk)
    have tx : t.val*k=x := div_mul_cancel₀ x nk
    apply fk
    apply (mul k nk t).mp
    rw [tx]
    exact ker (Submodule.subset_span (Set.mem_range_self t))
  have lower := (card_le_card sub).trans card_biUnion_le
  have upper := sum_le_sum (s := univ) (f := fun j => (F j).card)
    (g := fun _ => 23) (fun _ _ => card_image_le.trans few)
  rw [sum_const,card_univ,smul_eq_mul] at upper
  rw [card_erase_of_mem (mem_univ _),card_univ,show Fintype.card Z=71 from ZMod.card _] at lower
  omega

theorem few_values (f : Seq) (small : (univ.image f).card ≤ 4)
    (D : Finset Z) (few : D.card ≤ 23)
    (sup : ∀ i, i ≠ 0 → coeff f i ≠ 0 → i ∈ D) : ∀ x, f x=f 0 := by
  let S := (univ.image f).erase (f 0)
  have c : Fintype.card S ≤ 3 := by
    rw [Fintype.card_coe,show S=(univ.image f).erase (f 0) from rfl,
      card_erase_of_mem (mem_image_of_mem _ (mem_univ _))]
    omega
  choose σ hs using fun t : Zˣ => twist t.val t.ne_zero
  let v (t : Zˣ) (u : S) := σ t u.val - σ t (f 0)
  let lift (w : S → Closure) (x : Z) :=
    if h : f x ∈ S then w ⟨f x,h⟩ else 0
  let L (i : Z) : (S → Closure) →ₗ[Closure] Closure :=
    { toFun := fun w => coeff (lift w) i
      map_add' := by
        intro u w
        unfold coeff
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases h : f x ∈ S <;> simp [lift,h,mul_add]
      map_smul' := by
        intro a w
        simp only [coeff,RingHom.id_apply,smul_eq_mul,mul_sum]
        apply sum_congr rfl
        intro x _
        by_cases h : f x ∈ S <;> simp [lift,h,mul_left_comm] }
  have mul (i : Z) (ni : i ≠ 0) (t : Zˣ) : L (t.val*i) (v t)=0 ↔ coeff f i=0 := by
    have eq (x : Z) : lift (v t) x=σ t (f x)-σ t (f 0) := by
      by_cases h : f x=f 0
      · simp [lift,h,S]
      have z : f x ∈ S := mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ _)⟩
      simp [lift,z,v]
    change coeff (lift (v t)) (t.val*i)=0 ↔ _
    have q : coeff (lift (v t)) (t.val*i) =
        coeff (σ t ∘ f) (t.val*i)-coeff (fun _ => σ t (f 0)) (t.val*i) := by
      simp [coeff,eq,mul_sub,sum_sub_distrib]
    rw [q,constant_coeff _ _ (mul_ne_zero t.ne_zero ni),sub_zero,scale f i _ _ (hs t)]
    exact map_eq_zero_iff _ (σ t).injective
  have no (i : Z) (ne : i ≠ 0) : coeff f i=0 := by
    by_contra fk
    exact cover c f i ne fk v L mul D few sup
  have eq (x : Z) : 71*f x=coeff f 0 := by
    rw [← invert]
    rw [sum_eq_single_of_mem 0 (mem_univ _) (fun i _ hi => by rw [no i hi,mul_zero])]
    rw [zero_mul,zero,one_mul]
  exact fun x => mul_left_cancel₀ (by norm_num : (71:Closure) ≠ 0) ((eq x).trans (eq 0).symm)

end
end Book.PageParity.Wave

/-! ## PageDifference -/

/-!
# Differences of sparse frequency sets
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71

def diff (T : Finset Z) := T.offDiag.image (fun z => z.1-z.2)

theorem diff_five (T : Finset Z) (small : T.card ≤ 5) : (diff T).card ≤ 23 := by
  apply card_image_le.trans
  rw [offDiag_card]
  have h := Nat.mul_le_mul small (show T.card-1 ≤ 4 by omega)
  rw [Nat.mul_sub,Nat.mul_one] at h
  omega

theorem diff_six (T : Finset Z) (small : T.card ≤ 6) (rev : ∀ x ∈ T, -x ∈ T) :
    (diff T).card ≤ 23 := by
  let _ : LinearOrder Z := LinearOrder.lift' (fun x : Z => x.val) (ZMod.val_injective 71)
  let L := (T ×ˢ T).filter (fun x => x.1 < x.2)
  have card : L.card ≤ 15 := by
    unfold L
    rw [card_product_filter_lt]
    exact Nat.choose_le_choose 2 small
  let U := L.image (fun z => z.1+z.2)
  let V := T.image (fun t => t+t)
  have sub : diff T ⊆ U ∪ V := by
    intro x hx
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp h
    change i-j ∈ _
    rw [sub_eq_add_neg]
    rcases lt_trichotomy i (-j) with a|a|a
    · exact mem_union_left _ (mem_image.mpr ⟨(i,-j),
        mem_filter.mpr ⟨mem_product.mpr ⟨hi,rev _ hj⟩,a⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,hi,by rw [a]⟩)
    exact mem_union_left _ (mem_image.mpr ⟨(-j,i),
      mem_filter.mpr ⟨mem_product.mpr ⟨rev _ hj,hi⟩,a⟩,add_comm _ _⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (by have u : U.card ≤ 15 := card_image_le.trans card
        have v : V.card ≤ 6 := card_image_le.trans small
        omega))

theorem short_unique (T A : Finset Z) (short : Short T) (sub : A ⊆ T)
    {p q : Z} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
      ∀ u ∈ A, ∀ v ∈ A, u-v=i-j → u=i := by
  obtain ⟨a,b,na,h⟩ := short
  let v (x : Z) := (a*x+b).val
  have inj : Function.Injective v := fun x y e =>
    mul_left_cancel₀ na (add_right_cancel (ZMod.val_injective 71 e))
  obtain ⟨i,hi,hi'⟩ := exists_max_image A v ⟨p,hp⟩
  obtain ⟨j,hj,hj'⟩ := exists_min_image A v ⟨p,hp⟩
  have n : i ≠ j := by
    intro e
    subst i
    exact ne (inj (le_antisymm ((hi' p hp).trans (hj' q hq)) ((hi' q hq).trans (hj' p hp))))
  refine ⟨i,hi,j,hj,n,?_⟩
  intro x hx y hy eq
  have small (z w : Z) (hz : z ∈ A) (hw : w ∈ A) : v z+v w < 71 := by
    have u : v z ≤ 34 := h z (sub hz)
    have k : v w ≤ 34 := h w (sub hw)
    omega
  have e : (↑(v x+v j : ℕ) : Z)=(↑(v i+v y : ℕ) : Z) := by
    unfold v
    rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      show a*x+b+(a*j+b) = a*(x+j)+2*b by ring,
      show a*i+b+(a*y+b) = a*(i+y)+2*b by ring,sub_eq_sub_iff_add_eq_add.mp eq]
  have r := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (small _ _ hx hj),ZMod.val_natCast_of_lt (small _ _ hi hy)] at r
  have u := hi' _ hx
  have k := hj' _ hy
  exact inj (by omega)

end Book.PageParity.Wave

/-! ## PageFlat -/

/-!
# Products with the inverse character

A vector supported on a short interval of frequencies has at
most one frequency if its product with the reversed conjugate
is constant.
-/
namespace Book.PageParity.Wave
open Finset
open Book.PageParity.Char (Closure)
open scoped Classical
noncomputable section
attribute [local instance] prime71

def conj : Closure →ₐ[ℚ] Closure := (twist (-1) (neg_ne_zero.mpr one_ne_zero)).choose

theorem conj_coeff (f : Seq) (i : Z) :
    coeff (conj ∘ f) i=conj (coeff f (-i)) := by
  have h := scale f (-i) conj (-1) ((twist (-1) (neg_ne_zero.mpr one_ne_zero)).choose_spec)
  simpa only [neg_one_mul,neg_neg] using h

theorem conj_ne (f : Seq) (i : Z) :
    coeff (conj ∘ f) i ≠ 0 ↔ coeff f (-i) ≠ 0 := by
  rw [conj_coeff]
  exact not_congr (map_eq_zero_iff _ conj.injective)

def paired (f : Seq) : Seq := f*(conj ∘ f)

theorem paired_sparse (T : Finset Z) (f : Seq) (lim : ∀ i, coeff f i ≠ 0 → i ∈ T)
    (few : (diff T).card ≤ 23) (vals : (univ.image (paired f)).card ≤ 4) :
    ∀ x, paired f x=paired f 0 := by
  apply few_values (paired f) vals (diff T) few
  intro i ne h
  have nz : (∑ u, coeff f u * coeff (conj ∘ f) (i-u)) ≠ 0 := by
    rw [product]
    exact mul_ne_zero (by norm_num) h
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero nz
  have a := lim u (left_ne_zero_of_mul hu)
  have b := lim _ ((conj_ne _ _).mp (right_ne_zero_of_mul hu))
  exact mem_image.mpr ⟨(u,-(i-u)),mem_offDiag.mpr ⟨a,b,by
    intro e
    apply ne
    have q : u- -(i-u)=i := by ring
    change u= -(i-u) at e
    rw [← q,← e,sub_self]⟩,by change u- -(i-u)=i; ring⟩

theorem unique (T : Finset Z) (f : Seq) (lim : ∀ i, coeff f i ≠ 0 → i ∈ T)
    (short : Short T) (fixed : ∀ x, paired f x=paired f 0) {p q : Z}
    (hp : coeff f p ≠ 0) (hq : coeff f q ≠ 0) : p=q := by
  let A := univ.filter (fun i => coeff f i ≠ 0)
  have mem (i : Z) : i ∈ A ↔ coeff f i ≠ 0 := by simp [A]
  have sub : A ⊆ T := fun i hi => lim i ((mem _).mp hi)
  by_contra ne
  obtain ⟨i,hi,j,hj,n,key⟩ := short_unique T A short sub ((mem _).mpr hp) ((mem _).mpr hq) ne
  have van : coeff (paired f) (i-j)=0 := by
    rw [show paired f=(fun _ => paired f 0) from funext fixed]
    exact constant_coeff _ _ (sub_ne_zero.mpr n)
  have all := product f (conj ∘ f) (i-j)
  rw [show f*(conj ∘ f)=paired f from rfl,van,mul_zero] at all
  rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ h => ?_)] at all
  · rw [sub_right_comm,sub_self,zero_sub] at all
    have nj : coeff (conj ∘ f) (-j) ≠ 0 := (conj_ne _ _).mpr (by rw [neg_neg]; exact (mem _).mp hj)
    exact mul_ne_zero ((mem _).mp hi) nj all
  by_contra b
  exact h (key k ((mem _).mpr (left_ne_zero_of_mul b)) _
    ((mem _).mpr ((conj_ne _ _).mp (right_ne_zero_of_mul b))) (by ring))

end
end Book.PageParity.Wave
