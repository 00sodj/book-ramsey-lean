import BookRamsey
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-! ## PageCharacter -/

/-!
# Two elementary trace formulas

We work over any characteristic-zero field.  If a sum of linear
operators satisfies T² = aT, its trace is a times the rank.  The
second calculation is Schur orthogonality for a representation with
scalar commutant, using the average of the conjugates of a rank-one
operator.
-/

namespace Book.PageParity.Char
open LinearMap Module Finset
noncomputable section
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem trace_scaled (T : Module.End K V) (a : K) (h : T*T=a • T) :
    trace K V T=a*(finrank K T.range : K) := by
  let f := T.rangeRestrict
  let g := T.range.subtype

  have r : f ∘ₗ g = a • (1 : Module.End K T.range) := by
    ext y
    obtain ⟨_,v,rfl⟩ := y
    exact DFunLike.congr_fun h v
  change trace K V (g ∘ₗ f)=_
  rw [trace_comp_comm',r,map_smul,trace_one,smul_eq_mul]

variable [Group G] (ρ : G →* Module.End K V)

def value (g : G) : K := trace K V (ρ g)

def Scalar : Prop :=
  ∀ T : Module.End K V, (∀ g : G, ρ g*T=T*ρ g) → ∃ a : K, T=a • (1 : Module.End K V)

omit [FiniteDimensional K V] in
theorem value_conj (g h : G) : value ρ (g*h*g⁻¹)=value ρ h := by
  rw [value,value,map_mul ρ,map_mul ρ,trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,one_mul]

variable [Fintype G]

private def total (T : Module.End K V) := ∑ g : G, ρ g*T*ρ g⁻¹

private theorem average (schur : Scalar ρ) (T : Module.End K V) :
    (finrank K V : K) • total ρ T =
      ((Fintype.card G:K)*trace K V T) • (1 : Module.End K V) := by
  have comm (h : G) : ρ h*total ρ T=total ρ T*ρ h := by
    unfold total
    rw [mul_sum,sum_mul]
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change _=ρ (h*g)*T*ρ (h*g)⁻¹*ρ h
    rw [mul_assoc (ρ (h*g)*T),← map_mul,mul_inv_rev,mul_assoc g⁻¹,inv_mul_cancel,mul_one,map_mul ρ]
    simp only [mul_assoc]
  obtain ⟨a,ha⟩ := schur _ comm
  have u (g : G) : trace K V (ρ g*T*ρ g⁻¹)=trace K V T := by
    rw [trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,one_mul]
  have e : trace K V (total ρ T)=(Fintype.card G:K)*trace K V T := by
    rw [total,map_sum]
    simp only [u,sum_const,card_univ,nsmul_eq_mul]
  rw [ha,map_smul,trace_one,smul_eq_mul] at e
  rw [ha,smul_smul,mul_comm,e]

theorem orthogonality [CharZero K] [Nontrivial V] (schur : Scalar ρ) :
    (∑ g : G, value ρ g * value ρ g⁻¹)=(Fintype.card G:K) := by
  classical
  let b := Module.finBasis K V
  let e (g : G) (i : Fin (finrank K V)) := b.coord i (ρ g (b i))
  have tr (g : G) : value ρ g=∑ i, e g i := by
    rw [value,trace_eq_matrix_trace K b]
    simp [Matrix.trace,toMatrix_apply,e]
  have c (i j : Fin (finrank K V)) :
      (finrank K V : K) * (∑ g : G, e g i*e g⁻¹ j) =
        if i=j then (Fintype.card G:K) else 0 := by
    have h := congrArg (fun t : Module.End K V => b.coord i (t (b j)))
      (average ρ schur ((b.coord j).smulRight (b i)))
    simp only [total,LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp,
      LinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul,trace_smulRight,
      one_apply_eq_self] at h
    by_cases eq : i=j
    · subst j
      simpa [e,mul_comm] using h
    simpa [e,eq,Ne.symm eq,mul_comm] using h
  have nz : (finrank K V : K) ≠ 0 := by exact_mod_cast (finrank_pos (R := K) (M := V)).ne'
  apply mul_left_cancel₀ nz
  simp_rw [tr,sum_mul,mul_sum]
  rw [sum_comm]
  have q (i : Fin (finrank K V)) :
      (∑ g : G, ∑ j, (finrank K V:K)*(e g i*e g⁻¹ j))=(Fintype.card G:K) := by
    rw [sum_comm]
    have t (j : Fin (finrank K V)) :
        (∑ g : G, (finrank K V:K)*(e g i*e g⁻¹ j)) =
          if i=j then (Fintype.card G:K) else 0 := by rw [← mul_sum,c]
    simp [t]
  simp_rw [q]
  simp

end
end Book.PageParity.Char

/-! ## PagePhase -/

/-!
# Faithful scalar characters of a finite cyclic group
-/
namespace Book.PageParity.Char
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K G : Type} [Field K] [CharZero K] [IsAlgClosed K]

theorem roots (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n K)=n := by
  classical
  have nz : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have nd : (nthRoots n (1:K)).Nodup := by
    unfold nthRoots
    exact nodup_roots (separable_X_pow_sub_C (1:K) nz one_ne_zero)
  rw [Nat.card_congr (rootsOfUnityEquivNthRoots K n),Nat.card_eq_fintype_card]
  change ((nthRoots n (1:K)).attach.dedup).card=n
  rw [Multiset.dedup_eq_self.mpr nd.attach,Multiset.card_attach]
  unfold nthRoots
  rw [IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]

theorem phase (G K : Type) [Group G] [Finite G] [IsCyclic G]
    [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ χ : G →* K, Function.Injective χ := by
  let n := Nat.card G
  let _ : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e : G ≃* rootsOfUnity n K := mulEquivOfCyclicCardEq (roots (K := K) n).symm
  refine ⟨((Units.coeHom K).comp (rootsOfUnity n K).subtype).comp e.toMonoidHom,?_⟩
  exact Units.val_injective.comp (Subtype.val_injective.comp e.injective)

omit [IsAlgClosed K] [CharZero K] in
theorem select [Group G] [Finite G] (χ : G →* K) (h : Function.Injective χ) (g : G) :
    (∑ i ∈ range (Nat.card G), χ g^i)=if g=1 then (Nat.card G:K) else 0 := by
  classical
  by_cases z : g=1
  · simp [z]
  have ne : χ g ≠ 1 := fun e => z (h (e.trans (map_one χ).symm))
  have q := geom_sum_mul (χ g) (Nat.card G)
  rw [← map_pow,show g^Nat.card G=1 from pow_card_eq_one',map_one,sub_self] at q
  exact ((mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr ne)).trans (ite_eq_right z).symm

end
end Book.PageParity.Char

/-! ## PageGenerators -/

/-!
# Integral sums over generators

The sum of a characteristic-zero character over the generators of
a specified subgroup is an integer. This follows by subtraction
from the sum over all elements of the subgroup.
-/

namespace Book.PageParity.Char
open LinearMap Module Finset Subgroup
open scoped Classical
noncomputable section
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G]

def piece (f : G → K) (A : Subgroup G) := ∑ g ∈ univ.filter (fun g => zpowers g=A), f g

omit [Fintype G] in
theorem finite_subgroups [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun A : Subgroup G => (A : Set G)) SetLike.coe_injective

theorem by_parts (f : G → K) (A : Subgroup G) [Fintype (Subgroup G)] :
    (∑ B ∈ univ.filter (fun B : Subgroup G => B ≤ A), piece f B) = ∑ g : A, f g := by
  unfold piece
  refine Eq.trans (sum_fiberwise_eq_sum_filter univ _ zpowers f) ?_
  simp only [mem_filter,mem_univ,true_and,zpowers_le]
  exact sum_subtype _ (fun g => by simp) f

theorem over_all (f : G → K) [Fintype (Subgroup G)] :
    (∑ B : Subgroup G, piece f B) = ∑ g : G, f g := by
  unfold piece
  exact sum_fiberwise _ _ _

variable (ρ : G →* Module.End K V)

theorem integral (A : Subgroup G) : ∃ n : ℤ, piece (value ρ) A=(n:K) := by
  let _ : Finite (Subgroup G) := finite_subgroups
  let _ := Fintype.ofFinite (Subgroup G)
  induction A using WellFoundedLT.induction with
  | ind A ih =>
    let T := ∑ g : A, ρ g.val
    have smul (g : A) : ρ g.val*T=T := by
      unfold T
      rw [mul_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft g)
      exact fun h => (map_mul ρ _ _).symm
    have q : T*T=(Fintype.card A:K) • T := by
      change (∑ g : A, ρ g.val)*T=_
      rw [sum_mul]
      simp only [smul,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
    let F := univ.filter (fun B : Subgroup G => B ≤ A)
    have mem : A ∈ F := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have h (B : Subgroup G) (hb : B ∈ F.erase A) :
        ∃ n : ℤ, piece (value ρ) B=(n:K) := by
      obtain ⟨ne,hb⟩ := mem_erase.mp hb
      exact ih B (lt_of_le_of_ne (mem_filter.mp hb).2 ne)
    obtain ⟨v,hv⟩ : ∃ n : ℤ, (∑ B ∈ F.erase A, piece (value ρ) B)=(n:K) := by
      generalize F.erase A=S at h ⊢
      induction S using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert b S hn rec =>
        obtain ⟨y,hy⟩ := h b (mem_insert_self _ _)
        obtain ⟨z,hz⟩ := rec (fun B hb => h B (mem_insert_of_mem hb))
        exact ⟨y+z,by rw [sum_insert hn,hy,hz,Int.cast_add]⟩
    refine ⟨(Fintype.card A:ℤ)*(finrank K T.range:ℤ)-v,?_⟩
    have eq := by_parts (value ρ) A
    rw [← add_sum_erase F _ mem,hv] at eq
    have e : (∑ g : A, value ρ g.val) = trace K V T := by
      unfold value T
      rw [map_sum]
    rw [e,trace_scaled T _ q] at eq
    push_cast
    exact eq_sub_of_add_eq eq

end
end Book.PageParity.Char

/-! ## PageCyclicEnergy -/

/-!
# A sum of squares over all generators of a cyclic group

The trace on each generator set is integral, including after
twisting by any scalar character. Summing the squares of these
integers proves positivity without an analytic embedding.
-/
namespace Book.PageParity.Char
open LinearMap Module Finset Subgroup
open scoped Classical
noncomputable section
variable {K V G : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G]

omit [CharZero K] in
theorem fourier (χ : G →* K) (h : Function.Injective χ) (f : G → K)
    (A : Finset G) (inv : ∀ x ∈ A, x⁻¹ ∈ A) :
    (∑ i ∈ range (Nat.card G), (∑ g ∈ A, χ g^i * f g)^2) =
    (Nat.card G:K)*∑ g ∈ A, f g*f g⁻¹ := by
  have pair (g t : G) : (∑ i ∈ range (Nat.card G), χ g^i*f g*(χ t^i*f t)) =
      if g⁻¹=t then (Nat.card G:K)*(f g*f t) else 0 := by
    have a (i : ℕ) : χ g^i*f g*(χ t^i*f t)=χ (g*t)^i*(f g*f t) := by
      rw [map_mul,mul_pow]
      ring
    simp_rw [a]
    rw [← sum_mul,select χ h]
    by_cases e : g⁻¹=t
    · simp [← e]
    rw [ite_eq_right (fun a => e (inv_eq_of_mul_eq_one_right a)),ite_eq_right e,zero_mul]
  have each (g : G) (hg : g ∈ A) :
      (∑ i ∈ range (Nat.card G), ∑ t ∈ A, χ g^i*f g*(χ t^i*f t)) =
        (Nat.card G:K)*(f g*f g⁻¹) := by
    rw [sum_comm]
    simp_rw [pair]
    simp [inv g hg]
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl each

def twist (ρ : G →* Module.End K V) (χ : G →* K) (i : ℕ) :
    G →* Module.End K V where
  toFun g := χ g^i • ρ g
  map_one' := by simp
  map_mul' g t := by simp [mul_pow,smul_smul,mul_comm (χ g^i)]

def norm (ρ : G →* Module.End K V) (g : G) := value ρ g*value ρ g⁻¹

variable (ρ : G →* Module.End K V)

theorem generator_positive [IsAlgClosed K] [IsCyclic G] :
    ∃ q : ℚ, 0 ≤ q ∧ piece (norm ρ) ⊤=(q:K) := by
  obtain ⟨χ,h⟩ := phase G K
  let A := univ.filter (fun g : G => zpowers g=⊤)
  have inv (x : G) (hx : x ∈ A) : x⁻¹ ∈ A := by simpa [A] using hx
  have int (i : ℕ) : ∃ n : ℤ, (∑ g ∈ A, χ g^i * value ρ g)=(n:K) := by
    obtain ⟨n,e⟩ := integral (twist ρ χ i) ⊤
    exact ⟨n,by simpa only [A,piece,value,twist,MonoidHom.coe_mk,OneHom.coe_mk,
      map_smul,smul_eq_mul] using e⟩
  choose n en using int
  have z := fourier χ h (value ρ) A inv
  simp_rw [en] at z
  have nz : (Nat.card G:K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨((∑ i ∈ range (Nat.card G), (n i)^2 : ℤ):ℚ)/(Nat.card G:ℚ),
    div_nonneg (Int.cast_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))) (Nat.cast_nonneg _),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_sum,eq_div_iff nz,mul_comm]
  simp only [Int.cast_pow]
  exact z.symm

end
end Book.PageParity.Char

/-! ## PageCyclicBound -/

/-!
# Restricting a character to a cyclic subgroup

The sum of products of opposite character values over a cyclic
subgroup of order p is p times a sum of squared multiplicities.
This dominates p times the degree of the representation.
-/
namespace Book.PageParity.Char
open LinearMap Module Finset Subgroup
open scoped Classical
noncomputable section
variable {K V G : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Fintype G]

omit [CharZero K] [IsAlgClosed K] in
theorem total_trace (ρ : G →* Module.End K V) :
    ∃ n : ℕ, (∑ g, value ρ g)=(Nat.card G:K)*n := by
  let T := ∑ g, ρ g
  have u (g : G) : ρ g*T=T := by
    unfold T
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => (map_mul ρ g h).symm)
  have q : T*T=(Nat.card G:K) • T := by
    change (∑ g, ρ g)*T=_
    rw [sum_mul]
    simp only [u,sum_const,card_univ,Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul]
  exact ⟨_,by simpa only [T,map_sum,value] using trace_scaled T _ q⟩

theorem cyclic_bound [IsCyclic G] (ρ : G →* Module.End K V) :
    ∃ r : ℕ, finrank K V ≤ r ∧ (∑ g, norm ρ g)=(Nat.card G:K)*r := by
  obtain ⟨χ,h⟩ := phase G K
  have m (i : ℕ) : ∃ n : ℕ, (∑ g, χ g^i * value ρ g)=(Nat.card G:K)*n := by
    obtain ⟨y,e⟩ := total_trace (twist ρ χ i)
    exact ⟨y,by simpa only [value,twist,MonoidHom.coe_mk,OneHom.coe_mk,
      map_smul,smul_eq_mul] using e⟩
  choose n en using m
  have nz : (Nat.card G:K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have nt : (∑ i ∈ range (Nat.card G), n i)=finrank K V := by
    apply Nat.cast_injective (R := K)
    apply mul_left_cancel₀ nz
    rw [Nat.cast_sum,mul_sum]
    simp_rw [← en]
    rw [sum_comm]
    simp_rw [← sum_mul,select χ h]
    simp [value,trace_one]
  refine ⟨∑ i ∈ range (Nat.card G), (n i)^2,?_,?_⟩
  · rw [← nt]
    apply sum_le_sum
    intro i _
    exact Nat.le_self_pow (by decide) _
  have z := fourier χ h (value ρ) univ (fun x _ => mem_univ _)
  simp_rw [en,mul_pow] at z
  rw [← mul_sum,pow_two,mul_assoc] at z
  apply mul_left_cancel₀ nz
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  exact z.symm

omit [CharZero K] [IsAlgClosed K] in
theorem piece_subgroup (f : G → K) (A : Subgroup G) :
    piece f A=piece (fun t : A => f t.val) ⊤ := by
  have gen (t : A) : zpowers t=⊤ ↔ zpowers t.val=A := by
    rw [← (Subgroup.map_injective A.subtype_injective).eq_iff]
    rw [MonoidHom.map_zpowers,Subgroup.map_top,range_subtype]
    rfl
  unfold piece
  rw [sum_filter,sum_filter]
  simp_rw [gen]
  let g (t : G) := if zpowers t=A then f t else 0
  have ht : (∑ t, g t) = ∑ t ∈ univ.filter (fun t => t ∈ A), g t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t _ h
    exact ite_eq_right (fun eq => h (mem_filter.mpr ⟨mem_univ _,zpowers_le.mp eq.le⟩))
  exact ht.trans (sum_subtype _ (fun t => by simp) g)

theorem piece_positive (ρ : G →* Module.End K V) (A : Subgroup G) :
    ∃ q : ℚ, 0 ≤ q ∧ piece (norm ρ) A=(q:K) := by
  by_cases h : ∃ g : G, zpowers g=A
  · obtain ⟨g,rfl⟩ := h
    rw [piece_subgroup]
    exact generator_positive (ρ.comp (zpowers g).subtype)
  push Not at h
  exact ⟨0,le_rfl,by simp [piece,h]⟩

end
end Book.PageParity.Char

/-! ## PageDegree -/

/-!
# A character-degree gap for a prime Sylow subgroup

If a representation of degree d has scalar commutant and each
Sylow p-subgroup has order p, Schur orthogonality and cyclic
restriction give p d ≤ d² + |N(P)|. No analytic embedding is
needed, and no character table is used.
-/
namespace Book.PageParity.Char
open LinearMap Module Finset Subgroup
open scoped Classical
noncomputable section
variable {K V G : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G]
    {p : ℕ} [hp : Fact (Nat.Prime p)]

private theorem prime_total [Fintype G] (ρ : G →* Module.End K V) (cp : Nat.card G=p) :
    ∃ r : ℕ, finrank K V ≤ r ∧
      piece (norm ρ) ⊤+(finrank K V:K)^2=(p:K)*r := by
  let _ := isCyclic_of_prime_card cp
  have gens : univ.filter (fun g : G => zpowers g=⊤)=univ.erase 1 := by
    ext g
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    constructor
    · intro h e
      subst g
      have q := (congrArg (fun A : Subgroup G => Nat.card A) h)
      rw [zpowers_eq_bot.mpr rfl] at q
      simp at q
      rw [Nat.card_eq_fintype_card] at cp
      exact hp.out.ne_one (cp.symm.trans q.symm)
    intro ne
    apply top_unique
    intro g' _
    exact mem_powers_iff_mem_zpowers.mp (mem_powers_of_prime_card (g' := g') cp ne)
  obtain ⟨r,hr,q⟩ := cyclic_bound ρ
  refine ⟨r,hr,?_⟩
  rw [piece,gens,← cp,← q,← sum_erase_add _ _ (mem_univ (1 : G))]
  simp only [norm,value,map_one,inv_one,trace_one,pow_two]

theorem degree [Finite G] [Nontrivial V] (ρ : G →* Module.End K V)
    (schur : Scalar ρ) (size : ∀ T : Sylow p G, Nat.card T=p) (P : Sylow p G) :
    p*finrank K V ≤ (finrank K V)^2 + Nat.card (normalizer (P : Set G)) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Sylow p G)
  let _ := Fintype.ofFinite (Subgroup G)
  let F := univ.image (fun T : Sylow p G => (T : Subgroup G))
  choose q pos val using piece_positive ρ
  have z : (∑ A : Subgroup G, q A)=(Nat.card G:ℚ) := by
    apply Rat.cast_injective (α := K)
    rw [Rat.cast_sum,Rat.cast_natCast,Nat.card_eq_fintype_card]
    simp_rw [← val]
    rw [over_all]
    exact orthogonality ρ schur
  let d := finrank K V
  have lo (A : Subgroup G) (ha : A ∈ F) : (p:ℚ)*d-(d:ℚ)^2 ≤ q A := by
    obtain ⟨T,_,rfl⟩ := mem_image.mp ha
    obtain ⟨r,hr,e⟩ := prime_total (ρ.comp (T : Subgroup G).subtype) (size T)
    have t : q (T : Subgroup G)+(d:ℚ)^2=(p:ℚ)*r := by
      apply Rat.cast_injective (α := K)
      rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,Rat.cast_pow,
        Rat.cast_natCast,← val,piece_subgroup]
      exact e
    rw [sub_le_iff_le_add,t]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (Nat.cast_nonneg p)
  have card : F.card=Nat.card (Sylow p G) := by
    rw [Nat.card_eq_fintype_card,show F=univ.image (fun T : Sylow p G => (T : Subgroup G)) from rfl,
      card_image_of_injective _ (fun _ _ h => Sylow.ext h),card_univ]
  have a := (sum_le_sum lo).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun A _ _ => pos A))
  have c : Nat.card G=Nat.card (Sylow p G)*Nat.card (normalizer (P : Set G)) := by
    rw [P.card_eq_index_normalizer,index_mul_card]
  rw [sum_const,nsmul_eq_mul,card,z,c,Nat.cast_mul] at a
  have b := le_of_mul_le_mul_left a
    (show (0:ℚ)<Nat.card (Sylow p G) by exact_mod_cast Nat.card_pos)
  change p*d ≤ d^2+_
  exact_mod_cast (show (p:ℚ)*d ≤ (d:ℚ)^2+Nat.card (normalizer (P : Set G)) by linarith)

theorem gap [Finite G] [Nontrivial V] (ρ : G →* Module.End K V)
    (schur : Scalar ρ) (size : ∀ T : Sylow 71 G, Nat.card T=71) (P : Sylow 71 G)
    (small : Nat.card (normalizer (P : Set G)) ≤ 426) :
    finrank K V ≤ 6 ∨ 65 ≤ finrank K V := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have h := degree ρ schur size P
  by_contra! e
  obtain ⟨a,b⟩ := e
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 7 ≤ finrank K V by omega)
  have y : x ≤ 57 := by omega
  have z := Nat.mul_le_mul_left x y
  rw [hx] at h
  nlinarith

end
end Book.PageParity.Char
