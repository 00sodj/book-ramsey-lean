import BookRamsey
import BookWaveSplit
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.Finite.Basic

/-! ## PageFew -/

/-!
# A restriction on eigenvalues of every integral invariant matrix
-/
namespace Book.PageParity.Wave
open Module Module.End Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

def operator (M : X → X → ℤ) : Module.End Closure (Space X) where
  toFun f x := ∑ y, (M x y : Closure)*f y
  map_add' := by
    intro f h
    funext x
    simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro a f
    funext x
    simp [mul_sum,mul_left_comm]

def Symmetry (G : Type) [Group G] [MulAction G X] (M : X → X → ℤ) :=
  ∀ (g : G) (x y : X), M (g • x) (g • y)=M x y

variable {M : X → X → ℤ} {s : ℤ}

theorem mem_operator {f : Space X} {a : Closure} :
    f ∈ (operator M).eigenspace a ↔ ∀ x, (∑ y, (M x y : Closure)*f y)=a*f x := by
  rw [mem_eigenspace_iff,funext_iff]
  rfl

theorem Symmetry.stable (h : Symmetry G M) (a : Closure) :
    Stable (G := G) ((operator M).eigenspace a) := by
  intro g f e
  rw [mem_operator] at e ⊢
  intro x
  unfold translate
  rw [← e]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i => by
    change _=(M (g • x) (g • i) : Closure)*f (g • i)
    rw [h])

theorem constants (rowM : ∀ x, row M x=s) {a : Closure} (ne : a ≠ s)
    (f : Space X) (hf : f ∈ (operator M).eigenspace a)
    (k : ∀ x y, f x=f y) : f=0 := by
  funext x
  have e := mem_operator.mp hf x
  simp_rw [fun y => k y x] at e
  rw [← sum_mul,← Int.cast_sum,show (∑ y,M x y)=s from rowM x] at e
  exact (mul_eq_zero.mp (show (a-s)*f x=0 by rw [sub_mul,e,sub_self])).resolve_left
    (sub_ne_zero.mpr ne)

theorem lower_sum {V : Type} [AddCommGroup V] [Module Closure V]
    [FiniteDimensional Closure V] (T : Module.End Closure V) (B : Finset Closure)
    (bound : ∀ x ∈ B, 65 ≤ finrank Closure (T.eigenspace x)) :
    65*B.card ≤ finrank Closure (⨆ x ∈ B, T.eigenspace x : Submodule Closure V) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    have d := T.eigenspaces_iSupIndep.disjoint_biSup (show a ∉ (B : Set Closure) from ha)
    have e := Submodule.finrank_sup_add_finrank_inf_eq
      (K := Closure) (V := V) (s := T.eigenspace a)
      (t := ⨆ x ∈ (B : Set Closure), T.eigenspace x)
    rw [d.eq_bot,finrank_bot,add_zero] at e
    have b := bound a (mem_insert_self _ _)
    have u := ih (fun x hx => bound _ (mem_insert_of_mem hx))
    rw [card_insert_of_notMem ha]
    rw [Finset.iSup_insert]
    change 65*(B.card+1) ≤ finrank Closure (T.eigenspace a ⊔ ⨆ x ∈ (B : Set Closure), T.eigenspace x : Submodule Closure V)
    rw [e]
    change 65*B.card ≤ finrank Closure (⨆ x ∈ (B : Set Closure), T.eigenspace x : Submodule Closure V) at u
    omega

theorem eigen_count (sz : Fintype.card X=284) (h : Symmetry G M)
    (rowM : ∀ x, row M x=s) (large : Large G X)
    (B : Finset Closure) (b : ∀ x ∈ B, (operator M).HasEigenvalue x ∧ x ≠ s) :
    B.card ≤ 4 := by
  have c := lower_sum (operator M) B (fun x hx =>
    large _ (h.stable x) (b _ hx).1 (constants rowM (b _ hx).2))
  have k := c.trans (Submodule.finrank_le _)
  rw [show finrank Closure (Space X)=284 by simp [Space,sz]] at k
  omega

end
end Book.PageParity.Wave

/-! ## PageField -/

/-!
# Field maps fixing the whole spectrum
-/
namespace Book.PageParity.Wave
open Module Module.End Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X] [Fintype X]

theorem conjugate_eigenvalue (M : X → X → ℤ) (σ : Closure →ₐ[ℚ] Closure)
    {a : Closure} (v : (operator M).HasEigenvalue a) : (operator M).HasEigenvalue (σ a) := by
  obtain ⟨f,h,n⟩ := v.exists_hasEigenvector
  apply hasEigenvalue_of_hasEigenvector (x := σ ∘ f)
  constructor
  · apply mem_operator.mpr
    intro x
    simpa only [Function.comp_apply,map_sum,map_mul,map_intCast] using
      congrArg σ (mem_operator.mp h x)
  intro e
  apply n
  funext x
  apply σ.injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun e x

variable {M : X → X → ℤ} {s : ℤ}

theorem fixed_power (sz : Fintype.card X=284) (h : Symmetry G M)
    (rowM : ∀ x, row M x=s) (large : Large G X)
    (σ : Closure →ₐ[ℚ] Closure) (a : Closure) (v : (operator M).HasEigenvalue a) :
    (σ^24) a=a := by
  by_cases e : a=s
  · rw [e,map_intCast]
  let T := operator M
  let B := T.charpoly.roots.toFinset.erase (s : Closure)
  have mem (x : Closure) : x ∈ B ↔ T.HasEigenvalue x ∧ x ≠ s := by
    rw [hasEigenvalue_iff_isRoot_charpoly]
    simp only [B,mem_erase,Multiset.mem_toFinset,Polynomial.mem_roots (T.charpoly_monic.ne_zero),
      and_comm]
  have k := eigen_count sz h rowM large B (fun x => (mem x).mp)
  let f (x : B) : B := ⟨σ x,(mem _).mpr
    ⟨conjugate_eigenvalue _ _ ((mem _).mp x.property).1,fun q =>
      ((mem _).mp x.property).2 (σ.injective (q.trans (map_intCast σ s).symm))⟩⟩
  have fi : Function.Injective f := fun _ _ eq => Subtype.ext (σ.injective (congrArg Subtype.val eq))
  let p : Equiv.Perm B := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩)
  have d : Nat.card (Equiv.Perm B) ∣ 24 := by
    rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Nat.factorial_dvd_factorial k
  have o : p^24=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard p).trans d)
  let x : B := ⟨a,(mem _).mpr ⟨v,e⟩⟩
  have r (n : ℕ) : (σ^n) a=((p^n) x).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',AlgHom.mul_apply,ih,pow_succ',Equiv.Perm.mul_apply]
      rfl
  rw [r,o]
  rfl

theorem fixed_twist (sz : Fintype.card X=284) (h : Symmetry G M)
    (rowM : ∀ x, row M x=s) (large : Large G X)
    (t : Z) (nt : t ≠ 0) :
    ∃ (σ : Closure →ₐ[ℚ] Closure) (u : Z), (u=t ∨ u= -t) ∧
      (∀ v, σ (χ v)=χ (u*v)) ∧ ∀ a, (operator M).HasEigenvalue a → σ a=a := by
  obtain ⟨τ,e⟩ := twist (t^54) (pow_ne_zero _ nt)
  refine ⟨τ^24,(t^54)^24,?_,?_,fixed_power sz h rowM large τ⟩
  · have p : t^70=1 := ZMod.pow_card_sub_one_eq_one nt
    have b : ((t^54)^24)^2=t^2 := by
      rw [← pow_mul,← pow_mul,show 54*24*2=70*37+2 by decide,pow_add,pow_mul,p,one_pow,one_mul]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp b
  intro v
  have w (n : ℕ) : (τ^n) (χ v)=χ ((t^54)^n*v) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,AlgHom.one_apply,one_mul]
    | succ n ih => rw [pow_succ',AlgHom.mul_apply,ih,e,pow_succ' (t^54) n,mul_assoc]
  exact w 24

end
end Book.PageParity.Wave

/-! ## PageSlice -/

/-!
# Four by four matrices at the successive frequencies
-/
namespace Book.PageParity.Wave
open Module Module.End Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
abbrev I := Fin 4
abbrev Four (K : Type) := Matrix I I K
variable {G X : Type} [Group G] [MulAction G X]
    {r : Z → G} (F : Frame r X) (M : X → X → ℤ)

def base (j : I) := F.e (j,0)

def block (j k : I) := ∑ t : Z, M (base F j) (F.e (k,t))

def slice (i : Z) : Four Closure := Matrix.of fun j k =>
  ∑ t : Z, χ (i*t) * (M (base F j) (F.e (k,t)) : Closure)

theorem slice_apply (i : Z) (j k : I) :
    slice F M i j k=∑ t : Z, χ (i*t)*(M (base F j) (F.e (k,t)) : Closure) := rfl

theorem slice_zero (j k : I) : slice F M 0 j k=(block F M j k : Closure) := by
  simp [slice_apply,block,zero]

def expand (i : Z) (v : Space I) (x : X) : Closure :=
  χ (i*(F.e.symm x).2)*v (F.e.symm x).1

theorem expand_apply (i : Z) (v : Space I) (j : I) (t : Z) :
    expand F i v (F.e (j,t))=χ (i*t)*v j := by simp [expand]

theorem expand_base (i : Z) (v : Space I) (j : I) : expand F i v (base F j)=v j := by
  rw [base,expand_apply,mul_zero,zero,one_mul]

theorem expand_ne_zero (i : Z) (v : Space I) : expand F i v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro h z
    apply h
    funext x
    simp [expand,z]
  intro h z
  apply h
  funext j
  rw [← expand_base F i v j,z,Pi.zero_apply,Pi.zero_apply]

variable [Fintype X]

theorem expand_operator (sym : Symmetry G M) (i : Z) (v : Space I)
    (j : I) (t : Z) : operator M (expand F i v) (F.e (j,t))=
      χ (i*t)*((slice F M i).toLin' v) j := by
  let E := F.e.trans (MulAction.toPerm (r t))
  change (∑ x, (M (F.e (j,t)) x : Closure)*expand F i v x)=_
  rw [← Equiv.sum_comp E (fun x => (M (F.e (j,t)) x : Closure)*expand F i v x),
    Fintype.sum_prod_type,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [slice_apply,sum_mul,mul_sum]
  apply sum_congr rfl
  intro u _
  have m : M (F.e (j,t)) (E (k,u))=M (base F j) (F.e (k,u)) := by
    have h := sym (r t) (F.e (j,0)) (F.e (k,u))
    rw [F.shift,add_zero] at h
    exact h
  rw [m,show E (k,u)=F.e (k,t+u) from F.shift t k u,expand_apply,mul_add,add]
  ring

theorem expand_eigen (sym : Symmetry G M) (i : Z) (v : Space I) (a : Closure) :
    expand F i v ∈ (operator M).eigenspace a ↔
      v ∈ eigenspace (slice F M i).toLin' a := by
  rw [mem_eigenspace_iff,mem_eigenspace_iff]
  constructor
  · intro h
    funext j
    have e := congrFun h (F.e (j,0))
    rwa [expand_operator F M sym,Pi.smul_apply,expand_apply,mul_zero,zero,one_mul,one_mul] at e
  intro h
  funext x
  obtain ⟨⟨j,t⟩,rfl⟩ := F.e.surjective x
  rw [expand_operator F M sym,h,Pi.smul_apply,Pi.smul_apply,expand_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm]

theorem root_iff (B : Four Closure) (a : Closure) :
    a ∈ B.charpoly.roots ↔ HasEigenvalue B.toLin' a := by
  rw [Polynomial.mem_roots B.charpoly_monic.ne_zero,hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin']

theorem expand_root (sym : Symmetry G M) (i : Z) (a : Closure)
    (m : a ∈ (slice F M i).charpoly.roots) : (operator M).HasEigenvalue a := by
  obtain ⟨v,h,n⟩ := ((root_iff _ _).mp m).exists_hasEigenvector
  exact hasEigenvalue_of_hasEigenvector
    ⟨(expand_eigen F M sym i v a).mpr h,(expand_ne_zero F i v).mpr n⟩

theorem contract_root (sym : Symmetry G M) (i : Z) (a : Closure)
    (f : Space X) (e : Eigen r i f) (h : f ∈ (operator M).eigenspace a) (n : f ≠ 0) :
    a ∈ (slice F M (-i)).charpoly.roots := by
  let v (j : I) := f (base F j)
  have eq : expand F (-i) v=f := by
    funext x
    obtain ⟨⟨j,t⟩,rfl⟩ := F.e.surjective x
    have b := e t (F.e (j,0))
    rw [F.shift,add_zero] at b
    rw [expand_apply,neg_mul,← mul_neg,b]
    rfl
  apply (root_iff _ _).mpr
  apply hasEigenvalue_of_hasEigenvector (x := v)
  rw [← eq] at h n
  exact ⟨(expand_eigen F M sym (-i) v a).mp h,(expand_ne_zero F (-i) v).mp n⟩

end
end Book.PageParity.Wave

/-! ## PageOrbitRoots -/

/-!
# The root multisets are equal at all nonzero frequencies
-/
namespace Book.PageParity.Wave
open Module Module.End Finset
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [MulAction G X]
    {r : Z → G} (F : Frame r X) {M : X → X → ℤ} {s : ℤ}

theorem across (h : Symmetry G M) (i j : I) (t : Z) :
    M (base F i) (F.e (j,t))=M (F.e (i,-t)) (base F j) := by
  have q := h (r (-t)) (F.e (i,0)) (F.e (j,t))
  rw [F.shift,F.shift,add_zero,neg_add_cancel] at q
  exact q.symm

theorem opposite (h : Symmetry G M) (sym : ∀ x y, M x y=M y x) (t : Z) :
    slice F M (-t)=(slice F M t).transpose := by
  ext i j
  rw [Matrix.transpose_apply,slice_apply,slice_apply]
  apply Fintype.sum_equiv (Equiv.neg Z)
  intro u
  rw [across F h i j,sym,neg_mul,← mul_neg]
  rfl

variable [Fintype X]

theorem common (sz : Fintype.card X=284) (h : Symmetry G M)
    (rowM : ∀ x, row M x=s) (sym : ∀ x y, M x y=M y x)
    (large : Large G X) (t : Z) (nt : t ≠ 0) :
    (slice F M t).charpoly.roots=(slice F M 1).charpoly.roots := by
  obtain ⟨σ,u,e,turn,fix⟩ := fixed_twist sz h rowM large t nt
  let A := slice F M 1
  let τ := σ.toRingHom
  have eq : slice F M u=A.map τ := by
    ext j k
    change slice F M u j k=σ (slice F M 1 j k)
    simp only [slice_apply,map_sum,map_mul,map_intCast,turn,one_mul]
  have same : (slice F M u).charpoly=(slice F M t).charpoly := by
    rcases e with rfl|rfl
    · rfl
    rw [opposite F h sym,Matrix.charpoly_transpose]
  rw [← same,eq,Matrix.charpoly_map,
    (IsAlgClosed.splits A.charpoly).roots_map_of_injective (show Function.Injective τ from σ.injective)]
  exact (Multiset.map_congr rfl (fun x hx => show τ x=id x from
    fix x (expand_root F M h 1 x hx))).trans (Multiset.map_id _)

theorem reaches_one (sz : Fintype.card X=284) (h : Symmetry G M)
    (rowM : ∀ x, row M x=s) (sym : ∀ x y, M x y=M y x)
    (large : Large G X) (ctrl : Control r X)
    (a : Closure) (f : Space X) (hf : f ∈ (operator M).eigenspace a)
    (ne : ¬ ∀ x y, f x=f y) : a ∈ (slice F M 1).charpoly.roots := by
  by_contra out
  apply ne
  apply ctrl.constant
  intro g t
  let v := translate g f
  have z (i : Z) (ni : i ≠ 0) : part r i v=0 := by
    by_contra e
    have p := contract_root F M h i a _ (part_eigen r ctrl.add i v)
      (part_mem r _ (h.stable a) i (h.stable a g f hf)) e
    rw [common F sz h rowM sym large _ (neg_ne_zero.mpr ni)] at p
    exact out p
  refine ⟨1,fun x => ?_⟩
  have e := eigen_of_unique r ctrl.add v 0 z t x
  rw [zero_mul,zero] at e
  exact e

theorem reaches_all (sz : Fintype.card X=284) (h : Symmetry G M)
    (rowM : ∀ x, row M x=s) (sym : ∀ x y, M x y=M y x)
    (large : Large G X) (ctrl : Control r X)
    (a : Closure) (ha : a ∈ (slice F M 0).charpoly.roots) (ne : a ≠ s) :
    a ∈ (slice F M 1).charpoly.roots := by
  have w := expand_root F M h 0 a ha
  obtain ⟨f,hf,nf⟩ := w.exists_hasEigenvector
  exact reaches_one F sz h rowM sym large ctrl a f hf
    (fun k => nf (constants rowM ne _ hf k))

end
end Book.PageParity.Wave
