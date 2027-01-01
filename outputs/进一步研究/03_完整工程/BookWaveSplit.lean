import BookRamsey
import BookWaveControl

/-! ## PageNormalizer -/

/-!
# Multipliers of the normalizer
-/
namespace Book.PageParity.Wave
open Subgroup
attribute [local instance] prime71
variable {G : Type} [Group G] {P : Subgroup G}

theorem Wheel.pow (W : Wheel P) (t : Z) (n : ℕ) : W.r t^n=W.r (n*t) := by
  induction n with
  | zero => simp [identity W.r W.add]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,W.add]

theorem Wheel.conjugate (W : Wheel P) {g : G} (hg : g ∈ normalizer (P : Set G)) :
    ∃ q : Z, q ≠ 0 ∧ ∀ t, g*W.r t*g⁻¹=W.r (q*t) := by
  have h1 : W.r 1 ∈ P := (W.ran _).mpr ⟨1,rfl⟩
  obtain ⟨q,hq⟩ := (W.ran _).mp ((hg _).mp h1)
  refine ⟨q,?_,fun t => ?_⟩
  · intro e
    rw [e,identity W.r W.add,eq_comm,mul_inv_eq_one] at hq
    exact one_ne_zero (W.inj ((mul_left_cancel (hq.trans (mul_one g).symm)).trans
      (identity W.r W.add).symm))
  have e := congrArg (fun v => v^t.val) hq
  simp only [conj_pow,W.pow,ZMod.natCast_zmod_val,mul_one] at e
  exact e.symm.trans (congrArg W.r (mul_comm _ _))

theorem power_conjugate {r : Z → G} {g : G} {q : Z} (h : ∀ t, g*r t*g⁻¹=r (q*t))
    (n : ℕ) (t : Z) : g^n*r t*(g^n)⁻¹=r (q^n*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_inv_rev,← mul_assoc,mul_assoc (g * g^n),mul_assoc g,
      ← mul_assoc (g^n),ih,h,mul_assoc]

variable [Finite G]

theorem normal_size (cp : Nat.card P=71) :
    ∃ k : ℕ, k ∣ 70 ∧ Nat.card (normalizer (P : Set G))=k*Nat.card (centralizer (P : Set G)) := by
  let _ := isCyclic_of_prime_card cp
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  refine ⟨C.relIndex N,?_,?_⟩
  · have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker,← index,← relIndex,IsCyclic.card_mulAut,cp,
      Nat.totient_prime prime71.out] at key
    exact key
  have h := relIndex_mul_card (H:=C) (K:=N)
  rw [inf_eq_left.mpr (show C ≤ N from centralizer_le_normalizer _)] at h
  exact h.symm

theorem inversion (W : Wheel P)
    (prod : Nat.card (normalizer (P : Set G))=2*Nat.card (centralizer (P : Set G))) :
    mult W.r (-1) := by
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  have i : (C.subgroupOf N).index=2 := by
    have h := relIndex_mul_card (H:=C) (K:=N)
    rw [inf_eq_left.mpr (show C ≤ N from centralizer_le_normalizer _),prod] at h
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
  obtain ⟨g,hg⟩ : ∃ g : N, g ∉ C.subgroupOf N := by
    by_contra! h
    have t : C.subgroupOf N=⊤ := top_unique (fun x _ => h x)
    rw [t,index_top] at i
    omega
  obtain ⟨q,_,a⟩ := W.conjugate g.property
  have ne : q ≠ 1 := by
    intro e
    apply hg
    apply mem_centralizer_iff.mpr
    intro s hs
    obtain ⟨t,rfl⟩ := (W.ran _).mp hs
    simpa only [e,one_mul,Subgroup.subtype_apply] using (mul_inv_eq_iff_eq_mul.mp (a t)).symm
  have sq : g.val^2 ∈ C := sq_mem_of_index_two i g
  have b := power_conjugate a 2 1
  rw [mul_one,← mem_centralizer_iff.mp sq _ ((W.ran _).mpr ⟨1,rfl⟩),mul_inv_cancel_right] at b
  have z := (sq_eq_one_iff.mp (W.inj b.symm)).resolve_left ne
  exact ⟨g.val,by rw [← z]; exact a⟩

end Book.PageParity.Wave

/-! ## PageMultiplier -/

/-!
# Small normalizers or a multiplier of order five or seven
-/
namespace Book.PageParity.Wave
open Subgroup MulAction
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X] [Finite G]

structure Rotation (r : Z → G) (p : ℕ) where
  q : Z
  g : G
  nz : q ≠ 0
  ne : q ≠ 1
  power : q^p=1
  order : g^p=1
  rel : ∀ t, g*r t*g⁻¹=r (q*t)

theorem rotation {p : ℕ} [Fact (Nat.Prime p)] {P : Subgroup G} (W : Wheel P)
    (h : p ∣ Nat.card (normalizer (P : Set G))) (n : ¬p ∣ Nat.card (centralizer (P : Set G))) :
    Nonempty (Rotation W.r p) := by
  obtain ⟨g,og⟩ := exists_prime_orderOf_dvd_card' p h
  have og' : orderOf g.val=p := by simpa using og
  obtain ⟨q,nq,a⟩ := W.conjugate g.property
  have z : g.val^p=1 := by rw [← og',pow_orderOf_eq_one]
  refine ⟨⟨q,g.val,nq,?_,?_,z,a⟩⟩
  · intro e
    apply n
    have m : g.val ∈ centralizer (P : Set G) := by
      apply mem_centralizer_iff.mpr
      intro s hs
      obtain ⟨t,rfl⟩ := (W.ran _).mp hs
      simpa only [e,one_mul] using (mul_inv_eq_iff_eq_mul.mp (a t)).symm
    rw [← og']
    simpa using orderOf_dvd_natCard (⟨g.val,m⟩ : centralizer (P : Set G))
  have b := power_conjugate a p 1
  rw [z,one_mul,inv_one,mul_one,mul_one] at b
  exact W.inj b.symm

private theorem divisor (k : ℕ) (h : k ∣ 70) :
    k ≤ 2 ∨ 5 ∣ k ∨ 7 ∣ k := by
  by_cases a : 5 ∣ k
  · exact Or.inr (Or.inl a)
  by_cases b : 7 ∣ k
  · exact Or.inr (Or.inr b)
  have u := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr a).symm
  have v := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr b).symm
  exact Or.inl (Nat.le_of_dvd (by decide : 0 < 2) (v.dvd_of_dvd_mul_left
    (u.dvd_of_dvd_mul_left (show k ∣ 5*(7*2) from h))))

theorem normal_options (P : Sylow 71 G) (W : Wheel (P : Subgroup G)) (cp : Nat.card P=71)
    (cent : Nat.card (centralizer (P : Set G)) ≤ 213) :
    SmallNormalizer P W.r ∨ Nonempty (Rotation W.r 5) ∨ Nonempty (Rotation W.r 7) := by
  let _ := isCyclic_of_prime_card cp
  have cd := card_dvd_of_le (P : Subgroup G).le_centralizer
  rw [cp] at cd
  change Nat.card (centralizer ((P : Subgroup G) : Set G)) ≤ 213 at cent
  have pos := Nat.card_pos (α := centralizer ((P : Subgroup G) : Set G))
  obtain ⟨k,hk,e⟩ := normal_size (P := (P : Subgroup G)) cp
  rcases divisor k hk with a|a|a
  · left
    refine ⟨?_,fun b => Or.inl (inversion W ?_)⟩
    · change Nat.card (normalizer ((P : Subgroup G) : Set G)) ≤ 426
      rw [e]
      exact Nat.mul_le_mul a cent
    have ne : k=2 := by
      by_contra n
      have le := Nat.mul_le_mul (show k ≤ 1 by omega) cent
      change 330 ≤ Nat.card (normalizer ((P : Subgroup G) : Set G)) at b
      rw [e] at b
      omega
    rwa [ne] at e
  · have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact Or.inr (Or.inl (rotation W (by rw [e]; exact dvd_mul_of_dvd_left a _) (by omega)))
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Or.inr (Or.inr (rotation W (by rw [e]; exact dvd_mul_of_dvd_left a _) (by omega)))

end Book.PageParity.Wave

/-! ## PageDichotomy -/

/-!
# A dichotomy for a transitive counterexample at 284 vertices
-/
namespace Book.PageParity.Wave
open MulAction Module
open Book.PageParity.Char (Closure)
attribute [local instance] prime71
variable {G X : Type} [Group G] [MulAction G X]

structure Dilates (F : Fin 4 × Z ≃ X) (p : ℕ) (G : Type) [Group G] [MulAction G X] where
  q : Z
  g : G
  nz : q ≠ 0
  ne : q ≠ 1
  power : q^p=1
  act : ∀ i t, g • F (i,t)=F (i,q*t)

theorem reframe {p : ℕ} (prime : p.Prime) (nd : ¬p ∣ 24)
    {r : Z → G} (F : Frame r X) (R : Rotation r p) :
    ∃ D : Frame r X, Nonempty (Dilates D.e p G) := by
  obtain ⟨h,b,a⟩ := affine F R.nz R.rel
  have A (n : ℕ) (i : Fin 4) : ∃ t, R.g^n • F.e (i,0)=F.e ((h^n) i,t) := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨R.q*t+b ((h^n) i),?_⟩
      rw [pow_succ',mul_smul,ht,a,pow_succ',Equiv.Perm.mul_apply]
  have e : h^p=1 := by
    apply Equiv.ext
    intro i
    obtain ⟨t,ht⟩ := A p i
    rw [R.order,one_smul] at ht
    exact congrArg Prod.fst (F.e.injective ht.symm)
  have div : orderOf h ∣ 24 := by
    have d := orderOf_dvd_natCard h
    rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin] at d
    exact d
  have one := orderOf_eq_one_iff.mp
    ((prime.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr e)).resolve_right
      (fun e => nd (e ▸ div)))
  let x (i : Fin 4) := b i/(1-R.q)
  have f (i : Fin 4) : R.q*x i+b i=x i := by
    have z : (1-R.q)*x i=b i := mul_div_cancel₀ _ (sub_ne_zero.mpr R.ne.symm)
    rw [sub_mul,one_mul] at z
    rw [← z,add_sub_cancel]
  let u : Equiv.Perm (Fin 4 × Z) := Equiv.prodCongrRight (fun i => Equiv.addRight (x i))
  have shift (t : Z) (i : Fin 4) (v : Z) :
      r t • (u.trans F.e) (i,v)=(u.trans F.e) (i,t+v) := by
    change r t • F.e (i,v+x i)=F.e (i,t+v+x i)
    rw [F.shift,add_assoc]
  refine ⟨⟨u.trans F.e,shift⟩,⟨⟨R.q,R.g,R.nz,R.ne,R.power,fun i t => ?_⟩⟩⟩
  change R.g • F.e (i,t+x i)=F.e (i,R.q*t+x i)
  rw [a,one,Equiv.Perm.one_apply,mul_add,add_assoc,f]

variable [Fintype X]

def Large (G X : Type) [Group G] [MulAction G X] [Fintype X] :=
  ∀ U : Submodule Closure (Space X), Stable (G := G) U → U ≠ ⊥ →
    (∀ f ∈ U, (∀ x y, f x=f y) → f=0) → 65 ≤ finrank Closure U

variable [Finite G] [FaithfulSMul G X] [IsPretransitive G X] [IsSimpleGroup G]
variable {c : X → X → Bool}

theorem dichotomy (sz : Fintype.card X=284) (hs : ∀ i j, c i j=c j i)
    (red : ¬ Contains c false 70) (blue : ¬ Contains c true 72)
    (inv : Preserves G c) (na : ¬IsMulCommutative G) :
    ∃ (r : Z → G) (F : Frame r X), Control r X ∧
      (Large G X ∨ Nonempty (Dilates F.e 5 G) ∨ Nonempty (Dilates F.e 7 G)) := by
  classical
  let S : Sylow 71 G := Classical.arbitrary _
  have size := (necessary_284 sz hs red blue inv).1
  have cp := size S
  obtain ⟨W⟩ := wheel (S : Subgroup G) cp
  obtain ⟨F⟩ := frame sz _ W (Small.prime_orbit sz hs red blue inv _ cp)
  have ctrl := control na W F
  have small := central_size sz hs red blue inv na S cp W F
  refine ⟨W.r,?_⟩
  rcases normal_options S W cp small with a|b|b
  · exact ⟨F,ctrl,Or.inl (dimension S W.r size a ctrl)⟩
  · obtain ⟨D,d⟩ := reframe (by decide) (by decide) F b.some
    exact ⟨D,ctrl,Or.inr (Or.inl d)⟩
  obtain ⟨D,d⟩ := reframe (by decide) (by decide) F b.some
  exact ⟨D,ctrl,Or.inr (Or.inr d)⟩

end Book.PageParity.Wave
