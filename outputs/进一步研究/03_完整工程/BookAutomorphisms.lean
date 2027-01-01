import BookRamsey
import BookTransitive
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.FieldTheory.Finite.Basic

/-! ## ConfPrimeMotion -/

/-!
# Large prime-order automorphisms of conference graphs

If a p-cycle is present and there are f fixed vertices, the matching entries
of one moved column on the f vertices give the inequality p f ≤ v.
In particular, when p divides v and v < p² the action has no fixed points.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {X : Type} {S : X → X → ℤ} {g : Perm X} {p r : ℕ}

section Action
variable [hp : Fact p.Prime]

def move (g : Perm X) (i : ZMod p) (x : X) := (g ^ i.val) x

theorem move_add (o : orderOf g = p) (a b : ZMod p) (x : X) :
    move g (a+b) x = move g a (move g b x) := by
  unfold move
  have h := pow_mod_orderOf g (a.val+b.val)
  rw [o] at h
  rw [ZMod.val_add,h,pow_add,Perm.mul_apply]

theorem move_zero (g : Perm X) (x : X) : move g (0:ZMod p) x = x := by
  simp [move]

theorem move_injective (o : orderOf g = p) {x : X} (m : g x ≠ x) :
    Function.Injective (fun t : ZMod p => move g t x) := by
  intro i j e
  have k : move g (i-j) x = x := by
    rw [sub_eq_add_neg,add_comm,move_add o]
    change move g i x = move g j x at e
    rw [e,← move_add o,neg_add_cancel,move_zero]
  have loop (n : ℕ) : move g (n • (i-j)) x = x := by
    induction n with
    | zero => rw [zero_smul,move_zero]
    | succ n ih => rw [succ_nsmul,move_add o,k,ih]
  by_contra bad
  have h := loop (i-j)⁻¹.val
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,inv_mul_cancel₀ (sub_ne_zero.mpr bad),
    move,ZMod.val_one,pow_one] at h
  exact m h

omit hp in
theorem move_fixed {x : X} (m : g x = x) (i : ZMod p) : move g i x = x := by
  have h (n : ℕ) : (g ^ n) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Perm.mul_apply,m,ih]
  exact h _

theorem coordinates [Fintype X] (o : orderOf g = p) (m : ∀ x, g x ≠ x)
    (size : Fintype.card X = r*p) :
    ∃ e : Fin r × ZMod p ≃ X, ∀ i t d, e (i,d+t) = move g d (e (i,t)) := by
  classical
  let path (x : X) := Set.range (fun t : ZMod p => move g t x)
  let I := Set.range path
  let _ : Fintype I := Fintype.ofFinite I
  let base (i : I) : X := i.property.choose
  have base_ok (i : I) : path (base i) = i.val := i.property.choose_spec
  have step (i : I) (t : ZMod p) : path (move g t (base i)) = i.val := by
    rw [← base_ok i]
    apply Set.ext
    intro y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u+t,move_add o _ _ _⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u-t,by dsimp only; rw [← move_add o,sub_add_cancel]⟩
  let f (a : I × ZMod p) := move g a.2 (base a.1)
  have inj : Function.Injective f := by
    rintro ⟨i,t⟩ ⟨j,u⟩ e
    change move g t (base i) = move g u (base j) at e
    have a : i=j := Subtype.ext (by rw [← step i t,e,step])
    subst j
    exact Prod.ext rfl (move_injective o (m _) e)
  have sur : Function.Surjective f := by
    intro x
    let i : I := ⟨path x,x,rfl⟩
    have h : x ∈ path (base i) := by
      rw [base_ok]
      exact ⟨0,move_zero g x⟩
    obtain ⟨u,a⟩ := h
    exact ⟨(i,u),a⟩
  let b := Equiv.ofBijective f ⟨inj,sur⟩
  have card := Fintype.card_congr b
  rw [Fintype.card_prod,ZMod.card,size] at card
  let h := (Fintype.equivFinOfCardEq (Nat.eq_of_mul_eq_mul_right hp.out.pos card)).symm
  refine ⟨(Equiv.prodCongr h (Equiv.refl _)).trans b,?_⟩
  intro i t d
  exact move_add o d t (base (h i))

end Action

variable [Fintype X]

private theorem energy (s : Conference S) (F : Finset X) (u : X → ℤ) :
    ∑ j, (∑ i ∈ F, u i * S i j)^2 =
      (Fintype.card X : ℤ) * (∑ i ∈ F, u i ^ 2) - (∑ i ∈ F, u i)^2 := by
  classical
  have eq (i k : X) : dot S i k = (if k=i then (Fintype.card X : ℤ) else 0) - 1 := by
    by_cases h : i=k
    · subst k
      rw [square_diag s.valid s.diag,ite_eq_left rfl]
    rw [s.corr _ _ h,ite_eq_right (Ne.symm h)]
    rfl
  calc
    _ = ∑ i ∈ F, ∑ k ∈ F, u i * u k * dot S i k := by
      simp only [pow_two,dot,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [pow_two,sum_mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp only [eq,mul_sub,mul_one,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',hi,
        ↓reduceIte]
      ring

variable [hp : Fact p.Prime]

theorem fixed_bound (s : Conference S) (a : preserves S g) (o : orderOf g = p)
    {x : X} (m : g x ≠ x) (F : Finset X) (hf : ∀ i ∈ F, g i = i) :
    p * F.card ≤ Fintype.card X := by
  classical
  let u (i : X) := S i x
  have sq (i : X) (h : i ∈ F) : (u i)^2 = 1 := by
    have ne : i ≠ x := by rintro rfl; exact m (hf _ h)
    rcases s.valid.2 i x ne with w | w <;> norm_num [u,w]
  have ss : (∑ i ∈ F, (u i)^2) = (F.card : ℤ) := by
    rw [sum_congr rfl sq]
    simp
  let norm (j : X) := (∑ i ∈ F, u i * S i j)^2
  have value (t : ZMod p) : norm (move g t x) = (F.card : ℤ)^2 := by
    unfold norm
    congr 1
    rw [← ss]
    refine sum_congr rfl fun i hi => ?_
    have e : S i (move g t x) = S i x := by
      simpa only [move_fixed (hf i hi)] using
        (show S (move g t i) (move g t x) = S i x from a.pow t.val i x)
    rw [e,pow_two]
  have bound : (p:ℤ) * (F.card:ℤ)^2 ≤ (Fintype.card X:ℤ) * F.card := by
    calc
      _ = ∑ t : ZMod p, norm (move g t x) := by simp [value,ZMod.card]
      _ = ∑ j ∈ univ.image (fun t : ZMod p => move g t x), norm j :=
        (sum_image (move_injective o m).injOn).symm
      _ ≤ ∑ j, norm j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by
        unfold norm
        rw [energy s,ss]
        exact sub_le_self _ (sq_nonneg _)
  by_cases d : F.card = 0
  · simp [d]
  rw [pow_two,← mul_assoc] at bound
  have pos : (0:ℤ) < F.card := by omega
  exact_mod_cast (le_of_mul_le_mul_right bound pos)

theorem free (s : Conference S) (a : preserves S g) (o : orderOf g = p)
    (size : Fintype.card X = r*p) (small : r < p) : ∀ i, g i ≠ i := by
  classical
  have non : g ≠ 1 := by
    intro h
    rw [h,orderOf_one] at o
    exact hp.out.ne_one o.symm
  obtain ⟨x,m⟩ : ∃ x, g x ≠ x := by
    by_contra! h
    exact non (Perm.ext h)
  let F := g.supportᶜ
  have hf (i : X) (hi : i ∈ F) : g i = i := by simpa [F,Perm.mem_support] using hi
  have d : p ∣ g.support.card := by
    have gp : g ^ p = 1 := by rw [← o,pow_orderOf_eq_one]
    rw [← Perm.sum_cycleType,Perm.cycleType_of_pow_prime_eq_one gp,
      Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    exact dvd_mul_left _ _
  have dv : p ∣ F.card := by
    rw [show F = g.supportᶜ from rfl,card_compl,size]
    exact Nat.dvd_sub (dvd_mul_left _ _) d
  have u := fixed_bound s a o m F hf
  rw [size,mul_comm r] at u
  have z := Nat.eq_zero_of_dvd_of_lt dv (lt_of_le_of_lt
    (Nat.le_of_mul_le_mul_left u hp.out.pos) small)
  intro i eq
  have t : i ∈ F := by simp [F,Perm.mem_support,eq]
  exact (card_pos.mpr ⟨i,t⟩).ne' z

end Book.ConfPrime

/-! ## ConfPrimeDet -/

/-!
# Determinant obstruction from a prime-order automorphism

An orbit Fourier block for a nontrivial p-th root of unity squares to
v times the identity. The determinant must therefore square to v^r.
All arguments work over an arbitrary field with the specified root.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {X K : Type} [Fintype X] [Field K] {S : X → X → ℤ}
    {g : Perm X} {p r : ℕ} [hp : Fact p.Prime] {z : K}

def phase (z : K) (t : ZMod p) := z ^ t.val

theorem phase_add (hz : z ^ p = 1) (nz : z ≠ 1) (t u : ZMod p) :
    phase z (t+u) = phase z t * phase z u := by
  have o : orderOf z = p := (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz)).resolve_left
    (fun k => nz (orderOf_eq_one_iff.mp k))
  have h := pow_mod_orderOf z (t.val+u.val)
  rw [o] at h
  unfold phase
  rw [ZMod.val_add,h,pow_add]

theorem phase_sum (hz : z ^ p = 1) (nz : z ≠ 1) :
    ∑ t : ZMod p, phase z t = 0 := by
  have h : ∑ t : ZMod p, phase z (1+t) = ∑ t : ZMod p, phase z t :=
    Equiv.sum_comp (Equiv.addLeft (1:ZMod p)) (phase z)
  simp only [phase_add hz nz,← mul_sum] at h
  have e : phase z (1 : ZMod p) = z := by rw [phase,ZMod.val_one,pow_one]
  rw [e] at h
  exact (mul_eq_zero.mp (show (z-1) * (∑ t : ZMod p, phase z t) = 0 by
    rw [sub_mul, one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr nz)

def block (e : Fin r × ZMod p ≃ X) (S : X → X → ℤ) (z : K) :
    Matrix (Fin r) (Fin r) K := fun i j =>
  ∑ t : ZMod p, (S (e (i,0)) (e (j,t)) : K) * phase z t

omit [Fintype X] in
private theorem translate (a : preserves S g) (hz : z ^ p = 1) (nz : z ≠ 1)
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

private theorem block_square (s : Conference S) (a : preserves S g)
    (hz : z ^ p = 1) (nz : z ≠ 1)
    {e : Fin r × ZMod p ≃ X} (shift : ∀ i t d, e (i,d+t) = move g d (e (i,t))) :
    block e S z * block e S z = (Fintype.card X : K) • (1 : Matrix (Fin r) (Fin r) K) := by
  classical
  have pair (x y : X) :
      (∑ q, (S x q : K) * (S q y : K)) =
        (if x=y then (Fintype.card X:K) else 0) - 1 := by
    have d : dot S x y = (if x=y then (Fintype.card X : ℤ) else 0) - 1 := by
      by_cases h : x=y
      · subst y
        rw [square_diag s.valid s.diag,ite_eq_left rfl]
      rw [s.corr _ _ h,ite_eq_right h]
      rfl
    have w := congrArg (fun t : ℤ => (t:K)) d
    simp only [dot,Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite,Int.cast_natCast,
      Int.cast_zero,Int.cast_one] at w
    rw [← w]
    exact sum_congr rfl fun q _ => by rw [s.valid.1 q y]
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
      rw [mul_assoc,← translate a hz nz shift]
      simp only [mul_sum,mul_assoc]
    _ = ∑ u : ZMod p,
        ((if e (i,0) = e (j,u) then (Fintype.card X : K) else 0) - 1) * phase z u := by
      rw [sum_comm]
      simp only [← sum_mul,pair]
    _ = _ := by
      simp only [sub_mul,one_mul,sum_sub_distrib,phase_sum hz nz,sub_zero,e.apply_eq_iff_eq,
        Prod.mk.injEq,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      by_cases h : i=j
      · simp [h,ite_mul,phase]
      simp [h]

/-- The determinant condition for any free prime-order motion. -/
theorem free_power_square (s : Conference S) (a : preserves S g) (o : orderOf g = p)
    (size : Fintype.card X = r*p) (motion : ∀ x, g x ≠ x) (hz : z ^ p = 1) (nz : z ≠ 1) :
    IsSquare ((Fintype.card X : K)^r) := by
  obtain ⟨e,h⟩ := coordinates o motion size
  have w := congrArg Matrix.det (block_square s a hz nz h)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at w
  exact ⟨_,w.symm⟩

/-- The determinant condition, also valid when the number of cycles is even. -/
theorem power_square (s : Conference S) (a : preserves S g) (o : orderOf g = p)
    (size : Fintype.card X = r*p) (small : r < p) (hz : z ^ p = 1) (nz : z ≠ 1) :
    IsSquare ((Fintype.card X : K)^r) :=
  free_power_square s a o size (free s a o size small) hz nz

theorem order_square (s : Conference S) (a : preserves S g) (o : orderOf g = p)
    (size : Fintype.card X = r*p) (small : r < p) (odd : Odd r)
    (hz : z ^ p = 1) (nz : z ≠ 1) : IsSquare (Fintype.card X : K) := by
  obtain ⟨x,h⟩ := power_square s a o size small hz nz
  obtain ⟨t,ht⟩ := odd
  by_cases b : (Fintype.card X : K) = 0
  · rw [b]
    exact ⟨0,by simp⟩
  refine ⟨x / (Fintype.card X : K)^t,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (pow_ne_zero _ b) (pow_ne_zero _ b)),
    ← h,ht,pow_succ,two_mul,pow_add]
  ring

theorem divides_of_transitive (tr : homogeneous S) (x : X) :
    Fintype.card X ∣ Nat.card (autos S) := by
  classical
  have v : MulAction.orbit (autos S) x = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro y
    obtain ⟨g,a,w⟩ := tr x y
    exact ⟨⟨g,a⟩,w⟩
  have t := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (autos S) x
  rw [v,Fintype.card_setUniv] at t
  rw [Nat.card_eq_fintype_card,← t]
  exact dvd_mul_right _ _

/-- A non-residue in any field with a nontrivial p-th root excludes p-torsion. -/
theorem excludes (s : Conference S) (size : Fintype.card X = r*p)
    (small : r < p) (odd : Odd r) (hz : z ^ p = 1) (nz : z ≠ 1)
    (ns : ¬IsSquare (Fintype.card X : K)) : ¬p ∣ Nat.card (autos S) := by
  classical
  intro d
  rw [Nat.card_eq_fintype_card] at d
  obtain ⟨a,w⟩ := exists_prime_orderOf_dvd_card p d
  have o : orderOf a.val = p := by simpa using w
  exact ns (order_square s a.property o size small odd hz nz)

theorem intransitive (s : Conference S) (size : Fintype.card X = r*p)
    (small : r < p) (odd : Odd r) (hz : z ^ p = 1) (nz : z ≠ 1)
    (ns : ¬IsSquare (Fintype.card X : K)) : ¬homogeneous S := by
  intro tr
  have hp' := hp.out.pos
  have pos := odd.pos
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X from size.symm ▸ Nat.mul_pos pos hp')
  apply excludes s size small odd hz nz ns
  exact dvd_trans (by rw [size]; exact dvd_mul_left _ _) (divides_of_transitive tr x)

end Book.ConfPrime

/-! ## KTransitive -/

/-!
# A vertex-transitive obstruction for K₂,ₙ

At the larger possible ordinary Ramsey endpoint an avoiding colouring
has a conference graph as its off-diagonal sign matrix. This conversion
preserves every colour-preserving permutation.
-/

namespace Book
open Finset PrimeCycle
namespace KTwo
variable {V : Type} [Fintype V] {n : ℕ} {c : V → V → Bool}

/-- The conference graph of an avoiding colouring, on its initial vertex set. -/
theorem realizing (size : Fintype.card V = 4*n-3) (hn : 4 ≤ n)
    (hc : ∀ i j, c i j = c j i) (h₀ : ¬Contains c false n) (h₁ : ¬Contains c true n) :
    ∃ S : V → V → ℤ, Conference S ∧ ∀ i j, i ≠ j → S i j = val (c i j) := by
  classical
  let S := fun i j => if i=j then (0:ℤ) else val (c i j)
  have hz (i) : S i i = 0 := by simp [S]
  have rep (i j) (h : i ≠ j) : S i j = val (c i j) := by simp [S,h]
  have hv : Valid S := by
    constructor
    · intro i j
      simp only [S, hc i j, eq_comm (a := i) (b := j)]
    · intro i j h
      rw [rep i j h]
      cases c i j <;> simp [Sign,val]
  have bound (i j) (hij : i ≠ j) :
      dot S i j - S i j * (row S i + row S j) ≤ -1 ∧
      dot S i j + S i j * (row S i + row S j) ≤ 3 := by
    have hr : (pages S (-1) i j).card < n := by
      by_contra! bad
      exact h₀ ((contains_iff rep false n).mpr ⟨i,j,hij,bad⟩)
    have hb : (pages S 1 i j).card < n := by
      by_contra! bad
      exact h₁ ((contains_iff rep true n).mpr ⟨i,j,hij,bad⟩)
    have er := four_common hv hij (t := -1) (Or.inl rfl)
    have eb := four_common hv hij (t := 1) (Or.inr rfl)
    rw [size, hz, hz] at er eb
    rcases hv.2 _ _ hij with e|e <;> rw [e] at er eb ⊢ <;> omega
  have b : Bounds S := by
    refine ⟨hv,hz,?_,fun i j e => (bound i j e).1, fun i j e => (bound i j e).2⟩
    intro i
    have t := degree_eq hv hz i
    rw [size] at t
    omega
  exact ⟨S,b.conference (s := n-1) (by omega) (by omega),rep⟩

theorem forced_of_asymmetry (size : Fintype.card V = 4*n-3) (hn : 4 ≤ n)
    (bad : ∀ S : V → V → ℤ, Conference S → ¬homogeneous S)
    (hc : ∀ i j, c i j = c j i) (tr : VertexTransitive c) :
    Contains c false n ∨ Contains c true n := by
  by_contra! b
  obtain ⟨S,s,rep⟩ := realizing size hn hc b.1 b.2
  apply bad S s
  intro x y
  obtain ⟨g,h,a⟩ := tr x y
  refine ⟨g,?_,h⟩
  intro i j
  by_cases k : i=j
  · subst j
    rw [s.diag,s.diag]
  rw [rep i j k,rep _ _ (g.injective.ne k),a i j k]

/-- The restricted statement allows arbitrary labellings and arbitrary diagonals. -/
def TransitiveForces (N n : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] {c : X → X → Bool}, Fintype.card X = N →
    (∀ i j, c i j = c j i) → VertexTransitive c →
    Contains c false n ∨ Contains c true n

end KTwo

namespace ConfPrime

theorem nonsquare {q m a : ℕ} [Fact q.Prime] (e : 2*m=q-1)
    (nz : (a:ZMod q) ≠ 0) (bad : (a:ZMod q)^m ≠ 1) : ¬ IsSquare (a : ZMod q) := by
  rintro ⟨x,h⟩
  have ne : x ≠ 0 := by intro t; rw [t,zero_mul] at h; exact nz h
  apply bad
  rw [h,← pow_two,← pow_mul,e]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x ne

structure Certificate (v p : ℕ) : Prop where
  good : ∀ {X : Type} [Fintype X] {S : X → X → ℤ}, Fintype.card X = v →
    Conference S → ¬ p ∣ Nat.card (autos S)

theorem certify (v p r q z m : ℕ) (hp : p.Prime) (hq : q.Prime) (size : v=r*p)
    (small : r<p) (odd : r%2=1) (h : (z : ZMod q)^p = 1) (ne : (z:ZMod q) ≠ 1)
    (e : 2*m=q-1) (nz : (v:ZMod q) ≠ 0) (bad : (v:ZMod q)^m ≠ 1) :
    Certificate v p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  constructor
  intro X _ S card s
  apply excludes s (card.trans size) small (Nat.odd_iff.mpr odd) h ne
  rw [card]
  exact nonsquare e nz bad

theorem Certificate.forces {v p n : ℕ} (a : Certificate v p)
    (dv : p ∣ v) (size : v = 4*n-3) (hn : 4 ≤ n) : KTwo.TransitiveForces v n := by
  intro X _ c card
  apply KTwo.forced_of_asymmetry (card.trans size) hn
  intro S s tr
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  exact a.good card s (dvd_trans (by rw [card]; exact dv) (divides_of_transitive tr x))

set_option maxRecDepth 4096

theorem cert145 : Certificate 145 29 := by
  apply certify 145 29 5 233 2 116 <;> decide

theorem cert205 : Certificate 205 41 := by
  apply certify 205 41 5 83 3 41 <;> decide

theorem cert221 : Certificate 221 17 := by
  apply certify 221 17 13 137 16 68 <;> decide

theorem cert265 : Certificate 265 53 := by
  apply certify 265 53 5 107 3 53 <;> decide

theorem cert305 : Certificate 305 61 := by
  apply certify 305 61 5 367 7 183 <;> decide

theorem cert949 : Certificate 949 73 := by
  apply certify 949 73 13 293 16 146 <;> decide

end ConfPrime

namespace KTwo
open ConfPrime

theorem transitive_37 : TransitiveForces 145 37 :=
  cert145.forces (by decide) (by decide) (by decide)

theorem transitive_52 : TransitiveForces 205 52 :=
  cert205.forces (by decide) (by decide) (by decide)

theorem transitive_56 : TransitiveForces 221 56 :=
  cert221.forces (by decide) (by decide) (by decide)

theorem transitive_67 : TransitiveForces 265 67 :=
  cert265.forces (by decide) (by decide) (by decide)

theorem transitive_77 : TransitiveForces 305 77 :=
  cert305.forces (by decide) (by decide) (by decide)

theorem transitive_238 : TransitiveForces 949 238 :=
  cert949.forces (by decide) (by decide) (by decide)

end KTwo
end Book
