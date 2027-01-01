import BookRamsey
import BookAutomorphisms
import BookOrbitBounds

/-! ## ConfPrimeStrict -/

/-!
# Strict rectangle and fixed-point estimates

For a nonempty sign rectangle of rank one in a conference graph of
odd order v, the product of its sides is strictly less than v.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle
variable {X : Type} [Fintype X] {S : X → X → ℤ}

/-- The missing square in the estimate is the contribution from J
in the identity S² = vI - J. -/
private theorem rectangle_sum (s : Conference S) (F : Finset X) (u : X → ℤ)
    (sign : ∀ i ∈ F, Sign (u i)) :
    ∑ j, (∑ i ∈ F, u i * S i j)^2 =
      (Fintype.card X : ℤ) * F.card - (∑ i ∈ F, u i)^2 := by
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
    _ = (∑ _i ∈ F, (Fintype.card X : ℤ)) - (∑ i ∈ F, u i)^2 := by
      rw [pow_two,sum_mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have h : u i * u i = 1 := by rcases sign i hi with a|a <;> rw [a] <;> decide
      simp only [eq,mul_sub,mul_one,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',hi,
        ↓reduceIte,h,one_mul]
    _ = _ := by simp [mul_comm]

theorem rectangle (s : Conference S) (odd : Odd (Fintype.card X))
    (F T : Finset X) (u w : X → ℤ) (su : ∀ i ∈ F, Sign (u i))
    (sw : ∀ j ∈ T, Sign (w j)) (block : ∀ i ∈ F, ∀ j ∈ T, S i j = u i * w j) :
    T.card * F.card < Fintype.card X := by
  let norm (j : X) := (∑ i ∈ F, u i * S i j)^2
  have entry (j : X) (hj : j ∈ T) : norm j = (F.card : ℤ)^2 := by
    have v (i : X) (hi : i ∈ F) : u i * S i j = w j := by
      rw [block i hi j hj]
      rcases su i hi with a|a <;> simp [a]
    unfold norm
    rw [sum_congr rfl v,sum_const,nsmul_eq_mul]
    rcases sw j hj with a|a <;> simp [a]
  have h : (T.card:ℤ) * (F.card:ℤ)^2 ≤
      (Fintype.card X:ℤ) * F.card - (∑ i ∈ F, u i)^2 := by
    calc
      _ = ∑ j ∈ T, norm j := by rw [sum_congr rfl entry]; simp
      _ ≤ ∑ j, norm j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := rectangle_sum s F u su
  by_contra! bad
  have ge : (Fintype.card X:ℤ) ≤ (T.card:ℤ) * F.card := by exact_mod_cast bad
  have l := mul_le_mul_of_nonneg_right ge (Int.natCast_nonneg F.card)
  rw [pow_two,← mul_assoc] at h
  have a : (∑ i ∈ F, u i)^2 = 0 := by have := sq_nonneg (∑ i ∈ F, u i); omega
  have zero := sq_eq_zero_iff.mp a
  have parity (i : X) (hi : i ∈ F) :
      u i = 2 * (if u i = 1 then (1:ℤ) else 0) - 1 := by
    rcases su i hi with e|e <;> rw [e] <;> decide
  rw [sum_congr rfl parity,sum_sub_distrib,← mul_sum] at zero
  simp only [sum_const, nsmul_eq_mul, mul_one] at zero
  have pos : (0:ℤ) < F.card := by
    by_contra! q
    have z : F.card = 0 := by omega
    rw [z,mul_zero] at bad
    exact odd.pos.not_ge bad
  have eq : (T.card:ℤ) * F.card ≤ (Fintype.card X:ℤ) :=
    le_of_mul_le_mul_right (h.trans (sub_le_self _ (sq_nonneg _))) pos
  have e : Fintype.card X = T.card * F.card := le_antisymm bad (by exact_mod_cast eq)
  rw [e] at odd
  have od := Nat.odd_iff.mp (Nat.odd_mul.mp odd).2
  omega

variable {p : ℕ} [hp : Fact p.Prime] {g : Perm X}

theorem fixed_strict (s : Conference S) (odd : Odd (Fintype.card X))
    (a : preserves S g) (o : orderOf g = p) (F : Finset X) (hf : ∀ i ∈ F, g i = i) :
    p * F.card < Fintype.card X := by
  classical
  obtain ⟨x,m⟩ : ∃ x, g x ≠ x := by
    by_contra! h
    have t : g = 1 := Perm.ext h
    rw [t,orderOf_one] at o
    exact hp.out.ne_one o.symm
  let t (d : ZMod p) := move g d x
  have count : (univ.image t).card = p := by
    rw [card_image_of_injective _ (move_injective o m),card_univ,ZMod.card]
  rw [← count]
  apply rectangle s odd F _ (fun i => S i x) (fun _ => 1) _ (fun _ _ => Or.inr rfl)
  · intro i hi j hj
    obtain ⟨d,_,rfl⟩ := mem_image.mp hj
    rw [mul_one]
    simpa only [move_fixed (hf i hi)] using
      (show S (move g d i) (move g d x) = S i x from a.pow d.val i x)
  intro i hi
  exact s.valid.2 i x (by rintro rfl; exact m (hf i hi))

omit [Fintype X] in
/-- A fixed-point-free prime-order motion acts in full cycles on
every invariant subset. -/
theorem subset_dvd (g : Perm X) (pow : g^p = 1) (A : Finset X)
    (stable : ∀ i, g i ∈ A ↔ i ∈ A) (none : ∀ i ∈ A, g i ≠ i) : p ∣ A.card := by
  classical
  by_contra nd
  have order : (g.subtypePerm stable)^p = 1 := by
    ext i
    simp only [Perm.subtypePerm_pow,Perm.subtypePerm_apply,pow,Perm.one_apply]
  obtain ⟨i,h⟩ := PrimeCycle.prime_fixed _ order (by simpa using nd)
  exact none i.val i.property (congrArg Subtype.val h)

end Book.ConfPrime

/-! ## KAutomorphisms261 -/

/-!
# Prime divisors in the centralizers and normalizers at order 261

Every motion of order 29 is free. A commuting element of prime order
must have order 2 or 29. In particular, a 29-subgroup cannot be normalized
by an element of order 3.
-/

namespace Book.ConfPrime
open Equiv Finset PrimeCycle

section Group

variable {G : Type} [Group G] [Fintype G] {p q : ℕ} [hp : Fact p.Prime]

/-- A prime not dividing q−1, if present in the normalizer, gives
a commuting pair of prime-order elements by conjugation on q−1 points. -/
theorem normalizer_pair (A : Subgroup G) (card : Nat.card A = q) (hq : q.Prime)
    (rest : ¬p ∣ q-1) (dv : p ∣ Nat.card (Subgroup.normalizer (A : Set G))) :
    ∃ g h : G, orderOf g = p ∧ orderOf h = q ∧ Commute g h := by
  classical
  obtain ⟨a,o⟩ := exists_prime_orderOf_dvd_card' p dv
  let g : G := a.val
  have ord : orderOf g = p := by simpa [g] using o
  let c : Perm G := (MulAut.conj g).toEquiv
  have pc (k : ℕ) (x : G) : (c^k) x = g^k * x * (g^k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply,ih,pow_succ',mul_inv_rev]
      change g * (g ^ k * x * (g ^ k)⁻¹) * g⁻¹ = _
      simp only [mul_assoc]
  have pow : c^p = 1 := by
    ext x
    rw [pc,← ord,pow_orderOf_eq_one]
    simp
  let T := (A : Set G).toFinset.erase 1
  have st (x : G) : c x ∈ T ↔ x ∈ T := by
    have r : c x ∈ A ↔ x ∈ A :=
      (Subgroup.mem_normalizer_iff.mp a.property x).symm
    have n : c x ≠ 1 ↔ x ≠ 1 := not_congr (by
      simp [c])
    simp only [T,mem_erase,Set.mem_toFinset,SetLike.mem_coe,n,r]
  have count : T.card = q-1 := by
    unfold T
    rw [card_erase_of_mem (by simp),Set.toFinset_card,← Nat.card_eq_fintype_card]
    exact congrArg (·-1) card
  obtain ⟨h,hh,e⟩ : ∃ h ∈ T, c h = h := by
    by_contra! none
    exact rest (count ▸ subset_dvd c pow T st none)
  obtain ⟨ne,m⟩ := mem_erase.mp hh
  let b : A := ⟨h,Set.mem_toFinset.mp m⟩
  have d : orderOf b ∣ q := by rw [← card]; exact orderOf_dvd_natCard b
  have ob : orderOf b = q := (hq.eq_one_or_self_of_dvd _ d).resolve_left
    (fun w => ne (congrArg Subtype.val (orderOf_eq_one_iff.mp w)))
  have oh : orderOf h = q := by simpa [b] using ob
  refine ⟨g,h,ord,oh,?_⟩
  change g*h*g⁻¹=h at e
  exact (mul_inv_eq_iff_eq_mul.mp e)

end Group

variable {X : Type} [Fintype X] {S : X → X → ℤ} {g h : Perm X}

/-- The normalizer restriction does not require transitivity. -/
theorem centralizer261 (size : Fintype.card X = 261) (s : Conference S)
    (a : preserves S g) (b : preserves S h) (o : orderOf h = 29)
    {p : ℕ} (prime : p.Prime) (ord : orderOf g = p) (com : Commute g h) :
    p = 2 ∨ p = 29 := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let _ : Fact p.Prime := ⟨prime⟩
  let F := g.supportᶜ
  have mem (x : X) : x ∈ F ↔ g x = x := by simp [F,Perm.mem_support]
  have stable (x : X) : h x ∈ F ↔ x ∈ F := by
    rw [mem,mem,← Perm.mul_apply,com.eq,Perm.mul_apply,h.injective.eq_iff]
  have free : ∀ x, h x ≠ x := ConfPrime.free (r := 9) s b o size (by decide)
  have d : 29 ∣ F.card :=
    subset_dvd h (by rw [← o,pow_orderOf_eq_one]) F stable (fun x _ => free x)
  have e : p ∣ 261 - F.card := by
    have pw : g^p = 1 := by rw [← ord,pow_orderOf_eq_one]
    have u : 261 - F.card = g.support.card := by rw [← size,← card_compl]; simp [F]
    rw [u,← Perm.sum_cycleType,Perm.cycleType_of_pow_prime_eq_one pw,
      Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    exact dvd_mul_left _ _
  have bound := fixed_strict s (by rw [size]; exact Nat.odd_iff.mpr (by decide)) a ord F
    (fun i h => (mem i).mp h)
  rw [size] at bound
  by_cases z : F.card = 0
  · rw [z,Nat.sub_zero,show 261 = 3 * 3 * 29 by decide] at e
    have r := prime.dvd_mul.mp e
    rcases r with w|w
    · have u : p = 3 := by
        have dv := prime.dvd_mul.mp w
        exact (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp
          (dv.elim id id)
      obtain ⟨y,hy⟩ := order261 size s a (ord.trans u)
      exact False.elim ((card_pos.mpr ⟨y,(mem y).mpr hy⟩).ne' z)
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp w)
  have pbound := Nat.mul_le_mul_left p (Nat.le_of_dvd (Nat.pos_of_ne_zero z) d)
  have hp := prime.two_le
  have small : p ≤ 8 := by omega
  interval_cases p
  · exact Or.inl rfl
  · omega
  · exact False.elim ((by decide : ¬Nat.Prime 4) prime)
  · omega
  · exact False.elim ((by decide : ¬Nat.Prime 6) prime)
  · omega
  · exact False.elim ((by decide : ¬Nat.Prime 8) prime)

theorem no_commuting_3_29 (size : Fintype.card X = 261) (s : Conference S)
    (a : preserves S g) (b : preserves S h) (og : orderOf g = 3) (oh : orderOf h = 29) :
    ¬Commute g h := by
  intro c
  rcases centralizer261 size s a b oh (by decide : Nat.Prime 3) og c with k|k <;> contradiction

theorem normalizer261 (size : Fintype.card X = 261) (s : Conference S)
    (A : Subgroup (autos S)) (card : Nat.card A = 29) :
    ¬3 ∣ Nat.card (Subgroup.normalizer (A : Set (autos S))) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro d
  obtain ⟨a,b,oa,ob,c⟩ := normalizer_pair (p := 3) A card (by decide) (by decide) d
  exact no_commuting_3_29 size s a.property b.property
    (by simpa using oa) (by simpa using ob) (congrArg Subtype.val c.eq)

end Book.ConfPrime
