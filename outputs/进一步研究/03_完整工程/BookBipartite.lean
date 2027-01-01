import BookRamsey
import BookTwins
import BookGS
import BookOrdinary

/-! ## WalshRect -/

/-!
# Two independent labellings of translated rank-one blocks

The bipartite problem allows the source and target labels to be independent.
Use a signed orthogonal array at the sum of the two group indices. Cancellation
is imposed at both ends, so it gives two separate Gram bounds.
-/

namespace Book.WalshShift
open Finset

variable {G I X : Type} [AddCommGroup G] [Fintype G] [Fintype X]

structure Rect (i j : G → I) (s : G → ℤ) (m : G → G → G) (v : I → X → ℤ) : Prop where
  sign : ∀ d, Sign (s d)
  signs : ∀ a x, Sign (v a x)
  balanced : ∀ a, (∑ x, v a x) = 0
  ortho : ∀ a b, a ≠ b → (∑ x, v a x * v b x) = 0
  energy : ∀ x y, x ≠ y → (∑ d, v (i d) x * v (i d) y) ≤ 0
  cancel : ∀ d e, d ≠ e → j d = j e →
    let t := m d e
    let u := t - d + e
    i t = i d ∧ i u = i e ∧ j t = j u ∧
      s t * s u = -(s d * s e) ∧ m t u = d

namespace Rect

variable {i j : G → I} {s : G → ℤ} {m : G → G → G} {v : I → X → ℤ} (h : Rect i j s m v)

/-- Using the sum of the two indices makes transposition interchange i and j. -/
def mat (i j : G → I) (s : G → ℤ) (v : I → X → ℤ) (a b : G × X) : ℤ :=
  s (b.1+a.1) * (v (i (b.1+a.1)) a.2 * v (j (b.1+a.1)) b.2)

include h

theorem full : Bip.Full (mat i j s v) := by
  intro a b
  unfold mat
  rcases h.sign (b.1+a.1) with hs | hs <;>
    rcases h.signs (i (b.1+a.1)) a.2 with ha | ha <;>
    rcases h.signs (j (b.1+a.1)) b.2 with hb | hb <;>
    rw [hs, ha, hb] <;> unfold Sign <;> decide

theorem rows (a : G × X) : row (mat i j s v) a = 0 := by
  rw [row, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro z _
  simp only [mat, ← mul_sum, h.balanced, mul_zero]

private theorem norm (a : I) : (∑ x, v a x * v a x) = (Fintype.card X : ℤ) := by
  have t (x : X) : v a x * v a x = 1 := by
    rcases h.signs a x with e | e <;> rw [e] <;> decide
  simp [t]

private def block (i j : G → I) (s : G → ℤ) (v : I → X → ℤ) (x y : X) (d e : G) : ℤ :=
  s d * s e * (v (i d) x * v (i e) y) * (∑ t, v (j d) t * v (j e) t)

omit h in
private theorem decompose (a b : G × X) :
    dot (mat i j s v) a b = ∑ z, block i j s v a.2 b.2 (z+a.1) (z+b.1) := by
  rw [dot, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  simp only [mat, block, mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private theorem same (x y : X) (d : G) :
    block i j s v x y d d = (Fintype.card X : ℤ) * (v (i d) x * v (i d) y) := by
  rw [block, h.norm]
  rcases h.sign d with hs | hs <;> rw [hs] <;> ring

private theorem different (a b : G × X) (ne : a.1 ≠ b.1) :
    dot (mat i j s v) a b = 0 := by
  classical
  let f (z : G) := block i j s v a.2 b.2 (z+a.1) (z+b.1)
  let partner (z : G) := if j (z+a.1) = j (z+b.1)
    then m (z+a.1) (z+b.1) - a.1 else z
  have paired (z : G) : partner (partner z) = z ∧ f z + f (partner z) = 0 := by
    by_cases eq : j (z+a.1) = j (z+b.1)
    · have hd : z+a.1 ≠ z+b.1 := fun e => ne (add_left_cancel e)
      obtain ⟨ht,hu,hk,hs,hm⟩ := h.cancel _ _ hd eq
      let t := m (z+a.1) (z+b.1)
      let u := t - (z+a.1) + (z+b.1)
      have hw : partner z = t - a.1 := ite_eq_left eq
      have ha : partner z + a.1 = t := by rw [hw,sub_add_cancel]
      have hb : partner z + b.1 = u := by rw [hw]; unfold u; abel
      constructor
      · change (if j (partner z+a.1) = j (partner z+b.1)
              then m (partner z+a.1) (partner z+b.1) - a.1 else partner z) = z
        rw [ha,hb,ite_eq_left hk,hm,add_sub_cancel_right]
      · change block i j s v _ _ _ _ + block i j s v _ _ _ _ = 0
        rw [ha,hb]
        unfold block
        rw [eq, hk, h.norm, h.norm, hs, ht, hu]
        ring
    · have hp : partner z = z := ite_eq_right eq
      have hz : f z = 0 := by
        unfold f block
        rw [h.ortho _ _ eq, mul_zero]
      exact ⟨by rw [hp,hp], by rw [hp,hz,zero_add]⟩
  let p : G ≃ G := ⟨partner,partner,fun z => (paired z).1,fun z => (paired z).1⟩
  have total : (∑ z, f z) + (∑ z, f (p z)) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun z _ => (paired z).2
  rw [Equiv.sum_comp p f] at total
  rw [decompose]
  change ∑ z, f z = 0
  omega

theorem nonpos (a b : G × X) (ne : a ≠ b) : dot (mat i j s v) a b ≤ 0 := by
  by_cases he : a.1 = b.1
  · have hn : a.2 ≠ b.2 := fun e => ne (Prod.ext he e)
    rw [decompose]
    simp only [he, h.same, ← mul_sum]
    have hsum : (∑ z, v (i (z+b.1)) a.2 * v (i (z+b.1)) b.2) =
        ∑ d, v (i d) a.2 * v (i d) b.2 :=
      Equiv.sum_comp (Equiv.addRight b.1) (fun d => v (i d) a.2 * v (i d) b.2)
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h.energy _ _ hn)
  · rw [h.different a b he]

theorem both {k : G → G → G} (r : Rect j i s k v)
    {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card G * Fintype.card X + 4 = 4*n) :
    Bip.IsRamsey n (4*n-3) := by
  have tr : Bip.tr (mat i j s v) = mat j i s v := by
    ext a b
    unfold Bip.tr mat
    rw [add_comm a.1, mul_comm (v (i _) b.2)]
  refine Bip.exact_of_good h.full ⟨h.rows,h.nonpos⟩ ?_ hn (by rw [Fintype.card_prod, hc])
  rw [tr]
  exact ⟨r.rows,r.nonpos⟩

end Rect
end Book.WalshShift

/-! ## BipGolay -/

/-!
# From a two-by-two complementary array to a bipartite Ramsey value

Pad a balanced array by one isolated edge and use the three nonconstant rows
of the Hadamard matrix of order four. The row weights are (1,w,w) on both
sides. Except at equal fibre indices the energy is either -1 or 1-2w.
-/

namespace Book.WalshShift.Balanced
open Finset

private def vec : Option Bool → Fin 4 → ℤ
  | none, x => if x.val < 2 then 1 else -1
  | some false, x => if x.val % 2 = 0 then 1 else -1
  | some true, x => if x.val = 0 ∨ x.val = 3 then 1 else -1

private def prod (x y : Fin 4) (b : Option Bool) := vec b x * vec b y

private theorem test (x y : Fin 4) (h : x ≠ y) {w : ℕ} (hw : 0 < w) :
    prod x y none + (w:ℤ) * (prod x y (some false) + prod x y (some true)) ≤ 0 := by
  have total : ∀ x y, x ≠ y →
      prod x y none + (prod x y (some false) + prod x y (some true)) = -1 ∧
      prod x y (some false) + prod x y (some true) ≤ 0 := by decide
  obtain ⟨a,b⟩ := total x y h
  have t := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (w:ℤ) - 1 by omega) b
  linarith only [a,t]

variable {w : ℕ} (A : Balanced w)

private def offset : Option A.arr.E → ℤ
  | none => 0
  | some x => A.arr.pos x + 1

private def label (i : A.arr.E → Bool) (x : Option A.arr.E) := Option.map i x
private def phase : Option A.arr.E → ℤ
  | none => -1
  | some x => A.arr.sg x

private def matchEdge (m : A.arr.E → A.arr.E → A.arr.E) :
    Option A.arr.E → Option A.arr.E → Option A.arr.E
  | some x, some y => some (m x y)
  | a, _ => a

private theorem span' (x : Option A.arr.E) : 0 ≤ A.offset x ∧ A.offset x ≤ 2*w := by
  cases x with
  | none => simp [offset]
  | some x => have := A.arr.span x; simp only [offset]; omega

private theorem inj : Function.Injective A.offset := by
  rintro (_ | x) (_ | y) h
  · rfl
  · have := A.arr.span y; simp only [offset] at h; omega
  · have := A.arr.span x; simp only [offset] at h; omega
  · simp only [offset, add_left_inj] at h
    rw [A.arr.inj h]

private def residue (x : Option A.arr.E) : ZMod (2*w+1) := (A.offset x : ZMod (2*w+1))

private noncomputable def perm : Option A.arr.E ≃ ZMod (2*w+1) :=
  Equiv.ofBijective A.residue ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y e
      have t : (↑(A.offset x - A.offset y) : ZMod (2*w+1)) = 0 := by
        rw [Int.cast_sub]
        exact sub_eq_zero.mpr e
      have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t
      have a := A.span' x
      have b := A.span' y
      exact A.inj (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega))),
    by rw [Fintype.card_option, A.arr.card, ZMod.card]⟩)

private noncomputable def tag (i : A.arr.E → Bool) (d : ZMod (2*w+1)) :=
  A.label i (A.perm.symm d)
private noncomputable def signAt (d : ZMod (2*w+1)) := A.phase (A.perm.symm d)
private noncomputable def mate (m : A.arr.E → A.arr.E → A.arr.E) (d e : ZMod (2*w+1)) :=
  A.perm (A.matchEdge m (A.perm.symm d) (A.perm.symm e))

private theorem side (hw : 0 < w) (i j : A.arr.E → Bool) (m : A.arr.E → A.arr.E → A.arr.E)
    (hs : ∀ f : Bool → ℤ, (∑ x, f (i x)) = (w:ℤ) * (f false + f true))
    (hm : ∀ x y, x ≠ y → j x = j y → Pairing i j A.arr.sg A.arr.pos m x y) :
    Rect (A.tag i) (A.tag j) A.signAt (A.mate m) vec := by
  constructor
  · intro d
    unfold signAt
    cases A.perm.symm d with
    | none => exact Or.inl rfl
    | some x => exact A.arr.sign x
  · unfold Sign
    decide
  · decide
  · decide
  · intro x y ne
    change (∑ d, prod x y (A.tag i d)) ≤ 0
    rw [← Equiv.sum_comp A.perm (fun d => prod x y (A.tag i d))]
    simp only [tag, Equiv.symm_apply_apply, Fintype.sum_option, label,
      Option.map_some, Option.map_none]
    rw [hs (fun b => prod x y (some b))]
    exact test x y ne hw
  · intro d e
    obtain ⟨x,rfl⟩ := A.perm.surjective d
    obtain ⟨y,rfl⟩ := A.perm.surjective e
    intro ne eq
    have h : x ≠ y := fun t => ne (by rw [t])
    simp only [tag, label, Equiv.symm_apply_apply] at eq
    rcases x with _ | x <;> rcases y with _ | y
    · exact False.elim (h rfl)
    · cases eq
    · cases eq
    have z := hm x y (fun t => h (by rw [t])) (Option.some.inj eq)
    have dis : A.perm (some (m y x)) =
        A.perm (some (m x y)) - A.perm (some x) + A.perm (some y) := by
      change A.residue _ = A.residue _ - A.residue _ + A.residue _
      unfold residue
      rw [← Int.cast_sub, ← Int.cast_add]
      apply congrArg (Int.cast (R := ZMod (2*w+1)))
      simp only [offset]
      have := z.disp
      omega
    simp only [tag, label, signAt, mate, Equiv.symm_apply_apply, matchEdge, ← dis,
      Option.map_some, phase, z.first, z.second, z.common, z.neg, z.inv, and_self]

theorem bipartite (B : Balanced w) (hw : 0 < w) :
    Bip.IsRamsey (2*w+2) (4*(2*w+2)-3) := by
  apply Rect.both (k := B.mate B.arr.rev)
    (B.side hw B.arr.src B.arr.dst B.arr.fwd
      (fun f => by simpa using B.weights f (fun _ => 0)) B.arr.front)
    (B.side hw B.arr.dst B.arr.src B.arr.rev
      (fun f => by simpa using B.weights (fun _ => 0) f) B.arr.back) (by omega)
  rw [ZMod.card, Fintype.card_fin]
  omega

end Book.WalshShift.Balanced

namespace Book.Bip
open WalshShift.Balanced

theorem golay_family (u v w : ℕ) :
    IsRamsey (2*(2^u*10^v*26^w)+2) (4*(2*(2^u*10^v*26^w)+2)-3) :=
  (golay u v w).bipartite (by positivity)

theorem value_162 : IsRamsey 162 645 := golay_family 3 1 0
theorem value_202 : IsRamsey 202 805 := golay_family 0 2 0

end Book.Bip

/-! ## OddQuarter -/

/-!
# Quartic construction of a skew conference matrix

The two odd ternary coordinates of a quartic character at q congruent to 5
modulo 8 give the two skew signs R+I and R-I away from zero. The two points
at infinity turn their complementary correlations into a skew conference
matrix of order 2(q+1), the Szekeres family.
-/
namespace Book.OddQuarter
open Finset Quartic TwinQuartic Fin.CommRing

abbrev Pair := Bool → Bool → ℤ
def J (i j : Bool) : ℤ := if i = j then 0 else if i then -1 else 1
def L (i j : Bool) : ℤ := if i && j then -1 else 1
def cell (a : U) (i j : Bool) : ℤ :=
  R a * L i j + I a * (if i = j then L i j else -1) + D a * J i j
def gram (A B : Pair) (i j : Bool) := ∑ k, A i k * B j k

theorem zero : cell 0 = J := by
  ext i j
  simp [cell, R, I, D]

theorem skew : ∀ a i j, cell (-a) i j = -cell a j i := by decide +kernel
theorem unit : ∀ a i j, a ≠ 0 → Sign (cell a i j) := by unfold Sign; decide +kernel
theorem edge : ∀ i j, gram J L i j = gram L J i j := by decide +kernel
theorem orth : ∀ i j, gram L L i j = 2 * delta i j := by decide +kernel
theorem double : ∀ a b i j,
    gram (cell a) (cell b) i j + gram (cell (-b)) (cell (-a)) i j =
      2 * (2 * W a b + D a * D b) * delta i j := by decide +kernel

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {c : F → U}
variable (h : OddChar c)
include h

private theorem rowSum (x : F) (i j : Bool) :
    (∑ z, cell (c (x-z)) i j) = J i j := by
  refine ((Equiv.subLeft x).sum_comp (fun t => cell (c t) i j)).trans ?_
  simp only [cell, sum_add_distrib, ← sum_mul, h.sums.1, h.sums.2.1, h.sumD]
  ring

private theorem shift (t : F) (i j : Bool) :
    (∑ w, gram (cell (c w)) (cell (c (w+t))) i j) =
      ((2 * (Fintype.card F : ℤ) + 1) * D (c t) - 2) * delta i j := by
  let r := fun w => gram (cell (c w)) (cell (c (w+t))) i j
  have pair (w : F) : r w + r (-t-w) =
      2 * (2 * W (c w) (c (w+t)) + D (c w) * D (c (w+t))) * delta i j := by
    unfold r
    rw [show -t-w = -(w+t) by ring, show -(w+t)+t = -w by ring, h.neg, h.neg]
    exact double _ _ _ _
  have eq := sum_congr (s₁ := (univ : Finset F)) rfl (fun w _ => pair w)
  have rev : (∑ w, r (-t-w)) = ∑ w, r w := (Equiv.subLeft (-t)).sum_comp r
  have mass : (∑ w, D (c w) * D (c (w+t))) = D (c t) := by
    rw [Finset.sum_eq_single 0]
    · simp [h.zero, show D 0 = 1 by decide]
    · intro w _ hw
      rw [h.at_zero w, ite_eq_right hw, zero_mul]
    · simp
  rw [sum_add_distrib, rev, ← sum_mul, ← mul_sum, sum_add_distrib, ← mul_sum,
    h.sumW t, mass] at eq
  change (∑ w, r w) = _
  linarith

private theorem corr (x y : F) (i j : Bool) :
    (∑ z, gram (cell (c (x-z))) (cell (c (y-z))) i j) =
      ((2 * (Fintype.card F : ℤ) + 1) * delta x y - 2) * delta i j := by
  have a := (Equiv.subLeft x).sum_comp
    (fun w => gram (cell (c w)) (cell (c (w+(y-x)))) i j)
  refine Eq.trans ?_ (a.trans ?_)
  · apply sum_congr rfl
    intro z _
    change _ = gram (cell (c (x-z))) (cell (c (x-z + (y-x)))) i j
    rw [show x-z+(y-x) = y-z by ring]
  simp only [shift h, h.at_zero, sub_eq_zero, eq_comm (a := y) (b := x), delta]

def block (c : F → U) : Option F → Option F → Pair
  | none, none => J
  | some _, none => L
  | none, some _ => fun i j => -L j i
  | some x, some y => cell (c (x-y))

def border (c : F → U) (x y : Option F × Bool) := block c x.1 y.1 x.2 y.2

omit h [DecidableEq F] in
private theorem expand (c : F → U) (x y : Option F) (i j : Bool) :
    dot (border c) (x,i) (y,j) =
      gram (block c x none) (block c y none) i j +
        ∑ z, gram (block c x (some z)) (block c y (some z)) i j := by
  rw [dot, Fintype.sum_prod_type, Fintype.sum_option]
  rfl

private theorem mixed (x : F) (i j : Bool) :
    dot (border c) (some x,i) (none,j) = 0 := by
  rw [expand]
  simp only [block, gram, mul_neg, sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset F))]
  simp_rw [← sum_mul, rowSum h x]
  simp only [Fintype.sum_bool]
  cases i <;> cases j <;> decide

theorem conference : BipSkew.Conference (border c) where
  diag := by
    rintro ⟨_ | x, i⟩
    · simp [border, block, J]
    · simp [border, block, h.zero, zero, J]
  sign := by
    rintro ⟨_ | x,i⟩ ⟨_ | y,j⟩ ne
    · have ij : i ≠ j := fun e => ne (by rw [e])
      change Sign (J i j)
      revert ij
      unfold Sign
      cases i <;> cases j <;> decide
    · change Sign (-L j i)
      unfold Sign
      cases i <;> cases j <;> decide
    · change Sign (L i j)
      unfold Sign
      cases i <;> cases j <;> decide
    · change Sign (cell (c (x-y)) i j)
      by_cases xy : x = y
      · subst y
        have ij : i ≠ j := fun e => ne (by rw [e])
        rw [sub_self, h.zero, zero]
        revert ij
        unfold Sign
        cases i <;> cases j <;> decide
      · exact unit _ _ _ (h.nz _ (sub_ne_zero.mpr xy))
  skew := by
    rintro ⟨_ | x,i⟩ ⟨_ | y,j⟩
    · change J i j = -J j i
      cases i <;> cases j <;> decide
    · rfl
    · exact (neg_neg _).symm
    · change cell (c (x-y)) i j = -cell (c (y-x)) j i
      rw [← neg_sub, h.neg, skew]
  orth := by
    rintro ⟨_ | x,i⟩ ⟨_ | y,j⟩ ne
    · have ij : i ≠ j := fun e => ne (by rw [e])
      rw [expand]
      have z : gram (fun i j => -L j i) (fun i j => -L j i) i j = 0 ∧
          gram J J i j = 0 := by
        revert ij
        cases i <;> cases j <;> decide
      simp [block, z.1, z.2]
    · refine Eq.trans ?_ (mixed h y j i)
      unfold dot
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    · exact mixed h x i j
    · rw [expand]
      simp only [block, orth, corr h]
      by_cases a : x = y
      · have b : i ≠ j := fun e => ne (by rw [a,e])
        simp [delta,b]
      · simp only [delta, ite_eq_right a]
        ring

end Book.OddQuarter

namespace Book.Bip

theorem odd_quarter (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 8 = 5) :
    IsRamsey (2*(p^e+1)) (4*(2*(p^e+1))-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have a : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  obtain ⟨_,h,_⟩ := TwinQuartic.odd_exists_field (GaloisField p e) (by omega)
  apply of_skew (OddQuarter.conference h) (by omega)
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, a, mul_comm]

theorem value_204 : IsRamsey 204 813 :=
  odd_quarter 101 1 (by decide) (by decide) (by decide)

end Book.Bip

/-! ## Bip217 -/

namespace Book.Bip

theorem skew_square {s : ℕ} (a : Amicable.Available (s+1)) (hs : 0 < s) :
    IsRamsey (s*s+1) (4*(s*s)+1) := by
  classical
  obtain ⟨I,iI,H,S,c,h⟩ := a
  have d : BipSkew.Conference S := ⟨h.diag,h.sign,h.skew,h.orth⟩
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have card : Fintype.card (BipSkew.Rest b × BipSkew.Rest b) = s*s := by
    rw [Fintype.card_prod,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ,c,Nat.add_sub_cancel]
  have u := from_conference_order (SquareGraph.checked (BipSkew.core b d))
    (by rw [card]; positivity)
  rwa [card] at u

theorem value_226 : IsRamsey 226 901 :=
  skew_square (s := 15) (Amicable.available_dyadic 4) (by decide)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem through_217 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 217) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 161
  · exact through_161 n lo small
  have hh : 162 ≤ n := by omega
  interval_cases n
  · exact value_162
  · exact pow_two_mul (q := 81) (through_161 82 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 163 1 (by decide) (by decide)
  · exact pow_two_mul (q := 82) (through_161 83 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 331 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 83) (through_161 84 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 167 1 (by decide) (by decide)
  · exact pow_two_mul (q := 84) (through_161 85 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 13 2 (by decide) (by decide)
  · exact pow_two_mul (q := 85) (through_161 86 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 7 3 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 86) (through_161 87 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 173 1 (by decide) (by decide)
  · exact pow_two_mul (q := 87) (through_161 88 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 701 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 88) (through_161 89 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 709 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 89) (through_161 90 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 179 1 (by decide) (by decide)
  · exact pow_two_mul (q := 90) (through_161 91 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 181 1 (by decide) (by decide)
  · exact pow_two_mul (q := 91) (through_161 92 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 367 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 92) (through_161 93 (by decide) (by decide)) (by decide) 1
  · exact from_conference_order Ridge185.conference (by decide)
  · exact pow_two_mul (q := 93) (through_161 94 (by decide) (by decide)) (by decide) 1
  · exact value_188
  · exact pow_two_mul (q := 94) (through_161 95 (by decide) (by decide)) (by decide) 1
  · exact value_190
  · exact pow_two_mul (q := 95) (through_161 96 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 191 1 (by decide) (by decide)
  · exact pow_two_mul (q := 96) (through_161 97 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 193 1 (by decide) (by decide)
  · exact pow_two_mul (q := 97) (through_161 98 (by decide) (by decide)) (by decide) 1
  · exact value_196
  · exact pow_two_mul (q := 98) (through_161 99 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 197 1 (by decide) (by decide)
  · exact pow_two_mul (q := 99) (through_161 100 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 199 1 (by decide) (by decide)
  · exact pow_two_mul (q := 100) (through_161 101 (by decide) (by decide)) (by decide) 1
  · exact value_202
  · exact pow_two_mul (q := 101) (through_161 102 (by decide) (by decide)) (by decide) 1
  · exact value_204
  · exact pow_two_mul (q := 102) (through_161 103 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 821 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 103) (through_161 104 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 829 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 104) (through_161 105 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 419 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 105) (through_161 106 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 211 1 (by decide) (by decide)
  · exact pow_two_mul (q := 106) (through_161 107 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 853 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 107) (through_161 108 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 431 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 108) (through_161 109 (by decide) (by decide)) (by decide) 1

theorem odd_through_433 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 433) (odd : n % 2 = 1) :
    IsRamsey n (4*n-3) := by
  have t := through_217 (n/2+1) (by omega) (by omega)
  rw [show 4*(n/2+1)-3 = 4*(n/2)+1 by omega] at t
  have a := pow_two_mul (q := n/2) t (by omega) 1
  rwa [show 2^1 * (n/2) + 1 = n by omega, show 4*(2^1 * (n/2))+1 = 4*n-3 by omega] at a

end Book.Bip

/-! ## PackedPair -/

/-!
# Checking long binary circulants in the kernel

A word holds two consecutive periods of the same binary sequence. Each
digit is stored in a 16-bit lane. Restricting to the next N lanes gives a
cyclic translate. XOR with the original word counts Hamming distance via
reduction modulo 65535. The proof of the counting rule uses N < 65535.
-/

namespace Book.PackedPair
open Finset

def digit (x i : ℕ) : ℕ := (x >>> (16*i)) % 65536
def cut (x N d : ℕ) : ℕ := (x >>> (16*d)) % (1 <<< (16*N))
def dist (x N d : ℕ) : ℕ := (cut x N 0 ^^^ cut x N d) % 65535

variable {N : ℕ}

private theorem acc (x N : ℕ) :
    ∃ k : ℕ, x = (x >>> (16*N)) + (∑ i : Fin N, digit x i.val) + 65535*k := by
  induction N with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let t := x >>> (16*n)
    refine ⟨k + t/65536,?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 16]
    change x = t/65536 + ((∑ i : Fin n, digit x i.val) + t%65536) + _
    change x = t + (∑ i : Fin n, digit x i.val) + _ at h
    omega

private theorem count {x : ℕ} (small : N < 65535) (size : x >>> (16*N) = 0)
    (bin : ∀ i : Fin N, digit x i.val ≤ 1) :
    (∑ i : Fin N, (digit x i.val : ℤ)) = (x % 65535 : ℕ) := by
  have bound : (∑ i : Fin N, digit x i.val) ≤ N := by
    simpa using sum_le_sum (s := univ) (fun i _ => bin i)
  obtain ⟨k,h⟩ := acc x N
  rw [size] at h
  have eq : (∑ i : Fin N, digit x i.val) = x%65535 := by omega
  exact_mod_cast eq

private theorem cut_size (x N d : ℕ) : cut x N d >>> (16*N) = 0 := by
  rw [cut, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))

private theorem cut_at (x N d : ℕ) (i : Fin N) :
    digit (cut x N d) i.val = digit x (d+i.val) := by
  unfold digit cut
  rw [Nat.shiftLeft_eq, one_mul, Nat.mul_add, Nat.shiftRight_add x,
    Nat.shiftRight_eq_div_pow _ (16*i.val), Nat.shiftRight_eq_div_pow _ (16*i.val)]
  have decomp : (2:ℕ)^(16*N) = 2^(16*i.val)*2^(16*(N-i.val)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le i.isLt.le]
  have dv : 65536 ∣ (2:ℕ)^(16*(N-i.val)) := by
    change (2:ℕ)^16 ∣ _
    exact pow_dvd_pow 2 (by omega)
  rw [decomp,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv]

private theorem xor_digit (x y i : ℕ) :
    digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  unfold digit
  rw [Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 16)

private theorem binary {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (a ^^^ b) ≤ 1 ∧ (1-2*(a:ℤ))*(1-2*(b:ℤ)) = 1-2*((a ^^^ b : ℕ):ℤ) := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> decide

def symbol (x : ℕ) (i : Fin N) : ℤ := 1 - 2 * (digit x i.val : ℤ)

def ValidWord (x N : ℕ) (target : ℕ := 0) : Prop :=
  (∀ i : Fin N, digit x i.val ≤ 1) ∧
  (∀ i : Fin (2*N), digit x i.val = digit x (i.val % N)) ∧
  2 * (cut x N 0 % 65535) + target = N

variable {x y target : ℕ}

theorem signs (a : ValidWord x N target) (i : Fin N) : Sign (symbol x i) := by
  have := a.1 i
  unfold symbol Sign
  omega

theorem rows (a : ValidWord x N target) (small : N < 65535) :
    (∑ i : Fin N, symbol x i) = target := by
  have h := count small (cut_size x N 0)
    (fun i => by rw [cut_at, zero_add]; exact a.1 i)
  simp only [cut_at, zero_add] at h
  simp only [symbol, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, h]
  have := a.2.2
  omega

theorem corr (a : ValidWord x N target) (small : N < 65535) (d : Fin N) :
    (∑ i : Fin N, symbol x i * symbol x (i+d)) = (N:ℤ) - 2 * (dist x N d.val : ℤ) := by
  let z := cut x N 0 ^^^ cut x N d.val
  have item (i : Fin N) : digit z i.val ≤ 1 ∧
      symbol x i * symbol x (i+d) = 1 - 2 * (digit z i.val : ℤ) := by
    have u := a.2.1 ⟨d.val+i.val, by omega⟩
    change digit x (d.val+i.val) = digit x ((d.val+i.val)%N) at u
    have v : (d.val+i.val)%N = (i+d).val := by rw [Nat.add_comm]; rfl
    unfold symbol z
    rw [xor_digit,cut_at,zero_add,cut_at,u,v]
    exact binary (a.1 i) (a.1 (i+d))
  have h := count (x := z) small
    (by unfold z; rw [Nat.shiftRight_xor_distrib,cut_size,cut_size,Nat.xor_zero])
    (fun i => (item i).1)
  simp only [fun i => (item i).2, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum, h]
  rfl

variable [NeZero N]

theorem exact_value {n : ℕ} (x y : ℕ) (small : N < 65535)
    (a : ValidWord x N) (b : ValidWord y N)
    (bound : ∀ d : Fin N, d ≠ 0 → N ≤ dist x N d.val + dist y N d.val)
    (size : N+2=2*n) (hn : 2 ≤ n) : Bip.IsRamsey n (4*n-3) := by
  refine Bip.Pair.exact_value (signs a) (signs b) (rows a small) (rows b small)
    ?_ hn (by rw [Fintype.card_fin, size])
  intro d hd
  rw [Double.corr, sum_add_distrib, corr a small d, corr b small d]
  have := bound d hd
  omega

end Book.PackedPair

/-! ## Bip218 -/

/-!
# Two balanced words for n = 218

Each of the two certificates stores a periodic binary array twice, in
increasing order of significance and with one bit per 16-bit lane.
-/
namespace Book.Bip
set_option maxRecDepth 28000
set_option maxHeartbeats 24000000

private def p218 : ℕ := 0x10000000100000000000000000001000100000000000000010000000100010000000100010000000100000000000100000000000100000000000000010000000100010001000000000001000100010001000000000000000100000000000100000001000100000001000000010000000000000000000000010000000100010000000000000000000000010000000100000000000100000001000100000001000000010001000100000000000000000001000000010001000000000001000000010001000100010001000100000000000000000000000000010000000000000000000000010000000100000000000000010000000100000001000000010001000000010000000100010000000100000000000000010001000000010000000100010001000000010001000000000001000100000001000100010001000000010000000100000001000100010000000000010001000100000000000000010000000100000000000100000000000000010001000100000000000000000000000100010000000100010000000100000001000000010000000100010001000000010000000000000001000000000001000000000000000000010001000000000001000100000001000100000000000000000000000000010001000100000001000100000000000000000001000000000001000100000000000100000000000100010001000100010000000100010001000000000001000000000000000000000000000100000001000000000000000000010001000100010000000100010000000100010001000000010000000100010001000100010001000000010000000100000000000100010001000100000001000100000001000000010000000100000001000100010000000000010001000000010001000100010000000000010001000100000000000000010001000100000001000100000001000000000000000100000000000000010001000000000000000100000001000100010000000000000000000100010000000100010001000100010000000000010001000000000001000100010001000100010000000000010000000000010000000100010001000100000001000100010001000000010001000100010001000000000001000100000000000100010000000100010000000000000000000100010000000000000000000000000000000100000001000000000000000000010001000000000000000100000001000100000001000100000001000000000001000000000001000000000000000100000001000100010000000000010001000100010000000000000001000000000001000000010001000000010000000100000000000000000000000100000001000100000000000000000000000100000001000000000001000000010001000000010000000100010001000000000000000000010000000100010000000000010000000100010001000100010001000000000000000000000000000100000000000000000000000100000001000000000000000100000001000000010000000100010000000100000001000100000001000000000000000100010000000100000001000100010000000100010000000000010001000000010001000100010000000100000001000000010001000100000000000100010001000000000000000100000001000000000001000000000000000100010001000000000000000000000001000100000001000100000001000000010000000100000001000100010000000100000000000000010000000000010000000000000000000100010000000000010001000000010001000000000000000000000000000100010001000000010001000000000000000000010000000000010001000000000001000000000001000100010001000100000001000100010000000000010000000000000000000000000001000000010000000000000000000100010001000100000001000100000001000100010000000100000001000100010001000100010000000100000001000000000001000100010001000000010001000000010000000100000001000000010001000100000000000100010000000100010001000100000000000100010001000000000000000100010001000000010001000000010000000000000001000000000000000100010000000000000001000000010001000100000000000000000001000100000001000100010001000100000000000100010000000000010001000100010001000100000000000100000000000100000001000100010001000000010001000100010000000100010001000100010000000000010001000000000001000100000001000100000000000000000001000100000000000000000000
private def q218 : ℕ := 0x1000100010001000100000000000100000001000100000000000100010001000100000001000100010001000100000000000000000001000100000000000100000000000000000000000000010001000100000000000100010000000000000001000100000000000100010001000100010000000100000000000100000001000000000000000000010000000000000000000100000000000100010000000100000001000000000001000100010001000000000001000000010000000100000000000000000001000000000001000000010001000000010001000000010001000000010000000000010000000100000000000100010001000000000000000100010001000100000001000000010000000100000000000000000000000100000000000000010001000000000001000000000001000100010000000100000001000100010001000100000000000100000000000000000001000100000001000100010001000000000000000100000000000000000000000000010001000000000000000000010000000100010000000100000000000100000000000100010000000000000000000100000001000000010000000100010000000100010001000100010000000100010001000000000000000100000000000000010000000100000001000100000001000000000001000100010000000100000000000100010001000100010001000100010000000100000001000000000000000000010000000000000001000100000001000100000000000100010000000000010000000000000000000000000000000100010001000100010001000100000001000000000000000100010001000100010000000000010001000000010001000000000000000100000000000100010000000100010001000000000001000000010000000100000001000100000000000000000000000100010001000000000000000000000001000100010001000100000001000000000000000000000001000000010000000000010001000100000001000000000000000100000000000100010000000000000001000100010000000000010001000000010001000000010001000000010001000100010001000000000000000100000001000100000001000100010000000000000001000000000000000100010001000000010001000100010001000000010000000100010001000100010001000000000001000000010001000000000001000100010001000000010001000100010001000000000000000000010001000000000001000000000000000000000000000100010001000000000001000100000000000000010001000000000001000100010001000100000001000000000001000000010000000000000000000100000000000000000001000000000001000100000001000000010000000000010001000100010000000000010000000100000001000000000000000000010000000000010000000100010000000100010000000100010000000100000000000100000001000000000001000100010000000000000001000100010001000000010000000100000001000000000000000000000001000000000000000100010000000000010000000000010001000100000001000000010001000100010001000000000001000000000000000000010001000000010001000100010000000000000001000000000000000000000000000100010000000000000000000100000001000100000001000000000001000000000001000100000000000000000001000000010000000100000001000100000001000100010001000100000001000100010000000000000001000000000000000100000001000000010001000000010000000000010001000100000001000000000001000100010001000100010001000100000001000000010000000000000000000100000000000000010001000000010001000000000001000100000000000100000000000000000000000000000001000100010001000100010001000000010000000000000001000100010001000100000000000100010000000100010000000000000001000000000001000100000001000100010000000000010000000100000001000000010001000000000000000000000001000100010000000000000000000000010001000100010001000000010000000000000000000000010000000100000000000100010001000000010000000000000001000000000001000100000000000000010001000100000000000100010000000100010000000100010000000100010001000100010000000000000001000000010001000000010001000100000000000000010000000000000001000100010000000100010001000100010000000100000001

theorem value_218 : IsRamsey 218 869 := by
  apply PackedPair.exact_value (N := 434) p218 q218
  all_goals try unfold PackedPair.ValidWord
  all_goals decide +kernel

end Book.Bip

/-! ## Bip237 -/

namespace Book.Bip

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem through_237 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 237) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 217
  · exact through_217 n lo small
  have hh : 218 ≤ n := by omega
  interval_cases n
  · exact value_218
  · exact pow_two_mul (q := 109) (through_217 110 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 439 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 110) (through_217 111 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 443 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 111) (through_217 112 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 223 1 (by decide) (by decide)
  · exact pow_two_mul (q := 112) (through_217 113 (by decide) (by decide)) (by decide) 1
  · exact value_226
  · exact pow_two_mul (q := 113) (through_217 114 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 227 1 (by decide) (by decide)
  · exact pow_two_mul (q := 114) (through_217 115 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 229 1 (by decide) (by decide)
  · exact pow_two_mul (q := 115) (through_217 116 (by decide) (by decide)) (by decide) 1
  · exact half_prime_power 463 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 116) (through_217 117 (by decide) (by decide)) (by decide) 1
  · exact all_prime_power 233 1 (by decide) (by decide)
  · exact pow_two_mul (q := 117) (through_217 118 (by decide) (by decide)) (by decide) 1
  · exact of_prime_order 941 1 (by decide) (by decide) (by decide) (by decide)
  · exact pow_two_mul (q := 118) (through_217 119 (by decide) (by decide)) (by decide) 1

theorem odd_through_473 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 473) (odd : n % 2 = 1) :
    IsRamsey n (4*n-3) := by
  have t := through_237 (n/2+1) (by omega) (by omega)
  rw [show 4*(n/2+1)-3 = 4*(n/2)+1 by omega] at t
  have a := pow_two_mul (q := n/2) t (by omega) 1
  rwa [show 2^1 * (n/2) + 1 = n by omega, show 4*(2^1 * (n/2))+1 = 4*n-3 by omega] at a

end Book.Bip
