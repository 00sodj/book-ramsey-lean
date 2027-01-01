import BookRamsey
import BookFactorFive
import BookTwins

/-! ## BipQuarticMultiplier -/

/-!
# Extending a skew multiplier to odd quartic characters

Two Hadamard matrices A and B are anti-amicable. Each is amicable
with the same balanced sign matrix C. Using A and B for the two
coordinates of an odd quartic character gives a multiplier valid
over all finite fields of order five modulo eight.
-/

namespace Book.BipQuarticMultiplier
open Finset Quartic TwinQuartic BipMultiplier Fin.CommRing

variable {X : Type} [Fintype X] {A B C : X → X → ℤ}

structure Data (A B C : X → X → ℤ) : Prop where
  fst : Side A C
  snd : Side B C
  anti : ∀ i j, cross A B i j + cross B A i j = 0

def blend (A B C : X → X → ℤ) (u : U) (i j : X) : ℤ :=
  R u * A i j + I u * B i j + D u * C i j

private theorem scalar_sign {a b c : ℤ} (h : Sign a) (g : Sign b) (e : Sign c) :
    ∀ u : U, Sign (R u * a + I u * b + D u * c) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> rcases e with rfl|rfl <;>
    unfold Sign <;> decide +kernel

theorem full (z : Data A B C) (u : U) : Bip.Full (blend A B C u) :=
  fun i j => scalar_sign (z.fst.had.sign i j) (z.snd.had.sign i j) (z.fst.full i j) u

private theorem negs : ∀ a : U, R (-a) = -R a ∧ I (-a) = -I a ∧ D (-a) = D a := by
  decide +kernel

private theorem point (a b : U) (p q r s t u : ℤ) :
    (R a*p + I a*q + D a*r) * (R b*s + I b*t + D b*u) +
    (R (-b)*p + I (-b)*q + D (-b)*r) * (R (-a)*s + I (-a)*t + D (-a)*u) =
    (2*R a*R b)*(p*s) + (2*I a*I b)*(q*t) +
    (R a*I b+I a*R b)*(p*t+q*s) +
    (R a*D b-R b*D a)*(p*u-r*s) +
    (I a*D b-I b*D a)*(q*u-r*t) + (2*D a*D b)*(r*u) := by
  obtain ⟨f,g,h⟩ := negs a
  obtain ⟨x,y,z⟩ := negs b
  rw [f,g,h,x,y,z]
  ring

theorem paired (z : Data A B C) (a b : U) (i j : X) :
    cross (blend A B C a) (blend A B C b) i j +
    cross (blend A B C (-b)) (blend A B C (-a)) i j =
    (2*R a*R b) * dot A i j + (2*I a*I b) * dot B i j +
    (2*D a*D b) * dot C i j := by
  have eq :
      cross (blend A B C a) (blend A B C b) i j +
      cross (blend A B C (-b)) (blend A B C (-a)) i j =
      (2*R a*R b) * dot A i j + (2*I a*I b) * dot B i j +
      (R a*I b+I a*R b)*(cross A B i j+cross B A i j) +
      (R a*D b-R b*D a)*(cross A C i j-cross C A i j) +
      (I a*D b-I b*D a)*(cross B C i j-cross C B i j) +
      (2*D a*D b) * dot C i j := by
    unfold cross dot blend
    rw [← sum_add_distrib]
    simp only [point, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [eq,z.anti,z.fst.commute,z.snd.commute,sub_self,sub_self]
  ring

private theorem nonpos_pair [DecidableEq X] (z : Data A B C) (a b : U) (i j : X)
    (ne : i ≠ j ∨ a ≠ 0 ∨ b ≠ 0) :
    cross (blend A B C a) (blend A B C b) i j +
    cross (blend A B C (-b)) (blend A B C (-a)) i j ≤
    (if i = j then 2 * (Fintype.card X : ℤ) else 0) * W a b := by
  rw [paired z]
  by_cases h : i=j
  · subst j
    have d : D a * D b = 0 := by
      rcases ne with n|n|n
      · exact (n rfl).elim
      · simp [D,n]
      · simp [D,n]
    have hA : Bip.Full A := z.fst.had.sign
    have hB : Bip.Full B := z.snd.had.sign
    rw [hA.diag,hB.diag,mul_assoc 2 (D a),d,ite_eq_left rfl,W]
    exact le_of_eq (by ring)
  · have dn : 0 ≤ 2 * D a * D b := by
      have c : ∀ v, 0 ≤ D v := by decide +kernel
      exact mul_nonneg (mul_nonneg (by decide) (c a)) (c b)
    rw [ite_eq_right h,z.fst.had.ortho _ _ h,z.snd.had.ortho _ _ h]
    simpa using mul_nonpos_of_nonneg_of_nonpos dn (z.fst.good.off i j h)

variable {F : Type} [Field F] [Fintype F] {c : F → U}

def array (c : F → U) (A B C : X → X → ℤ) (s t : F × X) : ℤ :=
  blend A B C (c (s.1 + t.1)) s.2 t.2

theorem balanced (h : OddChar c) (z : Data A B C) (x : F) (i : X) :
    row (array c A B C) (x,i) = 0 := by
  classical
  have t (j : X) : (∑ y, blend A B C (c (x+y)) i j) = C i j := by
    have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => blend A B C (c y) i j)
    change (∑ y, blend A B C (c (x+y)) i j) = (∑ y, blend A B C (c y) i j) at e
    rw [e]
    simp only [blend,sum_add_distrib,← sum_mul,h.sums.1,h.sums.2.1,h.sumD,zero_mul,
      one_mul,zero_add]
  unfold row
  rw [Fintype.sum_prod_type,sum_comm]
  change (∑ j, ∑ y, blend A B C (c (x+y)) i j) = 0
  simp only [t]
  exact z.fst.good.rows i

private theorem shift (h : OddChar c) (z : Data A B C) (t : F) (i j : X)
    (ne : i ≠ j ∨ t ≠ 0) :
    (∑ x, cross (blend A B C (c x)) (blend A B C (c (x+t))) i j) ≤ 0 := by
  classical
  let p (a b : U) := cross (blend A B C a) (blend A B C b) i j
  have eq : (∑ x, p (c x) (c (x+t))) = (∑ x, p (-c (x+t)) (-c x)) := by
    rw [← (Equiv.subLeft (-t)).sum_comp (fun x => p (c x) (c (x+t)))]
    apply sum_congr rfl
    intro x _
    change p (c (-t-x)) (c (-t-x+t)) = _
    rw [show -t-x = -(x+t) by abel,show -(x+t)+t = -x by abel,h.neg,h.neg]
  have twice : (∑ x, p (c x) (c (x+t))) + (∑ x, p (c x) (c (x+t))) ≤
      (if i=j then 2*(Fintype.card X : ℤ) else 0) * ∑ x, W (c x) (c (x+t)) := by
    conv_lhs => rhs; rw [eq]
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro x _
    apply nonpos_pair z
    rcases ne with u|u
    · exact Or.inl u
    right
    by_cases a : x=0
    · exact Or.inr (h.nz _ (by rwa [a,zero_add]))
    · exact Or.inl (h.nz _ a)
  change (∑ x, p (c x) (c (x+t))) ≤ 0
  by_cases e : i=j
  · have ht := ne.resolve_left (not_not.mpr e)
    rw [ite_eq_left e,h.sumW t,h.at_zero t,ite_eq_right ht,mul_zero] at twice
    omega
  · rw [ite_eq_right e,zero_mul] at twice
    omega

theorem good (h : OddChar c) (z : Data A B C) : Bip.Good (array c A B C) := by
  refine ⟨fun s => balanced h z s.1 s.2,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ ne
  have hn : i ≠ j ∨ y-x ≠ 0 := by
    by_cases e : i=j
    · exact Or.inr fun a => ne (by rw [sub_eq_zero.mp a,e])
    exact Or.inl e
  have u := shift h z (y-x) i j hn
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun t =>
    cross (blend A B C (c t)) (blend A B C (c (t+(y-x)))) i j)] at u
  unfold dot
  rw [Fintype.sum_prod_type]
  simpa only [array,cross,show ∀ t, (Equiv.addLeft x) t = x+t from fun _ => rfl,
    show ∀ t, x+t+(y-x) = y+t from
    fun t => by abel] using u

theorem lift (h : OddChar c) (z : Data A B C) (zt : Data (Bip.tr A) (Bip.tr B) (Bip.tr C))
    {u : ℕ} (size : Fintype.card X = 4*u) (hu : 0 < u) :
    Bip.IsRamsey (u*Fintype.card F+1) (4*(u*Fintype.card F)+1) := by
  have pos := Nat.mul_pos hu (Fintype.card_pos (α := F))
  have tr : Bip.tr (array c A B C) = array c (Bip.tr A) (Bip.tr B) (Bip.tr C) := by
    funext s t
    unfold Bip.tr array blend
    rw [add_comm t.1]
  rw [show 4*(u*Fintype.card F)+1 = 4*(u*Fintype.card F+1)-3 by omega]
  refine Bip.exact_of_good (A := array c A B C) (fun s t => full z _ _ _)
    (good h z) (by rw [tr]; exact good h zt) (by omega) ?_
  rw [Fintype.card_prod,size]
  ring

theorem prime_power (z : Data A B C) (zt : Data (Bip.tr A) (Bip.tr B) (Bip.tr C))
    {u : ℕ} (size : Fintype.card X = 4*u) (hu : 0 < u)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e%8=5) :
    Bip.IsRamsey (u*p^e+1) (4*(u*p^e)+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨f,h,_⟩ := odd_exists_field (GaloisField p e) (by rw [card,hq])
  rw [← card]
  exact lift h z zt size hu

end Book.BipQuarticMultiplier

/-! ## BipQuarticPacked -/

/-!
# Byte-lane checks for quartic multipliers

Each of the three sign matrices is represented by one integer per row.
The same checks apply to the transposed rows. Only row distances and
column consistency remain to be checked in a concrete instance.
-/
namespace Book.BipQuarticMultiplier.Packed
open Finset BipMultiplier Wide

variable {n : ℕ}

def matrix (w : Fin n → ℕ) (i j : Fin n) := bitSign (w i) j
def distance (u v : ℕ) := (u ^^^ v) % 255
def Valid (w : Fin n → ℕ) : Prop :=
  (∀ i, w i >>> (8*n) = 0) ∧ (∀ i j : Fin n, digit (w i) j.val ≤ 1)
def Orthogonal (w : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j → 2 * distance (w i) (w j) = n
def Balanced (w : Fin n → ℕ) : Prop :=
  (∀ i, 2 * (w i % 255) = n) ∧ (∀ i j, i ≠ j → n ≤ 2 * distance (w i) (w j))
def Pair (w z : Fin n → ℕ) : Prop :=
  ∀ i j, distance (w i) (z j) = distance (z i) (w j)
def Anti (w z : Fin n → ℕ) : Prop :=
  ∀ i j, distance (w i) (z j) + distance (z i) (w j) = n
def Trans (w z : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, digit (w j) i.val = digit (z i) j.val

variable {a b c : Fin n → ℕ}

theorem full (v : Valid a) : Bip.Full (matrix a) := by
  intro i j
  have h := v.2 i j
  unfold matrix bitSign Sign
  omega

theorem gram (sm : n < 255) (v : Valid a) (w : Valid b) (i j : Fin n) :
    cross (matrix a) (matrix b) i j = (n : ℤ) - 2 * (distance (a i) (b j) : ℤ) :=
  bitSign_gram sm (v.1 i) (w.1 j) (v.2 i) (w.2 j)

theorem side (sm : n < 255) (v : Valid a) (w : Valid c)
    (h : Orthogonal a) (g : Balanced c) (p : Pair a c) :
    Side (matrix a) (matrix c) := by
  refine ⟨⟨full v,?_⟩,full w,⟨?_,?_⟩,?_⟩
  · intro i j ne
    have t := h i j ne
    change cross (matrix a) (matrix a) i j = 0
    rw [gram sm v v]
    omega
  · intro i
    have t := Wide.count sm (w.1 i) (w.2 i)
    have e := g.1 i
    simp only [row,matrix,bitSign,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← mul_sum,t]
    omega
  · intro i j ne
    have e := g.2 i j ne
    change cross (matrix c) (matrix c) i j ≤ 0
    rw [gram sm w w]
    omega
  · intro i j
    rw [gram sm v w,gram sm w v,p i j]

theorem check (sm : n < 255) (v : Valid a) (w : Valid b) (u : Valid c)
    (h : Orthogonal a) (k : Orthogonal b) (g : Balanced c)
    (p : Pair a c) (q : Pair b c) (t : Anti a b) :
    Data (matrix a) (matrix b) (matrix c) := by
  refine ⟨side sm v u h g p,side sm w u k g q,?_⟩
  intro i j
  have e := t i j
  rw [gram sm v w,gram sm w v]
  omega

theorem transpose (h : Trans a b) : Bip.tr (matrix a) = matrix b := by
  funext i j
  unfold Bip.tr matrix bitSign
  rw [h i j]

end Book.BipQuarticMultiplier.Packed
