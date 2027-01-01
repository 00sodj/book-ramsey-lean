import BookRamsey

/-! ## BipLabel8 -/

/-!
# Cyclic arrays of signed labels

A row is a list of n balanced sign vectors selected by byte-sized labels.
Bits 0 through 4 select the vector, bit 5 selects its sign. The local
Gram matrix is the signed equality test. A word contains two periods so
a shift can be checked by one right shift of the whole word.
-/
namespace Book.BipLabel8
open Finset Wide

abbrev Label := Fin 64
def tag (w i : ℕ) : Label := ⟨(w >>> (8*i)) % 64,by omega⟩
def low (w : ℕ) := w ||| (w >>> 1) ||| (w >>> 2) ||| (w >>> 3) ||| (w >>> 4)
def high (w : ℕ) := low w ||| (w >>> 5)
def pop (m w : ℕ) := (w &&& m) % 255
def score (a b : Label) : ℤ :=
  1 - 2 * ((high (a.val ^^^ b.val) % 2 : ℕ) : ℤ) + ((low (a.val ^^^ b.val) % 2 : ℕ) : ℤ)

variable {n : ℕ}
structure Mask (m n : ℕ) : Prop where
  small : n < 255
  size : m >>> (8*n) = 0
  lanes : ∀ i : Fin n, digit m i.val = 1

private theorem count {m : ℕ} (h : Mask m n) (w : ℕ) :
    (∑ i : Fin n, (((w >>> (8*i.val))%2 : ℕ) : ℤ)) = (pop m w : ℤ) := by
  have t (i : Fin n) : digit (w &&& m) i.val = (w >>> (8*i.val))%2 := by
    have e := h.lanes i
    unfold digit at e ⊢
    rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow (n:=8),e,Nat.and_one_is_mod]
    omega
  have c := Wide.count (x := w &&& m) h.small
    (by rw [Nat.shiftRight_and_distrib,h.size,Nat.and_zero])
    (fun i => by rw [t]; omega)
  simp only [t] at c
  exact c

private theorem swap_shift (w k s : ℕ) :
    w >>> k >>> s = w >>> s >>> k := by
  rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm]

private theorem shift_low (w s : ℕ) : low w >>> s = low (w >>> s) := by
  unfold low
  simp only [Nat.shiftRight_or_distrib,swap_shift w 1 s,swap_shift w 2 s,
    swap_shift w 3 s,swap_shift w 4 s]

private theorem shift_high (w s : ℕ) : high w >>> s = high (w >>> s) := by
  unfold high
  rw [Nat.shiftRight_or_distrib,shift_low,swap_shift w 5 s]

private theorem mod_low (w : ℕ) : low (w%64) % 2 = low w % 2 := by
  unfold low
  simp only [Nat.or_mod_two_pow (n:=1)]
  rw [show w%64%2^1 = w%2^1 by omega,
      show ((w%64) >>> 1)%2^1 = (w >>> 1)%2^1 by simp only [Nat.shiftRight_eq_div_pow]; omega,
      show ((w%64) >>> 2)%2^1 = (w >>> 2)%2^1 by simp only [Nat.shiftRight_eq_div_pow]; omega,
      show ((w%64) >>> 3)%2^1 = (w >>> 3)%2^1 by simp only [Nat.shiftRight_eq_div_pow]; omega,
      show ((w%64) >>> 4)%2^1 = (w >>> 4)%2^1 by simp only [Nat.shiftRight_eq_div_pow]; omega]

private theorem mod_high (w : ℕ) : high (w%64) % 2 = high w % 2 := by
  unfold high
  rw [Nat.or_mod_two_pow (n:=1),Nat.or_mod_two_pow (a:=low w) (n:=1),mod_low]
  congr 1
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem lane_score (u v i : ℕ) :
    score (tag u i) (tag v i) =
    1 - 2*(((high (u ^^^ v) >>> (8*i)) % 2 : ℕ) : ℤ) +
      (((low (u ^^^ v) >>> (8*i)) % 2 : ℕ) : ℤ) := by
  unfold score tag
  dsimp only
  rw [← Nat.xor_mod_two_pow (n:=6),mod_high,mod_low,shift_high,shift_low,
    Nat.shiftRight_xor_distrib]

theorem compare_labels {m : ℕ} (h : Mask m n) (u v : ℕ) :
    (∑ i : Fin n, score (tag u i.val) (tag v i.val)) =
      (n : ℤ) - 2*(pop m (high (u ^^^ v)) : ℤ) + (pop m (low (u ^^^ v)) : ℤ) := by
  simp only [lane_score,sum_add_distrib,sum_sub_distrib,← mul_sum,count h,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

variable {X : Type} [Fintype X]
structure Local (ok : Label → Prop) (K : Label → X → ℤ) : Prop where
  signs : ∀ a x, Sign (K a x)
  balanced : ∀ a, ∑ x, K a x = 0
  gram : ∀ a b, ok a → ok b → (∑ x, K a x * K b x) = (Fintype.card X : ℤ) * score a b

def Period (n : ℕ) (p : X → ℕ) : Prop :=
  ∀ x (t : Fin (2*n)), tag (p x) t.val = tag (p x) (t.val % n)
def Used (n : ℕ) (ok : Label → Prop) (p : X → ℕ) : Prop :=
  ∀ x (t : Fin n), ok (tag (p x) t.val)
def Test (n m : ℕ) (p : X → ℕ) : Prop :=
  ∀ (d : Fin n) x y, d.val ≠ 0 ∨ x ≠ y →
    let w := p x ^^^ (p y >>> (8*d.val))
    n + pop m (low w) ≤ 2 * pop m (high w)

variable [NeZero n] {m : ℕ} {p q : X → ℕ} {ok : Label → Prop} {K : Label → X → ℤ}

def array (n : ℕ) [NeZero n] (K : Label → X → ℤ) (p : X → ℕ)
    (i j : Fin n × X) := K (tag (p i.2) (i.1+j.1).val) j.2

omit [Fintype X] [NeZero n] in
private theorem moved (r : Period n p) (x : X) (d t : Fin n) :
    tag (p x) (t+d).val = tag (p x >>> (8*d.val)) t.val := by
  have h := r x ⟨d.val+t.val,by omega⟩
  change tag (p x) (d.val+t.val) = tag (p x) ((d.val+t.val)%n) at h
  rw [Nat.add_comm d.val] at h
  change tag (p x) ((t.val+d.val)%n) = _
  rw [← h,Nat.add_comm t.val]
  apply Fin.ext
  simp only [tag,Nat.mul_add,Nat.shiftRight_add]

theorem good (h : Mask m n) (b : Local ok K)
    (r : Period n p) (u : Used n ok p) (test : Test n m p) :
    Bip.Good (array n K p) := by
  constructor
  · rintro ⟨i,x⟩
    rw [row,Fintype.sum_prod_type]
    simp only [array,b.balanced,sum_const_zero]
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  let d := j-i
  have diff : d.val ≠ 0 ∨ x ≠ y := by
    by_cases e : x=y
    · left
      intro a
      have z : j-i=0 := Fin.ext a
      exact ne (by rw [sub_eq_zero.mp z,e])
    exact Or.inr e
  have comp := compare_labels h (p x) (p y >>> (8*d.val))
  have bound := test d x y diff
  dsimp only at bound
  have nonpos : (∑ t : Fin n, score (tag (p x) t.val) (tag (p y >>> (8*d.val)) t.val)) ≤ 0 :=
    by omega
  have step (t : Fin n) :
      (∑ z, array n K p (i,x) (t,z) * array n K p (j,y) (t,z)) =
      (Fintype.card X : ℤ) *
        score (tag (p x) (i+t).val) (tag (p y >>> (8*d.val)) (i+t).val) := by
    have g := b.gram _ _ (u x (i+t)) (u y (j+t))
    have a : i+t+d = j+t := by unfold d; abel
    rw [← moved r y d (i+t),a]
    exact g
  unfold dot
  rw [Fintype.sum_prod_type]
  simp only [step,← mul_sum]
  have e := Equiv.sum_comp (Equiv.addLeft i)
    (fun t => score (tag (p x) t.val) (tag (p y >>> (8*d.val)) t.val))
  change (∑ t, score (tag (p x) (i+t).val) (tag (p y >>> (8*d.val)) (i+t).val)) = _ at e
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (by omega) nonpos

theorem lift (h : Mask m n) (b : Local ok K)
    (r : Period n p) (u : Used n ok p) (test : Test n m p)
    (s : Period n q) (v : Used n ok q) (test' : Test n m q)
    (tr : ∀ (d : Fin n) x y, K (tag (p x) d.val) y = K (tag (q y) d.val) x)
    {k : ℕ} (lo : 2 ≤ k) (size : n*Fintype.card X + 4 = 4*k) :
    Bip.IsRamsey k (4*k-3) := by
  have e : Bip.tr (array n K p) = array n K q := by
    funext i j
    unfold Bip.tr array
    rw [add_comm j.1,tr]
  refine Bip.exact_of_good (A := array n K p) (fun _ _ => b.signs _ _) (good h b r u test)
    (by rw [e]; exact good h b s v test') lo ?_
  rw [Fintype.card_prod,Fintype.card_fin,size]

end Book.BipLabel8
