import BookRamsey

/-! ## BipGridMask -/

/-!
# Packed cyclic blocks for two sizes of groups

Each sign occupies the low bit of a 12-bit lane. For fewer than 4095
lanes, a mask followed by reduction modulo 4095 counts the negative
signs. Cyclic arrays of blocks use a second period, verified one block
at a time. The checks therefore concern only one pair of rows at a time.
-/
namespace Book.BipGrid
open Finset

set_option maxHeartbeats 3200000

def lane (w i : ℕ) := (w >>> (12*i)) % 4096
def bit (w i : ℕ) := (w >>> (12*i)) % 2
def value (w i : ℕ) := 1 - 2 * (bit w i : ℤ)
def segment (w s d : ℕ) := w >>> (12*(s*d))
def gram (n m u v : ℕ) := (n:ℤ) - 2 * (((((u ^^^ v) &&& m) % 4095) : ℕ) : ℤ)

structure Mask (n m : ℕ) : Prop where
  small : n < 4095
  end_word : m >>> (12*n) = 0
  ones : ∀ i : Fin n, lane m i.val = 1

private theorem accumulate (w n : ℕ) :
    ∃ k : ℕ, w = (w >>> (12*n)) + (∑ i : Fin n, lane w i.val) + 4095*k := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let t := w >>> (12*n)
    refine ⟨k+t/4096,?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 12]
    change w=t/4096 + ((∑ i : Fin n, lane w i.val)+t%4096) + _ 
    change w=t + (∑ i : Fin n, lane w i.val) + _ at h
    omega

variable {n m : ℕ}

theorem masked (h : Mask n m) (w : ℕ) (i : Fin n) :
    lane (w &&& m) i.val = bit w i.val := by
  have f := h.ones i
  unfold lane bit at *
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow (n := 12),f,Nat.and_one_is_mod]
  omega

theorem count (h : Mask n m) (w : ℕ) :
    (∑ i : Fin n, (bit w i.val : ℤ)) = (((w &&& m) % 4095 : ℕ):ℤ) := by
  have cap : (∑ i : Fin n, bit w i.val) ≤ n := by
    have t (i : Fin n) : bit w i.val ≤ 1 := by unfold bit; omega
    simpa using sum_le_sum (s := univ) fun i _ => t i
  obtain ⟨k,b⟩ := accumulate (w &&& m) n
  rw [Nat.shiftRight_and_distrib,h.end_word,Nat.and_zero] at b
  simp only [masked h] at b
  have e : (∑ i : Fin n, bit w i.val) = (w &&& m)%4095 := by
    have := h.small
    omega
  exact_mod_cast e

theorem values (w i : ℕ) : Sign (value w i) := by unfold Sign value bit; omega

theorem sum_zero (h : Mask n m) (w : ℕ) (e : 2*((w &&& m)%4095) = n) :
    (∑ i : Fin n, value w i.val) = 0 := by
  simp only [value,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← mul_sum,count h]
  omega

theorem products (h : Mask n m) (u v : ℕ) :
    (∑ i : Fin n, value u i.val * value v i.val) = gram n m u v := by
  have f (i : Fin n) : value u i.val * value v i.val = 1 - 2 * (bit (u ^^^ v) i.val : ℤ) := by
    have t : bit (u ^^^ v) i.val = bit u i.val ^^^ bit v i.val := by
      unfold bit
      rw [Nat.shiftRight_xor_distrib]
      exact Nat.xor_mod_two_pow (n:=1)
    unfold value
    rw [t]
    rcases (show bit u i.val = 0 ∨ bit u i.val = 1 by unfold bit; omega) with a|a <;>
      rcases (show bit v i.val = 0 ∨ bit v i.val = 1 by unfold bit; omega) with b|b <;>
      rw [a,b] <;> decide
  simp only [f,gram,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← mul_sum,count h]

private theorem within (w s d j : ℕ) :
    value (segment w s d) j = value w (j + s*d) := by
  unfold value bit segment
  rw [← Nat.shiftRight_add,Nat.add_comm j,Nat.mul_add]

variable {a s : ℕ}

theorem block_products (h : Mask (a*s) m) (u v : ℕ) :
    (∑ d : Fin a, ∑ j : Fin s, value (segment u s d.val) j.val *
      value (segment v s d.val) j.val) = gram (a*s) m u v := by
  have t := Equiv.sum_comp (finProdFinEquiv (m:=a) (n:=s))
    (fun i => value u i.val * value v i.val)
  rw [Fintype.sum_prod_type,products h] at t
  simp only [within]
  exact t


theorem translate (h : Mask s m) (w : ℕ)
    (e : ∀ k : Fin a, (segment w s (a+k.val) &&& m) = (segment w s k.val &&& m))
    (d r : Fin a) (j : Fin s) :
    value (segment (segment w s d.val) s r.val) j.val =
      value (segment w s (r+d).val) j.val := by
  have f : segment (segment w s d.val) s r.val = segment w s (r.val+d.val) := by
    unfold segment
    rw [← Nat.shiftRight_add,Nat.add_comm r.val,Nat.mul_add,Nat.mul_add]
  rw [f]
  rcases lt_or_ge (r.val+d.val) a with l|l
  · change _ = value (segment w s ((r.val+d.val)%a)) j.val
    rw [Nat.mod_eq_of_lt l]
  have c : r.val+d.val=a+(r+d).val := by
    change r.val+d.val=a+(r.val+d.val)%a
    rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [c]
  unfold value
  rw [← masked h _ j,e,masked h]

end Book.BipGrid

/-! ## BipGrid -/

/-!
# A symmetric construction with groups of two different sizes

The first a groups have size s. Their mutual blocks are a cyclic table
G(j-i). The remaining b groups have size t. All other blocks are outer
products of balanced sign vectors from three arrays D, U and V.
-/
namespace Book.BipGrid
open Finset

set_option maxHeartbeats 3200000

variable {a b s t : ℕ}

structure Table (a b s t : ℕ) where
  ma : ℕ
  mb : ℕ
  ms : ℕ
  mt : ℕ
  mc : ℕ
  G : Fin s → ℕ
  D : Fin b → ℕ
  U : Fin a → ℕ
  V : Fin b → ℕ
  Dt : Fin s → ℕ
  Ut : Fin t → ℕ
  Vt : Fin t → ℕ

variable (p : Table a b s t) [NeZero a]

def core (d : Fin a) (x y : Fin s) := value (segment (p.G x) s d.val) y.val

def D (j : Fin b) (x : Fin s) := value (p.D j) x.val
def U (i : Fin a) (y : Fin t) := value (p.U i) y.val
def V (j : Fin b) (y : Fin t) := value (p.V j) y.val

def Across (d : Fin a) := ∀ x y, d ≠ 0 →
  gram (a*s) p.mc (p.G x) (segment (p.G y) s d.val) = 0
def Reversed (d : Fin a) := ∀ x y, core p d x y = core p (-d) y x
def Cross (d : Fin a) := ∀ x j, gram s p.ms (segment (p.G x) s d.val) (p.D j) = 0

structure Checks : Prop where
  ma : Mask a p.ma
  mb : Mask b p.mb
  ms : Mask s p.ms
  mt : Mask t p.mt
  mc : Mask (a*s) p.mc
  period : ∀ x (d : Fin a), (segment (p.G x) s (a+d.val) &&& p.ms) =
    (segment (p.G x) s d.val &&& p.ms)
  dualD : ∀ j x, D p j x = value (p.Dt x) j.val
  dualU : ∀ i y, U p i y = value (p.Ut y) i.val
  dualV : ∀ j y, V p j y = value (p.Vt y) j.val
  balG : ∀ x (d : Fin a), 2*((segment (p.G x) s d.val &&& p.ms)%4095) = s
  balD : ∀ j, 2*((p.D j &&& p.ms)%4095) = s
  balU : ∀ i, 2*((p.U i &&& p.mt)%4095) = t
  balV : ∀ j, 2*((p.V j &&& p.mt)%4095) = t
  gramD : ∀ j k, gram s p.ms (p.D j) (p.D k) = if j=k then (s:ℤ) else 0
  gramU : ∀ i k, gram t p.mt (p.U i) (p.U k) = if i=k then (t:ℤ) else 0
  gramV : ∀ j k, gram t p.mt (p.V j) (p.V k) = if j=k then (t:ℤ) else 0
  gramUV : ∀ i j, gram t p.mt (p.U i) (p.V j) = 0
  gramGD : ∀ d, Cross p d
  diag : ∀ x, core p 0 x x = -1
  swap : ∀ d, Reversed p d
  across : ∀ d, Across p d
  small : ∀ x y, x ≠ y → gram (a*s) p.mc (p.G x) (p.G y) +
    gram b p.mb (p.Dt x) (p.Dt y) * t ≤ 0
  large : ∀ x y, x ≠ y → gram a p.ma (p.Ut x) (p.Ut y) * s +
    gram b p.mb (p.Vt x) (p.Vt y) * t ≤ 0

abbrev Vertex (a b s t : ℕ) := (Fin a × Fin s) ⊕ (Fin b × Fin t)

def board : Vertex a b s t → Vertex a b s t → ℤ
  | .inl x, .inl y => core p (y.1-x.1) x.2 y.2
  | .inl x, .inr y => D p y.1 x.2 * U p x.1 y.2
  | .inr y, .inl x => U p x.1 y.2 * D p y.1 x.2
  | .inr x, .inr y => -(V p y.1 x.2 * V p x.1 y.2)

variable {p}

namespace Checks
variable (h : Checks p)
include h

theorem symmetric (x y : Vertex a b s t) : board p x y = board p y x := by
  rcases x with ⟨i,x⟩|⟨i,x⟩ <;> rcases y with ⟨j,y⟩|⟨j,y⟩
  · simpa only [board,neg_sub] using h.swap (j-i) x y
  · exact mul_comm _ _
  · exact mul_comm _ _
  · exact congrArg Neg.neg (mul_comm _ _)

theorem diagonal (x : Vertex a b s t) : board p x x = -1 := by
  rcases x with ⟨i,x⟩|⟨i,x⟩
  · simp only [board,sub_self,h.diag]
  · have z : Sign (V p i x) := values _ _
    rcases z with z|z <;> simp [board,z]

omit h in
private theorem sign_prod {x y : ℤ} (u : Sign x) (v : Sign y) : Sign (x*y) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> unfold Sign <;> decide

omit h [NeZero a] in
theorem signs (p : Table a b s t) (x y : Vertex a b s t) : Sign (board p x y) := by
  rcases x with ⟨i,x⟩|⟨i,x⟩ <;> rcases y with ⟨j,y⟩|⟨j,y⟩
  · exact values _ _
  · exact sign_prod (values _ _) (values _ _)
  · exact sign_prod (values _ _) (values _ _)
  · rw [board,← neg_one_mul]
    exact sign_prod (Or.inl rfl) (sign_prod (values _ _) (values _ _))

theorem balanced (v : Vertex a b s t) : row (board p) v = 0 := by
  unfold row
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have g (d : Fin a) (x : Fin s) : (∑ z, core p d x z) = 0 := sum_zero h.ms _ (h.balG x d)
  have e (j : Fin b) : (∑ z, D p j z) = 0 := sum_zero h.ms _ (h.balD j)
  have f (i : Fin a) : (∑ z, U p i z) = 0 := sum_zero h.mt _ (h.balU i)
  have w (j : Fin b) : (∑ z, V p j z) = 0 := sum_zero h.mt _ (h.balV j)
  rcases v with ⟨i,x⟩|⟨i,x⟩
  · simp only [board,← mul_sum,g,f,mul_zero,sum_const_zero,add_zero]
  · simp only [board,sum_neg_distrib,← mul_sum,e,w,mul_zero,neg_zero,sum_const_zero,add_zero]

omit h in
private theorem factor {A : Type} [Fintype A] (f g : A → ℤ) (x y : ℤ) :
    (∑ z, x*f z * (y*g z)) = x*y * (∑ z, f z*g z) := by
  rw [mul_sum]
  exact sum_congr rfl fun z _ => mul_mul_mul_comm x (f z) y (g z)

theorem cyclic (i j : Fin a) (x y : Fin s) :
    (∑ k : Fin a, ∑ z, core p (k-i) x z * core p (k-j) y z) =
      gram (a*s) p.mc (p.G x) (segment (p.G y) s (i-j).val) := by
  have e := Equiv.sum_comp (Equiv.addRight (-i))
    (fun r : Fin a => ∑ z, core p r x z * core p (r+(i-j)) y z)
  change (∑ k : Fin a, ∑ z, core p (k+ -i) x z * core p (k+ -i+(i-j)) y z) = _ at e
  have shift (k : Fin a) : k-i+(i-j) = k-j := by abel
  simp only [← sub_eq_add_neg,shift] at e
  rw [e,← block_products h.mc]
  simp only [core,translate h.ms _ (h.period y)]

theorem pairS (i j : Fin a) (x y : Fin s) (ne : (i,x) ≠ (j,y)) :
    dot (board p) (.inl (i,x)) (.inl (j,y)) ≤ 0 := by
  have g (k : Fin b) : (∑ z, D p k x * U p i z * (D p k y * U p j z)) =
      D p k x * D p k y * (if i=j then (t:ℤ) else 0) := by
    rw [factor (U p i) (U p j)]
    unfold U
    rw [products h.mt,h.gramU]
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [board,h.cyclic,g,← sum_mul]
  simp only [h.dualD,products h.mb]
  by_cases e : i=j
  · subst j
    have diff : x ≠ y := fun z => ne (by rw [z])
    simpa only [sub_self,Fin.val_zero,segment,Nat.mul_zero,Nat.shiftRight_zero,↓reduceIte]
      using h.small x y diff
  · simp only [e,↓reduceIte,mul_zero,add_zero]
    exact le_of_eq (h.across (i-j) x y (sub_ne_zero.mpr e))

theorem pairT (i j : Fin b) (x y : Fin t) (ne : (i,x) ≠ (j,y)) :
    dot (board p) (.inr (i,x)) (.inr (j,y)) ≤ 0 := by
  have l (k : Fin a) : (∑ z, U p k x * D p i z * (U p k y * D p j z)) =
      U p k x * U p k y * (if i=j then (s:ℤ) else 0) := by
    rw [factor (D p i) (D p j)]
    unfold D
    rw [products h.ms,h.gramD]
  have r (k : Fin b) : (∑ z, V p k x * V p i z * (V p k y * V p j z)) =
      V p k x * V p k y * (if i=j then (t:ℤ) else 0) := by
    rw [factor (V p i) (V p j)]
    unfold V
    rw [products h.mt,h.gramV]
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [board,neg_mul_neg,l,r,← sum_mul]
  simp only [h.dualU,h.dualV,products h.ma,products h.mb]
  by_cases e : i=j
  · subst j
    have diff : x ≠ y := fun z => ne (by rw [z])
    simpa only [↓reduceIte] using h.large x y diff
  · simp [e]

theorem mixed (i : Fin a) (x : Fin s) (j : Fin b) (y : Fin t) :
    dot (board p) (.inl (i,x)) (.inr (j,y)) = 0 := by
  have l (k : Fin a) : (∑ z, core p (k-i) x z * (U p k y * D p j z)) = 0 := by
    have e := factor (core p (k-i) x) (D p j) 1 (U p k y)
    simp only [one_mul] at e
    rw [e]
    unfold core D
    rw [products h.ms,h.gramGD (k-i) x j,mul_zero]
  have r (k : Fin b) : (∑ z, D p k x * U p i z * (V p k y * V p j z)) = 0 := by
    rw [factor (U p i) (V p j)]
    unfold U V
    rw [products h.mt,h.gramUV,mul_zero]
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [board,mul_neg,sum_neg_distrib,l,r,neg_zero,sum_const_zero,add_zero]

theorem off (x y : Vertex a b s t) (ne : x ≠ y) : dot (board p) x y ≤ 0 := by
  rcases x with ⟨i,x⟩|⟨i,x⟩ <;> rcases y with ⟨j,y⟩|⟨j,y⟩
  · exact h.pairS i j x y (fun e => ne (congrArg Sum.inl e))
  · exact le_of_eq (h.mixed i x j y)
  · have e (w z : Vertex a b s t) : dot (board p) w z = dot (board p) z w :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    exact le_of_eq (h.mixed j y i x)
  · exact h.pairT i j x y (fun e => ne (congrArg Sum.inr e))

theorem witnessGrid {q : ℕ} (size : a*s+b*t=4*q) : KLift.Witness q :=
  ⟨Vertex a b s t,inferInstance,board p,by simpa [Vertex] using size,
    ⟨⟨h.symmetric,signs p⟩,h.balanced,h.off⟩⟩

theorem book {n : ℕ} (hn : 3 ≤ n) (he : n ≠ 6) (size : a*s+b*t+4=4*n) :
    IsBookRamsey (n-2) n (4*n-3) := by
  have v : Valid (board p) := ⟨h.symmetric,fun i j _ => signs _ i j⟩
  have c : Fintype.card (Vertex a b s t) + 4 = 4*n := by simpa [Vertex] using size
  refine ⟨gap_two_upper n hn he,fun m hm => ?_⟩
  apply Book.witness v _ _ (by omega)
  · intro x y hxy ht
    have f := four_pages v hxy ht
    rw [h.balanced,h.balanced,h.diagonal,h.diagonal] at f
    have d := h.off x y hxy
    omega
  · intro x y hxy ht
    have f := four_pages v hxy ht
    rw [h.balanced,h.balanced,h.diagonal,h.diagonal] at f
    have d := h.off x y hxy
    omega

end Checks
end Book.BipGrid
