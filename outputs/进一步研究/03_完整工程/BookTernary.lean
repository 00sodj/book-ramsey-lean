import BookRamsey
import BookKiyasu

/-! ## KiyasuDesign -/

/-!
# Two ternary arrays in the four-coordinate marked frame

For each of the two arrays the three input words have coefficients
in {0,1,-1}. Two words are even. The third occurs twice in each
row, with the argument reversed on odd coordinates. Its autocorrelation
therefore has coefficient two, without an evenness requirement.
-/

namespace Book.Kiyasu.Ternary
open Finset Amicable Propus

/-- The second and fourth coordinates use the reversed third word. -/
def left (i : L) : Bool := i == 0 || i == 2

def X (v : Bool) : Block := if v then D else P
def Y (v : Bool) : Block := if v then E else fun i j => if left i then E i j else -E i j
def Z (v : Bool) : Block := if v then R else fun i j => if left i then Q i j else -Q i j

private theorem symmetric : ∀ v i j,
    X v i j = X v j i ∧ Y v i j = Y v j i ∧ Z v i j = Z v j i ∧
      (left i = left j → Z v i j = 0) := by decide +kernel

private theorem products : ∀ v i j,
    gram (X v) (X v) i j = unit i j ∧
    gram (Y v) (Y v) i j = unit i j ∧
    gram (Z v) (Z v) i j = 2 * unit i j ∧
    gram (Y v) (X v) i j = -gram (X v) (Y v) i j ∧
    gram (Z v) (X v) i j = -gram (X v) (Z v) i j ∧
    gram (Z v) (Y v) i j = -gram (Y v) (Z v) i j ∧
    (left i = left j → gram (X v) (Z v) i j = 0 ∧ gram (Y v) (Z v) i j = 0) := by
  decide +kernel

private theorem disjoint : ∀ i j,
    (Sign (P i j) ∧ Sign (D i j) ∧ Y false i j = 0 ∧ E i j = 0 ∧
      Z false i j = 0 ∧ R i j = 0) ∨
    (P i j = 0 ∧ D i j = 0 ∧ Sign (Y false i j) ∧ Sign (E i j) ∧
      Z false i j = 0 ∧ R i j = 0) ∨
    (P i j = 0 ∧ D i j = 0 ∧ Y false i j = 0 ∧ E i j = 0 ∧
      Sign (Z false i j) ∧ Sign (R i j)) := by
  unfold Sign
  decide +kernel

private theorem diag : ∀ i, D i i = P i i ∧ Y false i i = -E i i ∧
    Z false i i = 0 ∧ R i i = 0 := by decide +kernel

variable {G : Type} [AddCommGroup G]

def turn (i : L) (f : G → ℤ) : G → ℤ := if left i then f else back f

def layer (v : Bool) (a b c : G → ℤ) (x y : G × L) : ℤ :=
  a (y.1-x.1) * X v x.2 y.2 + b (y.1-x.1) * Y v x.2 y.2 +
    turn x.2 c (y.1-x.1) * Z v x.2 y.2

private theorem reverse (i j : L) (c : G → ℤ) (h : left i ≠ left j) :
    turn i c = back (turn j c) := by
  funext t
  cases hi : left i <;> cases hj : left j <;> simp [turn,back,hi,hj] at h ⊢

variable {a b c d e f : G → ℤ}

theorem layer_symm (v : Bool) (ha : back a = a) (hb : back b = b)
    (x y : G × L) : layer v a b c x y = layer v a b c y x := by
  have eq (g : G → ℤ) (h : back g = g) : g (y.1-x.1) = g (x.1-y.1) := by
    have r := congrFun h (x.1-y.1)
    simpa [back] using r
  obtain ⟨hx,hy,hz,w⟩ := symmetric v x.2 y.2
  rw [layer,layer,eq a ha,eq b hb,hx,hy,← hz]
  by_cases t : left x.2 = left y.2
  · rw [w t]
    simp
  simp [reverse x.2 y.2 c t,back]

private theorem sign_times {x y : ℤ} (a : Sign x) (b : Sign y) : Sign (x*y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> unfold Sign <;> decide

private theorem mul_sep {x y r s : ℤ} (h : Separate x y) (u : Sign r) (v : Sign s) :
    Separate (x*r) (y*s) := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨sign_times a u,by rw [b,zero_mul]⟩
  · exact Or.inr ⟨by rw [a,zero_mul],sign_times b v⟩

theorem layer_sep (ha : ∀ z, Separate (a z) (d z))
    (hb : ∀ z, Separate (b z) (e z)) (hc : ∀ z, Separate (c z) (f z))
    (x y : G × L) :
    Separate (layer false a b c x y) (layer true d e f x y) := by
  let t := y.1 - x.1
  have h : Separate (turn x.2 c t) (turn x.2 f t) := by
    unfold turn
    split
    · exact hc t
    · exact hc (-t)
  have simplify : ∀ i j, X false i j = P i j ∧ X true i j = D i j ∧
      Y true i j = E i j ∧ Z true i j = R i j := fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨p,q,r,s⟩ := simplify x.2 y.2
  simp only [layer,p,q,r,s]
  rcases disjoint x.2 y.2 with ⟨u,v,w,g,k,l⟩ | ⟨u,v,w,g,k,l⟩ | ⟨u,v,w,g,k,l⟩
  · simpa only [w,g,k,l,mul_zero,add_zero] using mul_sep (ha t) u v
  · simpa only [u,v,k,l,mul_zero,add_zero,zero_add] using mul_sep (hb t) w g
  · simpa only [u,v,w,g,mul_zero,zero_add] using mul_sep h k l

theorem layer_diag (ha : a 0 + d 0 = 1) (hb : b 0 - e 0 = 1) (x : G) (i : L) :
    layer false a b c (x,i) (x,i) + layer true d e f (x,i) (x,i) =
      C 0 i * C 2 i := by
  obtain ⟨g,h,r,s⟩ := diag i
  simp only [layer,sub_self]
  change a 0 * P i i + b 0 * Y false i i + turn i c 0 * Z false i i +
    (d 0 * D i i + e 0 * E i i + turn i f 0 * R i i) = _
  rw [← marks i,g,h,r,s]
  linear_combination P i i * ha - E i i * hb

variable [Fintype G]

theorem layer_rows (ha : ∑ z, a z = 1) (hb : ∑ z, b z = 0)
    (hc : ∑ z, c z = 0) (x : G) (i j : L) :
    (∑ y, layer false a b c (x,i) (y,j)) = P i j := by
  have ht : ∑ z, turn i c z = 0 := by
    unfold turn
    split
    · exact hc
    · exact (Equiv.sum_comp (Equiv.neg G) c).trans hc
  have r (g : G → ℤ) : (∑ z, g (z-x)) = ∑ z, g z := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-x)) g
  simp only [layer,sum_add_distrib,← sum_mul,r,ha,hb,ht,one_mul,zero_mul,add_zero]
  rfl

private theorem revcorr (g h : G → ℤ) (t : G) :
    corr (back g) (back h) t = corr h g t := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.neg G) (fun z => back g z * back h (z+t))]
  rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun z => h z * g (z+t))]
  apply sum_congr rfl
  intro z _
  change g (- -z) * h (-(-z+t)) = h (z + -t) * g (z + -t + t)
  rw [neg_neg,show -(-z+t) = z + -t by abel,show z + -t + t = z by abel,mul_comm]

private theorem shift (g h : G → ℤ) (x y : G) :
    (∑ z, g (z-x) * h (z-y)) = corr g h (x-y) := by
  rw [corr,← Equiv.sum_comp (Equiv.addRight (-x)) (fun z => g z * h (z+(x-y)))]
  apply sum_congr rfl
  intro z _
  change g (z-x) * h (z-y) = g (z + -x) * h (z + -x + (x-y))
  rw [show z + -x + (x-y) = z-y by abel,sub_eq_add_neg z x]

set_option maxHeartbeats 900000 in
private theorem expand (v : Bool) (x y : G) (i j : L) :
    gram (layer v a b c) (layer v a b c) (x,i) (y,j) =
      corr a a (x-y) * gram (X v) (X v) i j +
      corr b b (x-y) * gram (Y v) (Y v) i j +
      corr (turn i c) (turn j c) (x-y) * gram (Z v) (Z v) i j +
      corr a b (x-y) * gram (X v) (Y v) i j +
      corr b a (x-y) * gram (Y v) (X v) i j +
      corr a (turn j c) (x-y) * gram (X v) (Z v) i j +
      corr (turn i c) a (x-y) * gram (Z v) (X v) i j +
      corr b (turn j c) (x-y) * gram (Y v) (Z v) i j +
      corr (turn i c) b (x-y) * gram (Z v) (Y v) i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [← shift, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp only [gram,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [layer]
  ring

theorem layer_gram (v : Bool) (ha : back a = a) (hb : back b = b)
    (x y : G) (i j : L) :
    gram (layer v a b c) (layer v a b c) (x,i) (y,j) =
      (corr a a (x-y) + corr b b (x-y) + 2 * corr c c (x-y)) * unit i j := by
  obtain ⟨hx,hy,hz,hyx,hzx,hzy,s⟩ := products v i j
  have ab : corr b a (x-y) = corr a b (x-y) := by
    simpa only [ha,hb] using (revcorr a b (x-y)).symm
  have same : corr (turn i c) (turn j c) (x-y) * (2 * unit i j) =
      corr c c (x-y) * (2 * unit i j) := by
    by_cases h : i = j
    · subst j
      unfold turn
      split
      · rfl
      · rw [revcorr]
    simp [unit,h]
  rw [expand,hx,hy,hz,hyx,hzx,hzy,ab,same]
  by_cases h : left i = left j
  · rw [(s h).1,(s h).2]
    ring
  have eq (g : G → ℤ) (hg : back g = g) :
      corr (turn i c) g (x-y) = corr g (turn j c) (x-y) := by
    rw [reverse i j c h]
    simpa only [hg] using revcorr (turn j c) g (x-y)
  rw [eq a ha,eq b hb]
  ring

end Book.Kiyasu.Ternary

/-! ## KiyasuEven -/

/-!
# A marked array from two complementary triples

For a group of order m, the two layers have row products
(2m+1) I - 2J and (2m+1) I on each diagonal block of m rows.
The border restores orthogonality. The positions 0 and 2 on this
border are marked simultaneously for both book problems.
-/

namespace Book.Kiyasu.Ternary
open Finset Amicable Barrier MarkedHadamard Propus

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

structure Input (a b c d e f : G → ℤ) : Prop where
  ad : ∀ z, Separate (a z) (d z)
  be : ∀ z, Separate (b z) (e z)
  cf : ∀ z, Separate (c z) (f z)
  aeven : back a = a
  beven : back b = b
  deven : back d = d
  eeven : back e = e
  az : a 0 + d 0 = 1
  bz : b 0 - e 0 = 1
  ar : ∑ z, a z = 1
  br : ∑ z, b z = 0
  cr : ∑ z, c z = 0
  weightU : ∀ t, corr a a t + corr b b t + 2*corr c c t =
    (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2
  weightV : ∀ t, corr d d t + corr e e t + 2*corr f f t =
    (2*(Fintype.card G : ℤ)+1)*unit t 0

variable {a b c d e f : G → ℤ}

def matrix (a b c d e f : G → ℤ) : Index G → Index G → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine (layer false a b c) (layer true d e f) x y

private theorem signed (h : Input a b c d e f) :
    Signed (matrix a b c d e f) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,layer_symm (c := c) false h.aeven h.beven x.1 y.1,
        layer_symm (c := f) true h.deven h.eeven x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases layer_sep h.ad h.be h.cf x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

omit [DecidableEq G] in
private theorem top (a b c d e f : G → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix a b c d e f) (.inl i) (.inl j) = 0 := by
  have rb : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have rc : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,rb,Fintype.sum_bool,sum_add_distrib,rc,sum_const_zero,zero_add]

private theorem mixed (h : Input a b c d e f)
    (i j : L) (x : G) (r : Bool) :
    dot (matrix a b c d e f) (.inl i) (.inr ((x,j),r)) = 0 := by
  have pair (z : G) (k : L) :
      (∑ s, C i k * combine (layer false a b c) (layer true d e f) ((x,j),r) ((z,k),s)) =
        2 * (C i k * layer false a b c (x,j) (z,k)) := by
    cases r <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, layer false a b c (x,j) (z,k)) = P j k :=
    layer_rows h.ar h.br h.cr x j k
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset G))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : Input a b c d e f)
    (x y : G) (i j : L) (r s : Bool)
    (ne : ((x,i),r) ≠ ((y,j),s)) :
    dot (matrix a b c d e f) (.inr ((x,i),r)) (.inr ((y,j),s)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine (layer false a b c) (layer true d e f))
    (combine (layer false a b c) (layer true d e f)) ((x,i),r) ((y,j),s) = 0
  rw [Ctprod,combine_gram,layer_gram false h.aeven h.beven,
    layer_gram true h.deven h.eeven,h.weightU,h.weightV]
  rw [show unit (x-y) 0 = unit x y by simp [unit,sub_eq_zero]]
  by_cases e : x = y
  · subst y
    by_cases f : i = j
    · subst j
      have g : r ≠ s := fun t => ne (by rw [t])
      simp only [unit, ↓reduceIte,ite_eq_right g]
      ring
    simp [unit,f]
  simp only [unit,ite_eq_right e]
  ring

theorem hadamard (h : Input a b c d e f) :
    Hadamard (matrix a b c d e f) := by
  refine ⟨signed h,?_⟩
  rintro (i | ⟨⟨x,i⟩,r⟩) (j | ⟨⟨y,j⟩,s⟩) ne
  · exact top a b c d e f i j (fun e => ne (by rw [e]))
  · exact mixed h i j y s
  · refine Eq.trans ?_ (mixed h j i x r)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h x y i j r s (fun e => ne (by rw [e]))

theorem marked (h : Input a b c d e f) (x : Index G)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix a b c d e f x x = matrix a b c d e f x (.inl 0) * matrix a b c d e f x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,r⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa only [matrix,combine,↓reduceIte] using
      layer_diag (c := c) (f := f) h.az h.bz x i

theorem tiles (h : Input a b c d e f) :
    ∃ (V : Type) (_ : Fintype V) (K : V → V → ℤ),
      Board.Tile K ∧ Fintype.card V + 2 = 4*(2*Fintype.card G+1) := by
  obtain ⟨V,fV,K,hK,hc⟩ := FullPropus.tile_from_positions (hadamard h)
    (a := .inl 0) (b := .inl 2) (by simp) rfl rfl (marked h)
  refine ⟨V,fV,K,hK,?_⟩
  simp only [hc,Index,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem simultaneous (h : Input a b c d e f)
    {n : ℕ} (size : 2*Fintype.card G+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) ∧ IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  obtain ⟨V,fV,K,hK,hc⟩ := tiles h
  refine ⟨Saturation.of_tile hK (by omega),?_⟩
  have e := exact_tile hK (n := 4*n-1) (by omega) (by omega) (by omega)
  rw [show 4*n-1-2 = 4*n-3 by omega,show 4*(4*n-1)-3 = 16*n-7 by omega] at e
  exact e

end Book.Kiyasu.Ternary

/-! ## Kiyasu73 -/

/-!
# Consecutive books at 73 pages

Coordinates are ordered by 9*(2*i+j)+k on C₂ × C₂ × C₉.
Each ternary word is given by its positive and negative supports.
The two autocorrelation equations are checked at every lag.
-/

namespace Book.Kiyasu.Ternary.Case73
open Amicable Propus

abbrev G := Fin 2 × Fin 2 × Fin 9

private def word (p n : ℕ) (t : G) : ℤ :=
  let k := 9*(2*t.1.val+t.2.1.val)+t.2.2.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

def a := word 0x5a2d090b4 0x926674a
def b := word 0x4240800cc 0x990c10800
def c := word 0x800400a61 0x1016c008
def d := word 0x810000001 0x244090800
def e := word 0x24806f532 0x3300201
def f := word 0x163a11110 0x68c082486

private def energy (t : G) : Prop :=
  corr a a t + corr b b t + 2*corr c c t = (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2 ∧
  corr d d t + corr e e t + 2*corr f f t = (2*(Fintype.card G : ℤ)+1)*unit t 0

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem row00 : ∀ z, energy (0,0,z) := by unfold energy; decide +kernel
private theorem row01 : ∀ z, energy (0,1,z) := by unfold energy; decide +kernel
private theorem row10 : ∀ z, energy (1,0,z) := by unfold energy; decide +kernel
private theorem row11 : ∀ z, energy (1,1,z) := by unfold energy; decide +kernel

private theorem energies (t : G) : energy t := by
  rcases t with ⟨x,y,z⟩
  fin_cases x <;> fin_cases y
  · exact row00 z
  · exact row01 z
  · exact row10 z
  · exact row11 z

theorem checked : Input a b c d e f := by
  constructor
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun t => (energies t).1
  · exact fun t => (energies t).2

end Book.Kiyasu.Ternary.Case73

namespace Book

theorem simultaneous_73_291 :
    IsBookRamsey 72 73 291 ∧ IsBookRamsey 289 291 1161 :=
  Kiyasu.Ternary.simultaneous (n := 73) Kiyasu.Ternary.Case73.checked
    (by simp [Kiyasu.Ternary.Case73.G])

theorem value_72_73 : IsBookRamsey 72 73 291 := simultaneous_73_291.1

theorem value_289_291 : IsBookRamsey 289 291 1161 := simultaneous_73_291.2

end Book
