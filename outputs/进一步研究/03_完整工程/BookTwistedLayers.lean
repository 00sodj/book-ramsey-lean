import BookRamsey
import BookKiyasu
import BookTernary

/-! ## KiyasuLayers -/

/-!
# A sufficient condition on the two inner layers

This form of the four-coordinate frame allows two different index
groups to generate the layers. Only the first layer has a row-sum
constraint. The second layer may use a signed lift.
-/

namespace Book.Kiyasu
open Finset Amicable Barrier MarkedHadamard

variable {G : Type} [Fintype G] [DecidableEq G]

structure Pair (U V : G × L → G × L → ℤ) : Prop where
  us : ∀ x y, U x y = U y x
  vs : ∀ x y, V x y = V y x
  sep : ∀ x y, Separate (U x y) (V x y)
  rows : ∀ x i j, (∑ z, U (x,i) (z,j)) = P i j
  diag : ∀ x i, U (x,i) (x,i) + V (x,i) (x,i) = C 0 i * C 2 i
  weightU : ∀ x y i j, gram U U (x,i) (y,j) =
    ((2*(Fintype.card G : ℤ)+1) * unit x y - 2) * unit i j
  weightV : ∀ x y i j, gram V V (x,i) (y,j) =
    (2*(Fintype.card G : ℤ)+1) * unit x y * unit i j

namespace Pair
variable {U V : G × L → G × L → ℤ}

def matrix (U V : G × L → G × L → ℤ) : Index G → Index G → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine U V x y

private theorem signed (h : Pair U V) :
    Signed (matrix U V) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,h.us x.1 y.1,h.vs x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases h.sep x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

omit [DecidableEq G] in
private theorem top (U V : G × L → G × L → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix U V) (.inl i) (.inl j) = 0 := by
  have rb : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have rc : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,rb,Fintype.sum_bool,sum_add_distrib,rc,sum_const_zero,zero_add]

private theorem mixed (h : Pair U V)
    (i j : L) (x : G) (r : Bool) :
    dot (matrix U V) (.inl i) (.inr ((x,j),r)) = 0 := by
  have pair (z : G) (k : L) :
      (∑ s, C i k * combine U V ((x,j),r) ((z,k),s)) =
        2 * (C i k * U (x,j) (z,k)) := by
    cases r <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, U (x,j) (z,k)) = P j k :=
    h.rows x j k
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset G))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : Pair U V)
    (x y : G) (i j : L) (r s : Bool)
    (ne : ((x,i),r) ≠ ((y,j),s)) :
    dot (matrix U V) (.inr ((x,i),r)) (.inr ((y,j),s)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine U V)
    (combine U V) ((x,i),r) ((y,j),s) = 0
  rw [Ctprod,combine_gram,h.weightU,h.weightV]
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

theorem hadamard (h : Pair U V) :
    Hadamard (matrix U V) := by
  refine ⟨signed h,?_⟩
  rintro (i | ⟨⟨x,i⟩,r⟩) (j | ⟨⟨y,j⟩,s⟩) ne
  · exact top U V i j (fun e => ne (by rw [e]))
  · exact mixed h i j y s
  · refine Eq.trans ?_ (mixed h j i x r)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h x y i j r s (fun e => ne (by rw [e]))

theorem marked (h : Pair U V) (x : Index G)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix U V x x = matrix U V x (.inl 0) * matrix U V x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,r⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa only [matrix,combine,↓reduceIte] using
      h.diag x i

theorem tiles (h : Pair U V) :
    ∃ (V : Type) (_ : Fintype V) (K : V → V → ℤ),
      Board.Tile K ∧ Fintype.card V + 2 = 4*(2*Fintype.card G+1) := by
  obtain ⟨V,fV,K,hK,hc⟩ := FullPropus.tile_from_positions (hadamard h)
    (a := .inl 0) (b := .inl 2) (by simp) rfl rfl (marked h)
  refine ⟨V,fV,K,hK,?_⟩
  simp only [hc,Index,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem simultaneous (h : Pair U V)
    {n : ℕ} (size : 2*Fintype.card G+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) ∧ IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  obtain ⟨V,fV,K,hK,hc⟩ := tiles h
  refine ⟨Saturation.of_tile hK (by omega),?_⟩
  have e := exact_tile hK (n := 4*n-1) (by omega) (by omega) (by omega)
  rw [show 4*n-1-2 = 4*n-3 by omega,show 4*(4*n-1)-3 = 16*n-7 by omega] at e
  exact e

end Pair
end Book.Kiyasu

/-! ## KiyasuNegacyclic -/

/-!
# A periodic layer paired with an antiperiodic layer

Let W be a double cover of G. The three functions on W change sign
when the argument is moved to the other point in the fibre. Taking
one representative per fibre halves every row product. The three
functions on G are pulled to W to check the complementary supports.
-/

namespace Book.Kiyasu.Ternary
open Finset Amicable Propus

structure DoubleCover (G W : Type) [AddCommGroup G] [AddCommGroup W] where
  enum : G × Bool ≃ W
  proj : W →+ G
  jump : W
  down : ∀ x, proj (enum (x,false)) = x
  shift : ∀ x, enum (x,true) = enum (x,false) + jump

variable {G W : Type} [AddCommGroup G] [AddCommGroup W]

def restrict (q : DoubleCover G W) (d e f : W → ℤ) (x y : G × L) : ℤ :=
  layer true d e f (q.enum (x.1,false),x.2) (q.enum (y.1,false),y.2)

private theorem pull (q : DoubleCover G W) (a b c : G → ℤ) (x y : G) (i j : L) :
    layer false (a ∘ q.proj) (b ∘ q.proj) (c ∘ q.proj)
      (q.enum (x,false),i) (q.enum (y,false),j) =
    layer false a b c (x,i) (y,j) := by
  cases r : left i <;> simp [layer,turn,back,r,q.down]

private theorem anti {q : DoubleCover G W} {d e f : W → ℤ}
    (hd : ∀ t, d (t+q.jump) = -d t) (he : ∀ t, e (t+q.jump) = -e t)
    (hf : ∀ t, f (t+q.jump) = -f t) (x z : G) (i k : L) :
    layer true d e f (q.enum (x,false),i) (q.enum (z,true),k) =
      -restrict q d e f (x,i) (z,k) := by
  have r (t : W) : turn i f (t+q.jump) = -turn i f t := by
    unfold turn
    split
    · exact hf t
    · have v := hf (-(t+q.jump))
      rw [show -(t+q.jump)+q.jump = -t by abel] at v
      unfold back
      omega
  rw [restrict]
  simp only [layer,q.shift,show q.enum (z,false)+q.jump-q.enum (x,false) =
    q.enum (z,false)-q.enum (x,false)+q.jump by abel,hd,he,r]
  ring

variable [Fintype G] [Fintype W] [DecidableEq G] [DecidableEq W]

structure Twisted (q : DoubleCover G W) (a b c : G → ℤ) (d e f : W → ℤ) : Prop where
  ad : ∀ z, Separate (a (q.proj z)) (d z)
  be : ∀ z, Separate (b (q.proj z)) (e z)
  cf : ∀ z, Separate (c (q.proj z)) (f z)
  aeven : back a = a
  beven : back b = b
  deven : back d = d
  eeven : back e = e
  dshift : ∀ t, d (t+q.jump) = -d t
  eshift : ∀ t, e (t+q.jump) = -e t
  fshift : ∀ t, f (t+q.jump) = -f t
  az : a 0 + d 0 = 1
  bz : b 0 - e 0 = 1
  ar : ∑ z, a z = 1
  br : ∑ z, b z = 0
  cr : ∑ z, c z = 0
  weightU : ∀ t, corr a a t + corr b b t + 2*corr c c t =
    (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2
  weightV : ∀ t, t = 0 ∨ q.proj t ≠ 0 →
    corr d d t + corr e e t + 2*corr f f t =
      2*((2*(Fintype.card G : ℤ)+1)*unit t 0)

namespace Twisted
variable {q : DoubleCover G W} {a b c : G → ℤ} {d e f : W → ℤ}

private theorem double_gram (h : Twisted q a b c d e f) (x y : G) (i j : L) :
    gram (layer true d e f) (layer true d e f)
      (q.enum (x,false),i) (q.enum (y,false),j) =
      2 * gram (restrict q d e f) (restrict q d e f) (x,i) (y,j) := by
  let g (z : W) := ∑ k,
      layer true d e f (q.enum (x,false),i) (z,k) *
      layer true d e f (q.enum (y,false),j) (z,k)
  rw [gram,gram,Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ z, g z) = _
  rw [← Equiv.sum_comp q.enum g,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [g,Fintype.sum_bool,anti h.dshift h.eshift h.fshift,neg_mul_neg]
  rw [two_mul]
  rfl

private theorem restricted_gram (h : Twisted q a b c d e f) (x y : G) (i j : L) :
    gram (restrict q d e f) (restrict q d e f) (x,i) (y,j) =
      (2*(Fintype.card G : ℤ)+1)*unit x y*unit i j := by
  have rank : q.enum (x,false) - q.enum (y,false) = 0 ↔ x = y := by
    rw [sub_eq_zero,q.enum.injective.eq_iff]
    simp
  have cond : q.enum (x,false) - q.enum (y,false) = 0 ∨
      q.proj (q.enum (x,false) - q.enum (y,false)) ≠ 0 := by
    rw [rank,map_sub,q.down,q.down,Ne,sub_eq_zero]
    exact em _
  have p := h.double_gram x y i j
  rw [layer_gram true h.deven h.eeven,h.weightV _ cond,
      show unit (q.enum (x,false) - q.enum (y,false)) 0 = unit x y by simp [unit,rank]] at p
  rw [mul_assoc 2 _ (unit i j)] at p
  omega

theorem pair (h : Twisted q a b c d e f) :
    Pair (layer false a b c) (restrict q d e f) := by
  refine ⟨layer_symm false h.aeven h.beven,?_,?_,layer_rows h.ar h.br h.cr,?_,?_,
    h.restricted_gram⟩
  · intro x y
    exact layer_symm true h.deven h.eeven _ _
  · rintro ⟨x,i⟩ ⟨y,j⟩
    rw [← pull q a b c x y i j]
    exact layer_sep (a := a ∘ q.proj) (b := b ∘ q.proj) (c := c ∘ q.proj)
      h.ad h.be h.cf _ _
  · intro x i
    rw [← pull q a b c x x i i]
    exact layer_diag (a := a ∘ q.proj) (b := b ∘ q.proj) (c := c ∘ q.proj)
      (d := d) (e := e) (f := f) (by simpa using h.az) (by simpa using h.bz) _ _
  · intro x y i j
    rw [layer_gram false h.aeven h.beven,h.weightU]
    simp [unit,sub_eq_zero]

theorem simultaneous (h : Twisted q a b c d e f)
    {n : ℕ} (size : 2*Fintype.card G+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) ∧ IsBookRamsey (4*n-3) (4*n-1) (16*n-7) :=
  h.pair.simultaneous size

end Twisted
end Book.Kiyasu.Ternary

/-! ## Kiyasu65 -/

/-!
# Consecutive books at 65 pages

The first triple lies on the cyclic group of order 32. The second is
extended to the cyclic group of order 64 by negating its first 32
values. In each word the two hexadecimal masks specify the positive
and negative supports in increasing order of bit index.
-/

namespace Book.Kiyasu.Ternary.Case65
open Amicable Propus

abbrev G := Fin 32
abbrev W := Fin 64

private def low (z : W) : G := ⟨z.val % 32,Nat.mod_lt _ (by decide)⟩
private def up (x : G × Bool) : W :=
  ⟨x.1.val + if x.2 then 32 else 0, by split <;> omega⟩
private def splitAt (z : W) : G × Bool := (low z,decide (32 ≤ z.val))

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

def cover : DoubleCover G W where
  enum := {
    toFun := up
    invFun := splitAt
    left_inv := by unfold Function.LeftInverse; decide +kernel
    right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel }
  proj := {
    toFun := low
    map_zero' := rfl
    map_add' := by decide +kernel }
  jump := 32
  down := by decide +kernel
  shift := by decide +kernel

private def word (p n : ℕ) (x : G) : ℤ :=
  if p.testBit x.val then 1 else if n.testBit x.val then -1 else 0

private def signedWord (p n : ℕ) (z : W) : ℤ :=
  if z.val < 32 then word p n (low z) else -word p n (low z)

def a := word 0x1593500 0x14244850
def b := word 0x3c7801 0x15410550
def c := word 0x10a08824 0x6620a
def d := signedWord 0xe8020281 0x280802e
def e := signedWord 0x608080a2 0x8a02020c
def f := signedWord 0xe5111001 0xa4805d0

private def energyU (t : G) : Prop :=
  corr a a t + corr b b t + 2*corr c c t = (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2

private def energyV (t : W) : Prop :=
  t = 0 ∨ cover.proj t ≠ 0 →
    corr d d t + corr e e t + 2*corr f f t = 2*((2*(Fintype.card G : ℤ)+1)*unit t 0)

private def lag (i j : Fin 8) : W := ⟨8*i.val+j.val,by omega⟩

private theorem weightsU : ∀ t, energyU t := by unfold energyU; decide +kernel
private theorem row0 : ∀ j, energyV (lag 0 j) := by unfold energyV; decide +kernel
private theorem row1 : ∀ j, energyV (lag 1 j) := by unfold energyV; decide +kernel
private theorem row2 : ∀ j, energyV (lag 2 j) := by unfold energyV; decide +kernel
private theorem row3 : ∀ j, energyV (lag 3 j) := by unfold energyV; decide +kernel
private theorem row4 : ∀ j, energyV (lag 4 j) := by unfold energyV; decide +kernel
private theorem row5 : ∀ j, energyV (lag 5 j) := by unfold energyV; decide +kernel
private theorem row6 : ∀ j, energyV (lag 6 j) := by unfold energyV; decide +kernel
private theorem row7 : ∀ j, energyV (lag 7 j) := by unfold energyV; decide +kernel

private theorem weightsV (z : W) : energyV z := by
  have surj : ∃ i j, z = lag i j := by
    refine ⟨⟨z.val / 8,by omega⟩,⟨z.val % 8,by omega⟩,?_⟩
    apply Fin.ext
    simp only [lag]
    omega
  obtain ⟨i,j,rfl⟩ := surj
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j

theorem checked : Twisted cover a b c d e f := by
  constructor
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact weightsU
  · exact weightsV

end Book.Kiyasu.Ternary.Case65

namespace Book

theorem simultaneous_65_259 :
    IsBookRamsey 64 65 259 ∧ IsBookRamsey 257 259 1033 :=
  Kiyasu.Ternary.Case65.checked.simultaneous (n := 65)
    (by simp [Kiyasu.Ternary.Case65.G])

theorem value_64_65 : IsBookRamsey 64 65 259 := simultaneous_65_259.1

theorem value_257_259 : IsBookRamsey 257 259 1033 := simultaneous_65_259.2

end Book

/-! ## Kiyasu89 -/

/-!
# Consecutive books at 89 pages

The two layers use C₂ × C₂ × C₁₁ and C₄ × C₂ × C₁₁. In the
second group, increasing the first coordinate by two reverses the
sign. The six support pairs are stored at indices 11*(2*i+j)+k.
-/

namespace Book.Kiyasu.Ternary.Case89
open Amicable Propus

abbrev G := Fin 2 × Fin 2 × Fin 11
abbrev W := Fin 4 × Fin 2 × Fin 11

private def low (z : W) : G :=
  (⟨z.1.val % 2,Nat.mod_lt _ (by decide)⟩,z.2)
private def up (x : G × Bool) : W :=
  (⟨x.1.1.val + if x.2 then 2 else 0, by split <;> omega⟩,x.1.2)
private def splitAt (z : W) : G × Bool := (low z,decide (2 ≤ z.1.val))

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

def cover : DoubleCover G W where
  enum := {
    toFun := up
    invFun := splitAt
    left_inv := by unfold Function.LeftInverse; decide +kernel
    right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel }
  proj := {
    toFun := low
    map_zero' := rfl
    map_add' := by decide +kernel }
  jump := (2,0,0)
  down := by decide +kernel
  shift := by decide +kernel

private def word (p n : ℕ) (t : G) : ℤ :=
  let k := 11*(2*t.1.val+t.2.1.val)+t.2.2.val
  if p.testBit k then 1 else if n.testBit k then -1 else 0

private def signedWord (p n : ℕ) (z : W) : ℤ :=
  if z.1.val < 2 then word p n (low z) else -word p n (low z)

def a := word 0x21024231168 0xc342c48800
def b := word 0x2245b6801 0xc100a49264
def c := word 0x300144008a3 0x6c02848208
def d := signedWord 0xc2009102091 0x10c90084606
def e := signedWord 0x5141300059a 0xa28c8000000
def f := signedWord 0xc83c1094514 0x1028323040

private def energyU (t : G) : Prop :=
  corr a a t + corr b b t + 2*corr c c t = (2*(Fintype.card G : ℤ)+1)*unit t 0 - 2

private def energyV (t : W) : Prop :=
  t = 0 ∨ cover.proj t ≠ 0 →
    corr d d t + corr e e t + 2*corr f f t = 2*((2*(Fintype.card G : ℤ)+1)*unit t 0)

private theorem u00 : ∀ k, energyU (0,0,k) := by unfold energyU; decide +kernel
private theorem u01 : ∀ k, energyU (0,1,k) := by unfold energyU; decide +kernel
private theorem u10 : ∀ k, energyU (1,0,k) := by unfold energyU; decide +kernel
private theorem u11 : ∀ k, energyU (1,1,k) := by unfold energyU; decide +kernel
private theorem v00 : ∀ k, energyV (0,0,k) := by unfold energyV; decide +kernel
private theorem v01 : ∀ k, energyV (0,1,k) := by unfold energyV; decide +kernel
private theorem v10 : ∀ k, energyV (1,0,k) := by unfold energyV; decide +kernel
private theorem v11 : ∀ k, energyV (1,1,k) := by unfold energyV; decide +kernel
private theorem v20 : ∀ k, energyV (2,0,k) := by unfold energyV; decide +kernel
private theorem v21 : ∀ k, energyV (2,1,k) := by unfold energyV; decide +kernel
private theorem v30 : ∀ k, energyV (3,0,k) := by unfold energyV; decide +kernel
private theorem v31 : ∀ k, energyV (3,1,k) := by unfold energyV; decide +kernel

private theorem weightsU (z : G) : energyU z := by
  rcases z with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j
  · exact u00 k
  · exact u01 k
  · exact u10 k
  · exact u11 k

private theorem weightsV (z : W) : energyV z := by
  rcases z with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j
  · exact v00 k
  · exact v01 k
  · exact v10 k
  · exact v11 k
  · exact v20 k
  · exact v21 k
  · exact v30 k
  · exact v31 k

theorem checked : Twisted cover a b c d e f := by
  constructor
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · unfold Separate Sign; decide +kernel
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · exact funext (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact weightsU
  · exact weightsV

end Book.Kiyasu.Ternary.Case89

namespace Book

theorem simultaneous_89_355 :
    IsBookRamsey 88 89 355 ∧ IsBookRamsey 353 355 1417 :=
  Kiyasu.Ternary.Case89.checked.simultaneous (n := 89)
    (by simp [Kiyasu.Ternary.Case89.G])

theorem value_88_89 : IsBookRamsey 88 89 355 := simultaneous_89_355.1

theorem value_353_355 : IsBookRamsey 353 355 1417 := simultaneous_89_355.2

end Book
