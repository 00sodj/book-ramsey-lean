import BookRamsey
import BookSaturation
import BookKiyasu
import BookTwistedLayers
import BookTernary
import BookAdjacent
import BookSixth

/-! ## EvenTileDouble -/

/-!
# Doubling an ordinary tile for consecutive books

Given a tile of order 4k−2 with k > 1, switch by its diagonal, tensor with
the two by two sign block [[1,−1],[−1,−1]] and adjoin two vertices. One
sees the diagonal labels and the other separates the two copies. Erasing
the diagonal gives a regular witness on 8k−2 vertices.
-/

namespace Book.EvenTileDouble
open Finset MarkedHadamard

variable {X : Type} [Fintype X] {A : X → X → ℤ}

private theorem sq {x : ℤ} (a : Sign x) : x*x = 1 := by
  rcases a with rfl|rfl <;> decide

def switched (A : X → X → ℤ) (x y : X) := A x x * A x y * A y y

private theorem dg (h : Board.Tile A) (x : X) : switched A x x = A x x := by
  rw [switched,sq (h.sign x x),one_mul]

private theorem sym (h : Board.Tile A) (x y : X) : switched A x y = switched A y x := by
  unfold switched
  rw [h.symm x y]
  ring

private theorem sig (h : Board.Tile A) (x y : X) : Sign (switched A x y) := by
  unfold switched Sign
  rcases h.sign x x with a|a <;> rcases h.sign y y with b|b <;>
    rcases h.sign x y with c|c <;> rw [a,b,c] <;> decide

private theorem rows (h : Board.Tile A) (size : Fintype.card X % 4 = 2)
    (large : 2 < Fintype.card X) (x : X) :
    (∑ y, switched A x y) = A x x - 1 := by
  have z := (complete_marked h size).orth (old x) (some none) (by simp [old])
  unfold dot at z
  rw [Fintype.sum_option,Fintype.sum_option] at z
  simp only [old,complete,trace_zero h size large] at z
  simp only [switched,mul_assoc,← mul_sum]
  rcases h.sign x x with a|a <;> rw [a] at z ⊢ <;> omega

private theorem weighted (h : Board.Tile A) (x : X) :
    (∑ y, switched A x y * A y y) = A x x + 1 := by
  have z : ∑ y, A x y = 1 + A x x := h.rows _
  simp only [switched,mul_assoc,sq (h.sign _ _),mul_one,← mul_sum,z]
  rcases h.sign x x with a|a <;> rw [a] <;> decide

private theorem gram (h : Board.Tile A) (size : Fintype.card X % 4 = 2)
    (x y : X) (ne : x ≠ y) :
    (∑ z, switched A x z * switched A y z) = -1 - A x x * A y y := by
  classical
  have aux (z : X) : switched A x z * switched A y z =
      A x x * A y y * (A x z * A y z) := by
    unfold switched
    rw [mul_mul_mul_comm,sq (h.sign _ _),mul_one,mul_mul_mul_comm]
  simp only [aux,← mul_sum]
  change A x x * A y y * dot A x y = _
  rw [gram_exact h size,ite_eq_right ne]
  rcases h.sign x x with a|a <;> rcases h.sign y y with b|b <;> rw [a,b] <;> decide

abbrev Point (X : Type) := Bool ⊕ (Bool × X)

def raw (A : X → X → ℤ) : Point X → Point X → ℤ
  | .inl a, .inl b => if a = b then 0 else 1
  | .inl false, .inr (_,y) => A y y
  | .inl true, .inr (b,_) => if b then -1 else 1
  | .inr (_,x), .inl false => A x x
  | .inr (a,_), .inl true => if a then -1 else 1
  | .inr (false,x), .inr (false,y) => switched A x y
  | .inr (_,x), .inr (_,y) => -switched A x y

private theorem valid (h : Board.Tile A) : Valid (raw A) := by
  constructor
  · rintro (a|⟨a,x⟩) (b|⟨b,y⟩) <;> cases a <;> cases b <;>
      simp [raw,sym h]
  · rintro (a|⟨a,x⟩) (b|⟨b,y⟩) ne
    · have n : a ≠ b := fun e => ne (by rw [e])
      simp [raw,n,Sign]
    · cases a
      · exact h.sign _ _
      · cases b <;> simp [raw,Sign]
    · cases b
      · exact h.sign _ _
      · cases a <;> simp [raw,Sign]
    · rcases sig h x y with c|c <;> cases a <;> cases b <;> simp [raw,c,Sign]

private theorem raw_rows (h : Board.Tile A) (size : Fintype.card X % 4 = 2)
    (large : 2 < Fintype.card X) (p : Point X) : row (raw A) p = 1 + raw A p p := by
  have tr : ∑ y, A y y = 0 := trace_zero h size large
  unfold row
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rcases p with a|⟨a,x⟩ <;> cases a <;>
    simp [raw,dg h,sum_neg_distrib,tr,rows h size large]
  omega

private theorem mixed (h : Board.Tile A) (size : Fintype.card X % 4 = 2)
    (large : 2 < Fintype.card X) (a b : Bool) (x : X) :
    dot (raw A) (.inr (a,x)) (.inl b) ≤
      (raw A (.inr (a,x)) (.inr (a,x)) + raw A (.inl b) (.inl b)) *
        raw A (.inr (a,x)) (.inl b) := by
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  cases a <;> cases b <;>
    simp [raw,dg h,sum_neg_distrib,neg_mul,weighted h,rows h size large] <;>
    rcases h.sign x x with c|c <;> rw [c] <;> decide

private theorem bulk (h : Board.Tile A) (size : Fintype.card X % 4 = 2)
    (a b : Bool) (x y : X) (ne : (a,x) ≠ (b,y)) :
    dot (raw A) (.inr (a,x)) (.inr (b,y)) ≤
      (raw A (.inr (a,x)) (.inr (a,x)) + raw A (.inr (b,y)) (.inr (b,y))) *
        raw A (.inr (a,x)) (.inr (b,y)) := by
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  by_cases e : x=y
  · subst y
    cases a <;> cases b <;> first | contradiction |
      simp [raw,dg h,sum_neg_distrib,neg_mul,mul_neg,sq (h.sign _ _)]
  cases a <;> cases b <;>
    simp [raw,dg h,sum_neg_distrib,neg_mul,mul_neg,gram h size x y e] <;>
    rcases h.sign x x with c|c <;> rcases h.sign y y with d|d <;>
    rcases sig h x y with t|t <;> rw [c,d,t] <;> decide

private theorem off (h : Board.Tile A) (size : Fintype.card X % 4 = 2)
    (large : 2 < Fintype.card X) (p q : Point X) (ne : p ≠ q) :
    dot (raw A) p q ≤ (raw A p p + raw A q q) * raw A p q := by
  rcases p with a|⟨a,x⟩ <;> rcases q with b|⟨b,y⟩
  · unfold dot
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    cases a <;> cases b <;> first | contradiction | simp [raw,sum_neg_distrib]
  · have c : dot (raw A) (.inl a) (.inr (b,y)) = dot (raw A) (.inr (b,y)) (.inl a) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [c,add_comm,(valid h).1 (.inl a) (.inr (b,y))]
    exact mixed h size large b a y
  · exact mixed h size large a b x
  · exact bulk h size a b x y (fun e => ne (congrArg Sum.inr e))

variable [DecidableEq X]

def array (A : X → X → ℤ) (p q : Point X) :=
  raw A p q - if p = q then raw A p p else 0

theorem regular (h : Board.Tile A) {n : ℕ} (size : Fintype.card X + 2 = 2*n)
    (even : n % 2 = 0) (big : 2 < n) : Saturation.Regular (array A) n := by
  have z : Fintype.card X % 4 = 2 := by omega
  have large : 2 < Fintype.card X := by omega
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  · intro p q
    by_cases e : p=q
    · rw [e]
    simp [array,e,Ne.symm e,(valid h).1 p q]
  · intro p q ne
    simpa [array,ne] using (valid h).2 p q ne
  · intro p
    simp [array]
  · intro p
    have r := raw_rows h z large p
    unfold row at r ⊢
    simp [array,sum_sub_distrib,r]
  · intro p q ne
    have c := off h z large p q ne
    have t : dot (array A) p q = dot (raw A) p q -
        (raw A p p + raw A q q) * raw A p q := by
      simp only [dot,array,sub_mul,mul_sub,sum_sub_distrib,mul_ite,ite_mul,
        mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
      rw [ite_eq_right ne,(valid h).1 q p]
      ring
    rw [t]
    omega

end Book.EvenTileDouble

namespace Book

theorem adjacent_double_of_tile {X : Type} [Fintype X] {A : X → X → ℤ}
    (h : Board.Tile A) {n : ℕ} (size : Fintype.card X + 2 = 2*n)
    (even : n % 2 = 0) (big : 2 < n) : IsBookRamsey (n-1) n (4*n-1) := by
  classical
  exact (EvenTileDouble.regular h size even big).exact_value

end Book

/-! ## EvenTile78 -/

/-!
# Consecutive books at 78 pages

The prime field of order 37 and a skew conference matrix of order 20 give
a marked matrix of order 156. The two-copy construction on the 154-point
tile gives a regular colouring on 310 vertices.
-/

namespace Book.Kiyasu
open Finset

private theorem core_reindex {X T : Type} [Fintype X] [Fintype T]
    {S : X → X → ℤ} (h : BipSkew.Core S) (i : T ≃ X) :
    BipSkew.Core (fun x y => S (i x) (i y)) := by
  refine ⟨fun _ => h.diag _,fun _ _ ne => h.sign _ _ (i.injective.ne ne),
    fun _ _ => h.skew _ _,?_,?_⟩
  · intro x
    exact (i.sum_comp (S (i x))).trans (h.rows _)
  · intro x y ne
    exact (i.sum_comp (fun k => S (i x) k * S (i y) k)).trans (h.corr _ _ (i.injective.ne ne))

/-- A field of order q ≡ 1 (mod 4) and a skew conference matrix of order
(q+3)/2 give the consecutive case n = 2q+4. -/
theorem prime_power_double {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : BipSkew.Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*Fintype.card X = p^e + 3) :
    IsBookRamsey (2*p^e + 3) (2*p^e + 4) (8*p^e + 15) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨T,iT,dT,M,N,a,r⟩ := field_split (GaloisField p e) (by rw [card]; exact hq)
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have u : Fintype.card (BipSkew.Rest z) = Fintype.card X - 1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ z),card_univ]
  let i : T ≃ BipSkew.Rest z := Fintype.equivOfCardEq (by omega)
  obtain ⟨V,fV,K,hK,hc⟩ := tiles (core_reindex (BipSkew.core z h) i) a
  have res := adjacent_double_of_tile hK (n := 2*p^e+4) (by omega) (by omega) (by omega)
  rw [show 2*p^e+4-1 = 2*p^e+3 by omega,show 4*(2*p^e+4)-1 = 8*p^e+15 by omega] at res
  exact res

theorem amicable_double {m : ℕ} (a : Amicable.Available m) (p e : ℕ)
    (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1) (size : 2*m = p^e + 3) :
    IsBookRamsey (2*p^e + 3) (2*p^e + 4) (8*p^e + 15) := by
  obtain ⟨X,fX,H,S,c,h⟩ := a
  exact prime_power_double (S := S) ⟨h.diag,h.sign,h.skew,h.orth⟩ p e hp he hq (by omega)

end Book.Kiyasu

namespace Book

theorem value_77_78 : IsBookRamsey 77 78 311 :=
  Kiyasu.amicable_double (Amicable.available_paley 19 1 (by decide) (by decide) (by decide))
    37 1 (by decide) (by decide) (by decide) (by decide)

end Book

/-! ## ExplicitDouble -/

/-!
# Doubles of explicit tiles
-/

namespace Book

theorem value_129_130 : IsBookRamsey 129 130 519 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.Case65.checked.pair.tiles
  exact adjacent_double_of_tile (n := 130) h (by simp [Kiyasu.Ternary.Case65.G] at c; omega)
    (by decide) (by decide)

theorem value_145_146 : IsBookRamsey 145 146 583 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Case73.checked
  exact adjacent_double_of_tile (n := 146) h (by simp [Kiyasu.Ternary.Case73.G] at c; omega)
    (by decide) (by decide)

theorem value_161_162 : IsBookRamsey 161 162 647 := by
  obtain ⟨T,fT,A,h,c⟩ := MarkedHadamard.Case323.checked.tiles
  exact adjacent_double_of_tile (n := 162) h (by simp [MarkedHadamard.Case323.G] at c; omega)
    (by decide) (by decide)

theorem value_177_178 : IsBookRamsey 177 178 711 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.Case89.checked.pair.tiles
  exact adjacent_double_of_tile (n := 178) h (by simp [Kiyasu.Ternary.Case89.G] at c; omega)
    (by decide) (by decide)

theorem value_325_326 : IsBookRamsey 325 326 1303 := by
  obtain ⟨T,fT,A,h,c⟩ := Kiyasu.Ternary.tiles Kiyasu.Ternary.Case163.checked
  exact adjacent_double_of_tile (n := 326) h (by simp [Kiyasu.Ternary.Case163.G] at c; omega)
    (by decide) (by decide)

end Book

/-! ## Double302 -/

/-!
# The skew conference of order 76 in the doubled construction
-/

namespace Book

theorem value_301_302 : IsBookRamsey 301 302 1207 :=
  Kiyasu.prime_power_double GoodBlocks.checked76 149 1 (by decide) (by decide)
    (by decide) (by decide)

end Book
