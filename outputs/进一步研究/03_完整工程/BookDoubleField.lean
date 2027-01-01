import BookRamsey
import BookKiyasu
import BookGS

/-! ## KiyasuGraph -/

/-!
# A symmetric variant of the marked frame

Negating rows 1 and 3 of the four by four block Q reverses its
transpose sign and its commutation relation with P. The same
construction then admits a conference graph in place of a skew core.
-/

namespace Book.Kiyasu.Symmetric
open Finset Amicable Barrier MarkedHadamard

def Q' (i j : L) : ℤ := if i = 1 ∨ i = 3 then -Q i j else Q i j

private theorem Psym' : ∀ i j, P i j = P j i := by decide +kernel
private theorem Qsym' : ∀ i j, Q' i j = Q' j i := by decide +kernel
private theorem Pprod' : ∀ i j, gram P P i j = unit i j := by decide +kernel
private theorem Qprod' : ∀ i j, gram Q' Q' i j = 2 * unit i j := by decide +kernel
private theorem PQ' : ∀ i j, gram P Q' i j = -gram Q' P i j := by decide +kernel

variable {T : Type} [Fintype T] [DecidableEq T]
    {S M N : T → T → ℤ}

def symU (S : T → T → ℤ) (x y : T × L) : ℤ :=
  unit x.1 y.1 * P x.2 y.2 + S x.1 y.1 * Q' x.2 y.2

theorem symU_symm (h : Conference S) (x y : T × L) :
    symU S x y = symU S y x := by
  unfold symU
  rw [h.valid.1 x.1 y.1,Qsym' x.2 y.2,Psym' x.2 y.2]
  simp [unit,eq_comm]

theorem separate (h : Conference S) (a : Split M N) (x y : T × L) :
    Separate (symU S x y) (partV M N x y) := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  by_cases e : x = y
  · subst y
    simp only [symU, partV, unit, ↓reduceIte, h.diag, a.md, a.nd]
    revert i j
    unfold Separate Sign
    decide +kernel
  rcases h.valid.2 x y e with hs | hs <;>
    rcases a.mo x y e with hm | hm <;> rcases a.no x y with hn | hn <;>
    simp only [symU,partV,unit,ite_eq_right e,hs,hm,hn] <;>
    revert i j <;> unfold Separate Sign <;> decide +kernel

private theorem gram2 (u v w z : ℤ) (i j : L) :
    (∑ k, (u * P i k + v * Q' i k) * (w * P j k + z * Q' j k)) =
      (u*w + 2*(v*z)) * unit i j + (v*w-u*z) * gram Q' P i j := by
  have basic :
      (∑ k, (u * P i k + v * Q' i k) * (w * P j k + z * Q' j k)) =
        u*w * gram P P i j + v*z * gram Q' Q' i j +
          u*z * gram P Q' i j + v*w * gram Q' P i j := by
    simp only [gram,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [basic,Pprod',Qprod',PQ']
  ring

private theorem symm_dot (h : Conference S) (x y : T) :
    dot S x y = (Fintype.card T : ℤ)*unit x y - 1 := by
  by_cases e : x = y
  · subst y
    have sq (z : T) : S x z * S x z = 1 - unit x z := by
      by_cases ex : x = z
      · subst z; simp [h.diag,unit]
      simpa [unit,ex] using square_sign (h.valid.2 x z ex)
    simp [dot,sq,unit,sum_sub_distrib]
  simp [h.corr x y e,unit,e]

private theorem left (f : T → T → ℤ) (x y : T) :
    (∑ z, unit x z * f y z) = f y x := by simp [unit,ite_mul]

private theorem right (f : T → T → ℤ) (x y : T) :
    (∑ z, f x z * unit y z) = f x y := by simp [unit,mul_ite]

theorem symU_prod (h : Conference S) (x y : T) (i j : L) :
    gram (symU S) (symU S) (x,i) (y,j) =
      ((2*(Fintype.card T : ℤ)+1)*unit x y - 2) * unit i j := by
  rw [gram,Fintype.sum_prod_type]
  simp only [symU,gram2,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,left,right]
  have e := symm_dot h x y
  unfold dot at e
  rw [e,h.valid.1 y x,sub_self,zero_mul,add_zero]
  simp only [unit, eq_comm (a := y) (b := x)]
  ring

def matrix (S M N : T → T → ℤ) : Kiyasu.Index T → Kiyasu.Index T → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr y => C i y.1.2
  | .inr x, .inl j => C j x.1.2
  | .inr x, .inr y => combine (symU S) (partV M N) x y

private theorem signed (h : Conference S) (a : Split M N) :
    Signed (matrix S M N) := by
  constructor
  · rintro (i | x) (j | y)
    · exact Bsym i j
    · rfl
    · rfl
    · simp only [matrix,combine,symU_symm h x.1 y.1,Vsym a x.1 y.1,
        eq_comm (a := x.2) (b := y.2)]
  · rintro (i | x) (j | y)
    · exact Bsign i j
    · exact Csign i y.1.2
    · exact Csign j x.1.2
    · rcases separate h a x.1 y.1 with ⟨s,z⟩|⟨z,s⟩
      · simpa [matrix,combine,z] using s
      · simp only [matrix,combine,z,zero_add]
        split
        · exact s
        · exact neg_sign s

private theorem top (S M N : T → T → ℤ) (i j : L) (ne : i ≠ j) :
    dot (matrix S M N) (.inl i) (.inl j) = 0 := by
  have b : (∑ k, B i k * B j k) = 0 := by simpa [unit,ne,dot] using Bprod i j
  have c : (∑ k, C i k * C j k) = 0 := by simpa [unit,ne,dot] using Cprod i j
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,b,Fintype.sum_bool,sum_add_distrib,c,sum_const_zero,zero_add]

private theorem mixed (h : Conference S) (M N : T → T → ℤ)
    (i j : L) (x : T) (b : Bool) :
    dot (matrix S M N) (.inl i) (.inr ((x,j),b)) = 0 := by
  have pair (z : T) (k : L) :
      (∑ c, C i k * combine (symU S) (partV M N) ((x,j),b) ((z,k),c)) =
        2 * (C i k * symU S (x,j) (z,k)) := by
    cases b <;> simp only [Fintype.sum_bool, combine, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;> ring
  have rowU (k : L) : (∑ z, symU S (x,j) (z,k)) = P j k := by
    have r : ∑ z, S x z = 0 := h.balanced x
    simp [symU,unit,sum_add_distrib,← sum_mul,r]
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [matrix,pair]
  rw [sum_comm (s := (univ : Finset T))]
  simp only [← mul_sum,rowU]
  exact border i j

private theorem base (h : Conference S) (a : Split M N)
    (x y : T) (i j : L) (b c : Bool)
    (ne : ((x,i),b) ≠ ((y,j),c)) :
    dot (matrix S M N) (.inr ((x,i),b)) (.inr ((y,j),c)) = 0 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ k, C k i * C k j) + gram (combine (symU S) (partV M N))
    (combine (symU S) (partV M N)) ((x,i),b) ((y,j),c) = 0
  rw [Ctprod,combine_gram,symU_prod h,Vprod a]
  by_cases e : x = y
  · subst y
    by_cases f : i = j
    · subst j
      have g : b ≠ c := fun t => ne (by rw [t])
      simp only [unit, ↓reduceIte,ite_eq_right g]
      ring
    simp [unit,f]
  simp only [unit,ite_eq_right e]
  ring

theorem hadamard (h : Conference S) (a : Split M N) :
    Hadamard (matrix S M N) := by
  refine ⟨signed h a,?_⟩
  rintro (i | ⟨⟨x,i⟩,b⟩) (j | ⟨⟨y,j⟩,c⟩) ne
  · exact top S M N i j (fun e => ne (by rw [e]))
  · exact mixed h M N i j y c
  · refine Eq.trans ?_ (mixed h M N j i x b)
    unfold dot
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact base h a x y i j b c (fun e => ne (by rw [e]))

theorem marked (h : Conference S) (a : Split M N) (x : Kiyasu.Index T)
    (n₀ : x ≠ .inl 0) (n₂ : x ≠ .inl 2) :
    matrix S M N x x = matrix S M N x (.inl 0) * matrix S M N x (.inl 2) := by
  rcases x with i | ⟨⟨x,i⟩,b⟩
  · exact corner i (fun e => n₀ (by rw [e])) (fun e => n₂ (by rw [e]))
  · simpa [matrix,combine,symU,partV,unit,h.diag,a.md,a.nd,sub_eq_add_neg] using marks i

theorem tiles (h : Conference S) (a : Split M N) :
    ∃ (V : Type) (_ : Fintype V) (K : V → V → ℤ),
      Board.Tile K ∧ Fintype.card V + 2 = 4*(2*Fintype.card T+1) := by
  obtain ⟨V,fV,K,hK,hc⟩ := FullPropus.tile_from_positions (hadamard h a)
    (a := .inl 0) (b := .inl 2) (by simp) rfl rfl (marked h a)
  refine ⟨V,fV,K,hK,?_⟩
  simp only [hc,Kiyasu.Index,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem simultaneous (h : Conference S) (a : Split M N)
    {n : ℕ} (size : 2*Fintype.card T+1 = n) :
    IsBookRamsey (n-1) n (4*n-1) ∧ IsBookRamsey (4*n-3) (4*n-1) (16*n-7) := by
  obtain ⟨V,fV,K,hK,hc⟩ := tiles h a
  refine ⟨Saturation.of_tile hK (by omega),?_⟩
  have e := exact_tile hK (n := 4*n-1) (by omega) (by omega) (by omega)
  rw [show 4*n-1-2 = 4*n-3 by omega,show 4*(4*n-1)-3 = 16*n-7 by omega] at e
  exact e

private theorem reindex {X T : Type} [Fintype X] [Fintype T]
    {S : X → X → ℤ} (h : Conference S) (e : T ≃ X) :
    Conference (fun i j => S (e i) (e j)) := by
  refine ⟨⟨fun _ _ => h.valid.1 _ _,fun _ _ ne => h.valid.2 _ _ (e.injective.ne ne)⟩,
    fun _ => h.diag _,?_,?_⟩
  · intro i
    exact (e.sum_comp (S (e i))).trans (h.balanced _)
  · intro i j ne
    exact (e.sum_comp (fun k => S (e i) k * S (e j) k)).trans (h.corr _ _ (e.injective.ne ne))

/-- The two conference orders are p^e and (p^e+1)/2. -/
theorem prime_power {X : Type} [Fintype X] {S : X → X → ℤ}
    (h : Conference S) (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : 2*Fintype.card X = p^e + 1) :
    IsBookRamsey (p^e + 1) (p^e + 2) (4*p^e + 7) ∧
    IsBookRamsey (4*p^e + 5) (4*p^e + 7) (16*p^e + 25) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  obtain ⟨T,iT,dT,M,N,a,r⟩ := field_split (GaloisField p e) (by rw [card]; exact hq)
  let i : T ≃ X := Fintype.equivOfCardEq (by omega)
  have result := simultaneous (n := p^e+2) (reindex h i) a (by omega)
  rw [show p^e+2-1 = p^e+1 by omega,show 4*(p^e+2)-1 = 4*p^e+7 by omega,
    show 4*(p^e+2)-3 = 4*p^e+5 by omega,show 16*(p^e+2)-7 = 16*p^e+25 by omega] at result
  exact result

theorem two_powers (p e r k : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (hr : r.Prime) (hk : k ≠ 0) (hu : r^k % 4 = 1)
    (size : 2*r^k = p^e + 1) :
    IsBookRamsey (p^e + 1) (p^e + 2) (4*p^e + 7) ∧
    IsBookRamsey (4*p^e + 5) (4*p^e + 7) (16*p^e + 25) := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨F,fF,S,c,h⟩ := has_conference_of_prime_power r k hk hu
  exact prime_power h p e hp he hq (by rw [c,size])

end Book.Kiyasu.Symmetric

/-! ## KiyasuMore -/

/-!
# Concrete pairs from both marked frames

The conference inputs have orders 117, 121, 229, and 289. The skew
conference inputs have orders 148 and 196.
-/

namespace Book

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem simultaneous_235_939 :
    IsBookRamsey 234 235 939 ∧ IsBookRamsey 937 939 3753 :=
  Kiyasu.Symmetric.prime_power Ridge117.conference 233 1 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem simultaneous_243_971 :
    IsBookRamsey 242 243 971 ∧ IsBookRamsey 969 971 3881 :=
  Kiyasu.Symmetric.two_powers 241 1 11 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem simultaneous_295_1179 :
    IsBookRamsey 294 295 1179 ∧ IsBookRamsey 1177 1179 4713 :=
  Kiyasu.prime_power GoodBlocks.checked148 293 1 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem simultaneous_391_1563 :
    IsBookRamsey 390 391 1563 ∧ IsBookRamsey 1561 1563 6249 :=
  Kiyasu.prime_power GoodBlocks.checked196 389 1 (by decide) (by decide)
    (by decide) (by rw [Fintype.card_fin]; decide)

theorem simultaneous_459_1835 :
    IsBookRamsey 458 459 1835 ∧ IsBookRamsey 1833 1835 7337 :=
  Kiyasu.Symmetric.two_powers 457 1 229 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem simultaneous_579_2315 :
    IsBookRamsey 578 579 2315 ∧ IsBookRamsey 2313 2315 9257 :=
  Kiyasu.Symmetric.two_powers 577 1 17 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Book
