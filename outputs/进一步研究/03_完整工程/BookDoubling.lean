import BookRamsey
import BookBipartite

/-! ## BipDoubleConference -/

/-!
# Eight layers and four extra points for a conference graph

For a conference graph with q vertices and sign matrix A, take

    [ B                1ᵀ ⊗ Tᵀ        ]
    [ 1 ⊗ T            A ⊗ H + I ⊗ C  ].

Unlike A, the blocks H and C need not be symmetric. Row and column
conditions are checked separately using only the four small blocks.
This gives b(K₂,₂q₊₂) = 8q+5, including q = 137.
-/

namespace Book.BipDouble
open Finset

/-- Bits in a row are read from the least significant end. Set bits give −1. -/
private def readSign {m : ℕ} (a : ℕ) (i : Fin m) : ℤ :=
  if a.testBit i.val then -1 else 1

def B (i j : Fin 4) : ℤ := readSign (![3,5,10,12] i) j
def T (i : Fin 8) (j : Fin 4) : ℤ := readSign (![1,2,4,7,8,11,13,14] i) j
def H (i j : Fin 8) : ℤ := readSign (![0,77,102,113,212,195,232,165] i) j
def C (i j : Fin 8) : ℤ := readSign (![94,211,61,148,167,50,69,11] i) j

private def pairT (i j : Fin 8) : ℤ := ∑ k, T i k * T j k

private def mix (U V : Fin 8 → Fin 8 → ℤ) (i j : Fin 8) : ℤ :=
  ∑ k, U i k * V j k

/-- These are the only tests that depend on the orientation. -/
private structure Checks (U V : Fin 8 → Fin 8 → ℤ) : Prop where
  fullU : ∀ i j, Sign (U i j)
  fullV : ∀ i j, Sign (V i j)
  rows : ∀ i, (∑ k, T i k) + (∑ k, V i k) = 0
  mixed : ∀ i j, (∑ k, B i k * T j k) + (∑ k, T k i * V j k) ≤ 0
  orth : ∀ i j, i ≠ j → dot U i j = 0
  same : ∀ i j, i ≠ j → pairT i j + dot V i j ≤ 0
  diff : ∀ i j (a : Bool), pairT i j +
    (if a then 1 else -1) * (mix U V i j + mix V U i j) ≤ dot U i j

private theorem bSymm : ∀ i j, B i j = B j i := by decide +kernel
private theorem bFull : ∀ i j, Sign (B i j) := by unfold Sign; decide +kernel
private theorem tFull : ∀ i j, Sign (T i j) := by unfold Sign; decide +kernel
private theorem bRows : ∀ i, (∑ j, B i j) = 0 := by decide +kernel
private theorem tCols : ∀ j, (∑ i, T i j) = 0 := by decide +kernel
private theorem corner : ∀ i j, i ≠ j → dot B i j ≤ 0 := by decide +kernel
private theorem extra : ∀ i j, i ≠ j → (∑ k, T k i * T k j) ≤ 0 := by decide +kernel

section Tests
set_option maxRecDepth 10000
set_option maxHeartbeats 3600000

private theorem check_rows : Checks H C := by
  constructor
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  all_goals decide +kernel

private theorem check_cols : Checks (Bip.tr H) (Bip.tr C) := by
  constructor
  · unfold Sign; decide +kernel
  · unfold Sign; decide +kernel
  all_goals decide +kernel

end Tests

variable {X : Type} [Fintype X] [DecidableEq X] (A : X → X → ℤ)
    (U V : Fin 8 → Fin 8 → ℤ)

abbrev Index (X : Type) := Fin 4 ⊕ (X × Fin 8)

def array : Index X → Index X → ℤ
  | .inl i, .inl j => B i j
  | .inl i, .inr (_,j) => T j i
  | .inr (_,i), .inl j => T i j
  | .inr (x,i), .inr (y,j) => A x y * U i j + if x=y then V i j else 0

variable {A U V}

theorem transpose (h : Conference A) :
    Bip.tr (array A U V) = array A (Bip.tr U) (Bip.tr V) := by
  funext u v
  rcases u with i|⟨x,i⟩ <;> rcases v with j|⟨y,j⟩
  · exact bSymm j i
  · rfl
  · rfl
  · simp only [Bip.tr,array,h.valid.1 y x,eq_comm (a := y) (b := x)]

private theorem full (h : Conference A) (c : Checks U V) : Bip.Full (array A U V) := by
  rintro (i|⟨x,i⟩) (j|⟨y,j⟩)
  · exact bFull i j
  · exact tFull j i
  · exact tFull i j
  · by_cases e : x=y
    · subst y
      simpa [array,h.diag] using c.fullV i j
    rcases h.valid.2 x y e with a|a <;> rcases c.fullU i j with b|b <;>
      simp [array,e,a,b,Sign]

private theorem sum_cell (h : Conference A) (x : X) (i j : Fin 8) :
    (∑ y : X, array A U V (.inr (x,i)) (.inr (y,j))) = V i j := by
  have a : ∑ y, A x y = 0 := h.balanced _
  simp [array,sum_add_distrib,← sum_mul,a]

private theorem rows (h : Conference A) (c : Checks U V) (u : Index X) :
    row (array A U V) u = 0 := by
  unfold row
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases u with i|⟨x,i⟩
  · simp [array,bRows,tCols]
  rw [sum_comm]
  simp_rw [sum_cell h]
  exact c.rows _

private theorem mixed_dot (h : Conference A) (c : Checks U V)
    (i : Fin 4) (x : X) (j : Fin 8) :
    dot (array A U V) (.inl i) (.inr (x,j)) ≤ 0 := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sum_comm]
  change (∑ k, B i k * T j k) +
    (∑ k, ∑ z : X, T k i * array A U V (.inr (x,j)) (.inr (z,k))) ≤ 0
  simp only [← mul_sum,sum_cell h]
  exact c.mixed _ _

private theorem products (h : Conference A) (x y : X) (i j : Fin 8) :
    dot (array A U V) (.inr (x,i)) (.inr (y,j)) =
      pairT i j + (dot A x y * dot U i j + A x y * (mix U V i j + mix V U i j)
      + if x=y then dot V i j else 0) := by
  have each (k : Fin 8) :
      (∑ z : X, array A U V (.inr (x,i)) (.inr (z,k)) *
        array A U V (.inr (y,j)) (.inr (z,k))) =
        dot A x y * (U i k * U j k) + A x y * (U i k * V j k) +
        A y x * (V i k * U j k) + (if x=y then V i k * V j k else 0) := by
    have e : (∑ z, (A x z * U i k) * (A y z * U j k)) =
        dot A x y * (U i k * U j k) := by
      unfold dot
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    simp only [array, add_mul, mul_add, sum_add_distrib, e]
    by_cases n : x=y
    · subst y
      simp [mul_ite,ite_mul]
      ring
    · simp [mul_ite,ite_mul,n]
      ring
  unfold dot
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]
  simp only [each,sum_add_distrib,← mul_sum,h.valid.1 y x]
  by_cases e : x=y <;> simp [e,dot,pairT,mix,array] <;> ring

private theorem nonpos (h : Conference A) (c : Checks U V)
    (x y : X) (i j : Fin 8) (hne : (x,i) ≠ (y,j)) :
    dot (array A U V) (.inr (x,i)) (.inr (y,j)) ≤ 0 := by
  rw [products h]
  by_cases e : x=y
  · subst y
    have ne : i ≠ j := fun g => hne (by rw [g])
    simpa [h.diag,c.orth _ _ ne] using c.same i j ne
  rw [h.corr _ _ e,ite_eq_right e]
  rcases h.valid.2 x y e with s|s
  · have t := c.diff i j false
    simp only [Bool.false_eq_true,↓reduceIte] at t
    rw [s]
    linarith only [t]
  · have t := c.diff i j true
    simp only [↓reduceIte] at t
    rw [s]
    linarith only [t]

private theorem good (h : Conference A) (c : Checks U V) : Bip.Good (array A U V) := by
  refine ⟨rows h c, ?_⟩
  rintro (i|⟨x,i⟩) (j|⟨y,j⟩) hne
  · have ne : i ≠ j := fun e => hne (by rw [e])
    unfold dot
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact add_nonpos (corner _ _ ne) (sum_nonpos (fun _ _ => extra _ _ ne))
  · exact mixed_dot h c _ _ _
  · have z : dot (array A U V) (.inr (x,i)) (.inl j) =
        dot (array A U V) (.inl j) (.inr (x,i)) := by
      unfold dot
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [z]
    exact mixed_dot h c _ _ _
  · exact nonpos h c x y i j (fun e => hne (congrArg Sum.inr e))

/-- The constructed matrix is balanced in both orientations and all inner
products of distinct rows or of distinct columns are nonpositive. -/
theorem checked (h : Conference A) :
    Bip.Full (array A H C) ∧ Bip.Good (array A H C) ∧ Bip.Good (Bip.tr (array A H C)) := by
  rw [transpose h]
  exact ⟨full h check_rows,good h check_rows,good h check_cols⟩

end Book.BipDouble

namespace Book.Bip

/-- For a conference graph of order q the value at n = 2q+2 is exact. -/
theorem double_conference {X : Type} [Fintype X] {A : X → X → ℤ}
    (h : Conference A) : IsRamsey (2*Fintype.card X+2) (8*Fintype.card X+5) := by
  classical
  obtain ⟨f,r,c⟩ := BipDouble.checked h
  rw [show 8*Fintype.card X+5 = 4*(2*Fintype.card X+2)-3 by omega]
  apply exact_of_good f r c (by omega)
  change Fintype.card (Fin 4 ⊕ (X × Fin 8)) + 4 = 4*(2*Fintype.card X+2)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

/-- Paley specialization, with no additional residue condition modulo eight. -/
theorem double_conference_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) :
    IsRamsey (2*p^e+2) (8*p^e+5) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨X,iX,A,hc,h⟩ := has_conference_of_prime_power p e he hq
  simpa only [hc] using double_conference h

theorem value_276 : IsRamsey 276 1101 :=
  double_conference_prime_power 137 1 (by decide) (by decide) (by decide)

end Book.Bip

/-! ## BipOrder -/

/-!
# Twice a prime power plus two, and doubling a skew conference order
-/

namespace Book.BipSkew
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {S : X → X → ℤ}

/-- The four blocks are S, S+I, S−I, −S. -/
def twice (S : X → X → ℤ) : X × Bool → X × Bool → ℤ
  | (x,false),(y,false) => S x y
  | (x,false),(y,true) => S x y + if x=y then 1 else 0
  | (x,true),(y,false) => S x y - if x=y then 1 else 0
  | (x,true),(y,true) => -S x y

theorem Conference.twice (h : Conference S) :
    Conference (BipSkew.twice S) := by
  constructor
  · rintro ⟨x,b⟩
    cases b <;> simp [BipSkew.twice,h.diag]
  · rintro ⟨x,b⟩ ⟨y,c⟩ e
    by_cases z : x=y
    · subst y
      have bc : b ≠ c := fun f => e (by rw [f])
      cases b <;> cases c <;> first | contradiction | simp [BipSkew.twice,h.diag,Sign]
    rcases h.sign x y z with a|a <;> cases b <;> cases c <;>
      simp [BipSkew.twice,a,z,Sign]
  · rintro ⟨x,b⟩ ⟨y,c⟩
    cases b <;> cases c <;> simp only [BipSkew.twice,h.skew y x,eq_comm (a := y) (b := x)] <;> ring
  · rintro ⟨x,b⟩ ⟨y,c⟩ ne
    by_cases z : x=y
    · subst y
      have bc : b ≠ c := fun f => ne (by rw [f])
      cases b <;> cases c <;> try contradiction
      all_goals
        unfold dot
        rw [Fintype.sum_prod_type]
        apply sum_eq_zero
        intro k _
        by_cases v : x=k
        · subst k
          simp [BipSkew.twice,h.diag]
        · simp only [Fintype.sum_bool,BipSkew.twice,ite_eq_right v]
          ring
    have q : (∑ k, S x k * S y k) = 0 := h.orth x y z
    cases b <;> cases c <;> unfold dot <;>
      rw [Fintype.sum_prod_type] <;>
      simp only [Fintype.sum_bool,BipSkew.twice,sub_mul,mul_sub,mul_neg,neg_mul,add_mul,
        mul_add,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,sum_add_distrib,
        sum_sub_distrib,sum_neg_distrib,sum_ite_eq,mem_univ,↓reduceIte,q,
        ite_eq_right z,h.skew y x] <;> ring

omit [DecidableEq X] in
/-- Any skew conference matrix can be doubled any number of times. -/
theorem Conference.powers (h : Conference S) (k : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (T : Y → Y → ℤ), Conference T ∧
      Fintype.card Y = 2^k * Fintype.card X := by
  classical
  induction k with
  | zero => exact ⟨X,_,S,h,by simp⟩
  | succ k ih =>
    obtain ⟨Y,iY,T,g,s⟩ := ih
    refine ⟨Y × Bool,_,_,g.twice,?_⟩
    rw [Fintype.card_prod,Fintype.card_bool,s,pow_succ]
    ring

end Book.BipSkew

namespace Book.Bip

theorem skew_powers {X : Type} [Fintype X] {S : X → X → ℤ} {n : ℕ}
    (h : BipSkew.Conference S) (hn : Fintype.card X = n) (big : 2 ≤ n) (k : ℕ) :
    IsRamsey (2^k*n) (4*(2^k*n)-3) := by
  obtain ⟨Y,fY,T,t,sz⟩ := h.powers k
  have z : 1 ≤ 2^k := by exact pow_pos (by decide : 0 < (2:ℕ)) k
  have u := Nat.mul_le_mul_right n z
  exact of_skew t (by omega) (by rw [sz,hn])

theorem value_248 : IsRamsey 248 989 :=
  skew_powers (n := 124) GoodBlocks.checked124 (by decide) (by decide) 1

/-- Every prime p, every positive exponent e, all residue classes. -/
theorem twice_power_plus_two (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    IsRamsey (2*p^e+2) (8*p^e+5) := by
  rcases hp.eq_two_or_odd with rfl|h
  · have a := golay_family e 0 0
    simp only [pow_zero,mul_one] at a
    rwa [show 4*(2*2^e+2)-3 = 8*2^e+5 by omega] at a
  have odd : p^e % 2 = 1 := by rw [Nat.pow_mod,h,one_pow]; rfl
  rcases show p^e%4=1 ∨ p^e%4=3 by omega with r|r
  · exact double_conference_prime_power p e hp he r
  have t := twice_skew_prime_power p e 1 hp he r
  rwa [show 2^1*(p^e+1)=2*p^e+2 by omega,
    show 4*(2*p^e+2)-3 = 8*p^e+5 by omega] at t

end Book.Bip
