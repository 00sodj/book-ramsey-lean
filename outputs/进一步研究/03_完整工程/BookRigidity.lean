import BookRamsey
import BookSaturation

/-! ## HadamardBoxes -/

/-!
# Monochromatic rectangles and three fixed signs in a Hadamard matrix

The first estimate follows by adding columns and computing the squared
norm. The next two estimates count products of entries in two or three
distinct columns. The underlying bounds use only orthogonality.
-/

namespace Book.Puncture
open Finset Barrier
variable {I : Type} [Fintype I] {A : I → I → ℤ}

theorem signs {a b : ℤ} (s : Sign a) (t : Sign b) : Sign (a*b) := by
  rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> unfold Sign <;> decide

theorem sq_sign {a : ℤ} (s : Sign a) : a*a=1 := by
  rcases s with rfl|rfl <;> decide

private theorem square (h : Hadamard A) (i : I) : dot A i i = Fintype.card I := by
  simp [dot,fun j => sq_sign (h.sign i j)]

theorem rectangle (h : Hadamard A) (L R : Finset I) {c : ℤ}
    (s : Sign c) (w : ∀ i ∈ L, ∀ j ∈ R, A i j = c) :
    L.card * R.card ≤ Fintype.card I := by
  classical
  let g : I → ℤ := fun j => ∑ i ∈ L, A i j
  have total : ∑ j, g j ^ 2 = (L.card : ℤ) * Fintype.card I := by
    have z (i : I) (hi : i ∈ L) : ∑ k ∈ L, dot A i k = Fintype.card I := by
      rw [sum_eq_single_of_mem i hi (fun k _ ne => h.orth i k ne.symm),square h]
    calc
      _ = ∑ i ∈ L, ∑ j, ∑ k ∈ L, A i j * A k j := by
        simp only [g,sq,sum_mul,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          sum_congr rfl fun k _ => mul_comm _ _
      _ = ∑ i ∈ L, ∑ k ∈ L, dot A i k := by
        apply sum_congr rfl
        intro i _
        unfold dot
        rw [sum_comm]
      _ = ∑ _ ∈ L, (Fintype.card I : ℤ) := sum_congr rfl z
      _ = _ := by simp
  have sub : (R.card:ℤ)*L.card^2 ≤ (L.card:ℤ)*Fintype.card I := by
    rw [← total]
    calc
      _ = ∑ _ ∈ R, (L.card:ℤ)^2 := by simp
      _ = ∑ j ∈ R, g j ^ 2 := by
        apply sum_congr rfl
        intro j hj
        have k : g j = L.card*c := by
          have q := sum_congr (s₁ := L) rfl (fun i hi => w i hi j hj)
          simpa [g] using q
        rw [k]
        rcases s with rfl|rfl <;> ring
      _ ≤ ∑ j, g j ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _)
  by_cases e : L.card = 0
  · simp [e]
  have pos : 0 < (L.card:ℤ) := by omega
  have k : (L.card:ℤ)*R.card ≤ Fintype.card I := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  exact_mod_cast k

theorem col_pair (h : Hadamard A) {a b : I} (ne : a ≠ b) :
    ∑ j, A j a * A j b = 0 := by
  simp_rw [h.symm _ a,h.symm _ b]
  exact h.orth a b ne

private theorem allowance (g : I → ℤ) (nonneg : ∀ i, 0 ≤ g i)
    (tot : ∑ i, g i = Fintype.card I) (L : Finset I) (m : ℕ)
    (full : ∀ i ∈ L, g i = m) : m*L.card ≤ Fintype.card I := by
  have z : (m:ℤ)*L.card ≤ Fintype.card I := by
    calc
      _ = ∑ _ ∈ L, (m:ℤ) := by simp [mul_comm]
      _ = ∑ j ∈ L, g j := sum_congr rfl fun j hj => (full j hj).symm
      _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ L) fun j _ _ => nonneg j
      _ = _ := tot
  exact_mod_cast z

theorem two_cols (h : Hadamard A) {a b : I} (ne : a ≠ b) (L : Finset I)
    {t : ℤ} (st : Sign t) (g : ∀ i ∈ L, A i a * A i b = t) :
    2*L.card ≤ Fintype.card I := by
  refine allowance (fun i => 1+t*(A i a*A i b)) ?_ ?_ L 2 ?_
  · intro i
    rcases signs st (signs (h.sign i a) (h.sign i b)) with w|w <;> omega
  · simp [sum_add_distrib,← mul_sum,col_pair h ne]
  intro i hi
  rw [g i hi,sq_sign st]
  decide

theorem three_cols (h : Hadamard A) {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (L : Finset I) {u v w : ℤ} (su : Sign u) (sv : Sign v) (sw : Sign w)
    (g : ∀ i ∈ L, A i a = u ∧ A i b = v ∧ A i c = w) :
    4*L.card ≤ Fintype.card I := by
  let x i := u*A i a
  let y i := v*A i b
  let z i := w*A i c
  let f (i : I) := 1+u*v*(A i a*A i b)+u*w*(A i a*A i c)+v*w*(A i b*A i c)
  refine allowance f ?_ ?_ L 4 ?_
  · intro i
    have q : f i = 1+x i*y i + x i*z i + y i*z i := by unfold f x y z; ring
    rw [q]
    have sx : Sign (x i) := signs su (h.sign i a)
    have sy : Sign (y i) := signs sv (h.sign i b)
    have sz : Sign (z i) := signs sw (h.sign i c)
    rcases sx with e|e <;> rcases sy with k|k <;> rcases sz with j|j <;>
      rw [e,k,j] <;> decide
  · simp [f,sum_add_distrib,← mul_sum,col_pair h ab,col_pair h ac,col_pair h bc]
  intro i hi
  obtain ⟨r,s,t⟩ := g i hi
  unfold f
  rw [r,s,t,sq_sign (signs su sv),sq_sign (signs su sw),sq_sign (signs sv sw)]
  decide

end Book.Puncture

/-! ## HadamardDeletion -/

/-!
# Two arbitrary deletions from a symmetric Hadamard matrix

The two deleted positions are called P and Q. We keep the diagonal
entries of the principal submatrix. In a colouring avoiding both books,
a row statistic is an odd integer. On each of its sign classes, two
different pairs of boundary signs force a single colour.
-/

namespace Book.Puncture
open Finset Barrier MarkedHadamard
variable {T : Type} [Fintype T] {H : Index T → Index T → ℤ} {n : ℕ}

def kept (H : Index T → Index T → ℤ) (i j : T) := H (old i) (old j)
def P (H : Index T → Index T → ℤ) (i : T) := H (old i) none
def Q (H : Index T → Index T → ℤ) (i : T) := H (old i) (some none)
def offset (H : Index T → Index T → ℤ) (i : T) := row (kept H) i - 1 - 2*kept H i i

/-- The precise pointwise restriction supplied by the two page bounds. -/
def Tight (H : Index T → Index T → ℤ) : Prop := ∀ i j, i ≠ j →
  kept H i j * (offset H i + offset H j) ≤ P H i * P H j + Q H i * Q H j

theorem kept_signed (h : Hadamard H) : Signed (kept H) :=
  ⟨fun _ _ => h.symm _ _,fun _ _ => h.sign _ _⟩

theorem products (h : Hadamard H) (i j : T) (ne : i ≠ j) :
    dot (kept H) i j = -(P H i * P H j) - Q H i * Q H j := by
  have a := h.orth (old i) (old j) (by simpa [old] using ne)
  unfold dot at a
  rw [Fintype.sum_option,Fintype.sum_option] at a
  change P H i * P H j + (Q H i * Q H j + dot (kept H) i j) = 0 at a
  omega

theorem tight_of_avoid {c : T → T → Bool} (h : Hadamard H) (sz : Fintype.card T + 2 = 4*n)
    (col : ∀ i j, i ≠ j → kept H i j = val (c i j))
    (red : ¬Contains c false (n-1)) (blue : ¬Contains c true n) : Tight H := by
  classical
  intro i j ne
  have v : Valid (kept H) := ⟨(kept_signed h).symm,fun _ _ _ => h.sign _ _⟩
  have d := four_pages v ne (rfl : kept H i j = kept H i j)
  rw [products h i j ne] at d
  unfold offset
  rcases v.2 i j ne with u|u
  · have b : (pages (kept H) (-1) i j).card < n-1 := by
      by_contra! t
      exact red ((contains_iff col false (n-1)).mpr ⟨i,j,ne,u,t⟩)
    rw [u] at d ⊢
    omega
  have b : (pages (kept H) 1 i j).card < n := by
    by_contra! t
    exact blue ((contains_iff col true n).mpr ⟨i,j,ne,u,t⟩)
  rw [u] at d ⊢
  omega

theorem offset_ne (h : Hadamard H) (size : Fintype.card T + 2 = 4*n) (i : T) :
    offset H i ≠ 0 := by
  have t := mod_sum 2 (kept H i) (fun _ => 1) (fun j => by
    rcases (kept_signed h).sign i j with u|u <;> rw [u]; decide)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at t
  unfold offset row
  omega

def side (H : Index T → Index T → ℤ) (s : ℤ) := univ.filter (fun i => 0 < s * offset H i)

theorem size_sides (h : Hadamard H) (size : Fintype.card T + 2 = 4*n) :
    (side H 1).card + (side H (-1)).card = Fintype.card T := by
  have k : side H (-1) = univ.filter (fun i => ¬ 0 < 1 * offset H i) := by
    ext i
    have e := offset_ne h size i
    simp [side]
    omega
  rw [k,side,card_filter_add_card_filter_not,card_univ]

variable {s : ℤ} {i j : T}

theorem forced (h : Hadamard H) (a : Tight H) (ss : Sign s) (ne : i ≠ j)
    (x : i ∈ side H s) (y : j ∈ side H s) (c : kept H i j ≠ -s) :
    P H i = P H j ∧ Q H i = Q H j ∧ offset H i = s := by
  have e : kept H i j = s := by
    rcases (kept_signed h).sign i j with u|u <;> rcases ss with t|t <;> omega
  have r := a i j ne
  rw [e,mul_add] at r
  have p : P H i * P H j ≤ 1 := by
    rcases signs (show Sign (P H i) from h.sign _ _) (show Sign (P H j) from h.sign _ _) with v|v <;> omega
  have q : Q H i * Q H j ≤ 1 := by
    rcases signs (show Sign (Q H i) from h.sign _ _) (show Sign (Q H j) from h.sign _ _) with v|v <;> omega
  have b := (mem_filter.mp x).2
  have d := (mem_filter.mp y).2
  have eq (v w : ℤ) (nv : Sign v) (nw : Sign w) (k : v*w = 1) : v = w := by
    rcases nv with rfl|rfl <;> rcases nw with rfl|rfl <;> first | rfl | contradiction
  refine ⟨eq _ _ (h.sign _ _) (h.sign _ _) ?_,eq _ _ (h.sign _ _) (h.sign _ _) ?_,?_⟩
  · omega
  · omega
  have k : s*offset H i = 1 := by omega
  rcases ss with rfl|rfl <;> omega

/-- A monochromatic rectangle lying entirely in the retained array. -/
theorem box (h : Hadamard H) (L R : Finset T) {a : ℤ} (sa : Sign a)
    (g : ∀ i ∈ L, ∀ j ∈ R, kept H i j = a) :
    L.card*R.card ≤ Fintype.card T+2 := by
  classical
  let f : T ↪ Index T := ⟨old,by intro i j; simp [old]⟩
  have v := rectangle h (L.map f) (R.map f) sa (by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    exact g x hx y hy)
  simpa [Index] using v

theorem fixed_pair (h : Hadamard H) (L : Finset T) {a : ℤ} (sa : Sign a)
    (w : ∀ i ∈ L, P H i * Q H i = a) :
    2*L.card ≤ Fintype.card T+2 := by
  classical
  let f : T ↪ Index T := ⟨old,by intro i j; simp [old]⟩
  have v := two_cols h (a := none) (b := some none) (by simp) (L.map f) sa (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact w x hx)
  simpa [Index] using v

theorem fixed_three (h : Hadamard H) (L : Finset T) (j : T)
    {a b c : ℤ} (sa : Sign a) (sb : Sign b) (sc : Sign c)
    (w : ∀ i ∈ L, P H i = a ∧ Q H i = b ∧ kept H i j = c) :
    4*L.card ≤ Fintype.card T+2 := by
  classical
  let f : T ↪ Index T := ⟨old,by intro i j; simp [old]⟩
  have v := three_cols h (a := none) (b := some none) (c := old j)
    (by simp) (by simp [old]) (by simp [old]) (L.map f) sa sb sc (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact w x hx)
  simpa [Index] using v

end Book.Puncture

/-! ## HadamardCells -/

/-!
# Concentration in one boundary class on each side
-/

namespace Book.Puncture
open Finset Barrier MarkedHadamard
variable {T : Type} [Fintype T] {H : Index T → Index T → ℤ} {n : ℕ}

omit [Fintype T] in
private theorem half (S : Finset T) (f : T → ℤ) (h : ∀ i, Sign (f i)) :
    ∃ a : ℤ, Sign a ∧ S.card ≤ 2*(S.filter fun i => f i = a).card := by
  have eq : S.filter (fun i => ¬f i = 1) = S.filter (fun i => f i = -1) := by
    ext i
    simp only [mem_filter]
    have g := h i
    rcases g with k|k <;> simp [k]
  have w := card_filter_add_card_filter_not (s := S) (fun i => f i = 1)
  rw [eq] at w
  by_cases b : S.card ≤ 2*(S.filter fun i => f i = 1).card
  · exact ⟨1,.inr rfl,b⟩
  exact ⟨-1,.inl rfl,by omega⟩

private theorem quarter (h : Hadamard H) (S : Finset T) :
    ∃ a b : ℤ, Sign a ∧ Sign b ∧
      S.card ≤ 4*(S.filter (fun i => P H i = a ∧ Q H i = b)).card := by
  obtain ⟨a,sa,u⟩ := half S (P H) (fun _ => h.sign _ _)
  obtain ⟨b,sb,v⟩ := half (S.filter fun i => P H i = a) (Q H) (fun _ => h.sign _ _)
  rw [filter_filter] at v
  exact ⟨a,b,sa,sb,by omega⟩

/-- A cell occupying at least a quarter of a large side must
in fact have more than n members. -/
private theorem count {k d l : ℕ} (n8 : 8 ≤ n) (large : 2*n ≤ k+2)
    (many : k ≤ 4*l) (split : k = l+d) (ineq : l*d ≤ 4*n) : n < l := by
  by_contra! le
  have p : (0:ℤ) ≤ 2*l-(n:ℤ)+1 := by omega
  have q : (0:ℤ) ≤ 3*(n:ℤ)-3-2*l := by omega
  have r : (0:ℤ) ≤ (d:ℤ)+l-2*n+2 := by omega
  have u : (l:ℤ)*d ≤ 4*(n:ℤ) := by exact_mod_cast ineq
  have v : (8:ℤ) ≤ n := by omega
  nlinarith [mul_nonneg p q,mul_nonneg r (Int.natCast_nonneg l),
    mul_self_nonneg ((n:ℤ)-8)]

variable {s : ℤ}

private theorem cluster (h : Hadamard H) (size : Fintype.card T + 2 = 4*n)
    (n8 : 8 ≤ n) (t : Tight H) (ss : Sign s) (large : 2*n ≤ (side H s).card+2) :
    ∃ a b, Sign a ∧ Sign b ∧ ∀ i ∈ side H s, P H i = a ∧ Q H i = b := by
  classical
  let S := side H s
  obtain ⟨a,b,sa,sb,many⟩ := quarter h S
  let L := S.filter (fun i => P H i = a ∧ Q H i = b)
  have pick (i : T) (hi : i ∈ L) : i ∈ side H s ∧ P H i = a ∧ Q H i = b := mem_filter.mp hi
  have flip : Sign (-s) := by rcases ss with rfl|rfl <;> unfold Sign <;> decide
  have col (i : T) (hi : i ∈ L) (j : T) (hj : j ∈ S \ L) : kept H i j = -s := by
    obtain ⟨ins,pi,qi⟩ := pick i hi
    obtain ⟨js,jl⟩ := mem_sdiff.mp hj
    have ne : i ≠ j := by rintro rfl; contradiction
    by_contra d
    obtain ⟨v,w,_⟩ := forced h t ss ne ins js d
    exact jl (mem_filter.mpr ⟨js,v.symm.trans pi,w.symm.trans qi⟩)
  have bound := box h L (S \ L) flip col
  rw [size] at bound
  have z : n < L.card := by
    apply count n8 large many _ bound
    have sub : L ⊆ S := filter_subset _ _
    change S.card = L.card + (S \ L).card
    have w := card_le_card sub
    rw [card_sdiff_of_subset sub]
    omega
  refine ⟨a,b,sa,sb,fun j hj => ?_⟩
  by_contra d
  have out : j ∈ S \ L := mem_sdiff.mpr ⟨hj,fun e => d (pick j e).2⟩
  have v := fixed_three h L j sa sb flip (fun i hi =>
    ⟨(pick i hi).2.1,(pick i hi).2.2,col i hi j out⟩)
  omega

private theorem size_side (h : Hadamard H) (size : Fintype.card T + 2 = 4*n)
    (n8 : 8 ≤ n) (t : Tight H) (ss : Sign s) : (side H s).card ≤ 2*n := by
  by_contra! g
  obtain ⟨a,b,sa,sb,w⟩ := cluster h size n8 t ss (by omega)
  have u := fixed_pair h (side H s) (signs sa sb) (fun i hi => by rw [(w i hi).1,(w i hi).2])
  omega

theorem each_side (h : Hadamard H) (size : Fintype.card T + 2 = 4*n)
    (n8 : 8 ≤ n) (t : Tight H) (ss : Sign s) :
    ∃ a b, Sign a ∧ Sign b ∧
      ∀ i ∈ side H s, P H i = a ∧ Q H i = b ∧ offset H i = s := by
  classical
  have k := size_sides h size
  have m := size_side h size n8 t (show Sign 1 from .inr rfl)
  have v := size_side h size n8 t (show Sign (-1) from .inl rfl)
  have large : 2*n ≤ (side H s).card+2 := by rcases ss with rfl|rfl <;> omega
  obtain ⟨a,b,sa,sb,w⟩ := cluster h size n8 t ss large
  refine ⟨a,b,sa,sb,fun i hi => ⟨(w i hi).1,(w i hi).2,?_⟩⟩
  by_contra d
  have flip : Sign (-s) := by rcases ss with rfl|rfl <;> unfold Sign <;> decide
  have z := fixed_three h ((side H s).erase i) i sa sb flip (by
    intro j hj
    obtain ⟨ne,js⟩ := mem_erase.mp hj
    refine ⟨(w j js).1,(w j js).2,?_⟩
    rw [(kept_signed h).symm]
    by_contra c
    exact d (forced h t ss ne.symm hi js c).2.2)
  rw [card_erase_of_mem hi] at z
  omega

theorem boundary (h : Hadamard H) (size : Fintype.card T + 2 = 4*n)
    (n8 : 8 ≤ n) (t : Tight H) :
    (∀ i, Sign (offset H i)) ∧
    ((∃ a, Sign a ∧ ∀ i, P H i = a) ∨ (∃ b, Sign b ∧ ∀ i, Q H i = b)) := by
  obtain ⟨a,b,sa,sb,x⟩ := each_side h size n8 t (show Sign 1 from .inr rfl)
  obtain ⟨c,d,sc,sd,y⟩ := each_side h size n8 t (show Sign (-1) from .inl rfl)
  have splitCases (i : T) : (P H i = a ∧ Q H i = b ∧ offset H i = 1) ∨
      (P H i = c ∧ Q H i = d ∧ offset H i = -1) := by
    rcases lt_or_gt_of_ne (offset_ne h size i) with u|u
    · exact .inr (y i (by simp [side,u]))
    exact .inl (x i (by simp [side,u]))
  constructor
  · intro i
    rcases splitCases i with u|u
    · exact .inr u.2.2
    exact .inl u.2.2
  by_cases same : a = c
  · left
    exact ⟨c,sc,fun i => (splitCases i).elim (fun e => e.1.trans same) (fun e => e.1)⟩
  by_cases eq : b = d
  · right
    exact ⟨d,sd,fun i => (splitCases i).elim (fun e => e.2.1.trans eq) (fun e => e.2.1)⟩
  have ac : c = -a := by unfold Sign at sa sc; omega
  have bd : d = -b := by unfold Sign at sb sd; omega
  have v := fixed_pair h univ (signs sa sb) (by
    intro i _
    rcases splitCases i with u|u
    · rw [u.1,u.2.1]
    rw [u.1,u.2.1,ac,bd,neg_mul_neg])
  rw [card_univ] at v
  omega

end Book.Puncture

/-! ## HadamardRigidity -/

/-!
# Rigidity after deleting two rows and the same columns

For a symmetric sign Hadamard matrix of order 4n with n at least eight,
a retained principal matrix avoids the two books if and only if it is a
tile. In particular this construction cannot work for even n, even with
arbitrary simultaneous sign switching before or after the deletions.
-/

namespace Book.Puncture
open Finset Barrier MarkedHadamard
variable {T : Type} [Fintype T] {H : Index T → Index T → ℤ} {n : ℕ}

private theorem trace_arith {N k z : ℤ} (size : 16 < N)
    (sq : z^2 = N * k^2) (a : z = 2-N ∨ z = 4-N) : False := by
  rcases a with u|u
  · rw [u] at sq
    have lo : N-4 < k^2 := by
      by_contra! v
      nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ N by omega)]
    have hi : k^2 < N-3 := by
      by_contra! v
      nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ N by omega)]
    omega
  rw [u] at sq
  have lo : N-8 < k^2 := by
    by_contra! v
    nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ N by omega)]
  have hi : k^2 < N-7 := by
    by_contra! v
    nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ N by omega)]
  omega

private theorem positive_corner (h : Hadamard H) (size : Fintype.card T+2 = 4*n)
    (n8 : 8 ≤ n) (corner : H none none = 1 ∨ H (some none) (some none) = 1)
    (minus : ∀ i, kept H i i = -1) : False := by
  have card : Fintype.card (Index T) = Fintype.card T+2 := by simp [Index]
  obtain ⟨k,hk⟩ := trace_square h (by omega)
  have w : trace H = H none none + H (some none) (some none) - Fintype.card T := by
    unfold trace
    rw [Fintype.sum_option,Fintype.sum_option]
    change H none none + (H (some none) (some none) + ∑ i, kept H i i) = _
    simp only [minus,sum_const,card_univ,nsmul_eq_mul]
    ring
  have a := h.sign none none
  have b := h.sign (some none) (some none)
  unfold Sign at a b
  exact trace_arith (by omega) hk (by omega)

private theorem rows_P (h : Hadamard H) {a : ℤ} (s : Sign a) (p : ∀ i, P H i = a) (i : T) :
    Sign (row (kept H) i + H none none) := by
  have w := h.orth (old i) none (by simp [old])
  unfold dot at w
  rw [Fintype.sum_option,Fintype.sum_option] at w
  have u (j : T) : H none (old j) = a := (h.symm _ _).trans (p j)
  change P H i * H none none + (Q H i * H none (some none) +
    ∑ j, kept H i j * H none (old j)) = 0 at w
  simp only [u,p,← sum_mul] at w
  have sg : Sign (Q H i * H none (some none)) := signs (h.sign _ _) (h.sign _ _)
  unfold Sign row
  rcases s with rfl|rfl <;> rcases sg with z|z <;> omega

private theorem rows_Q (h : Hadamard H) {b : ℤ} (s : Sign b) (q : ∀ i, Q H i = b) (i : T) :
    Sign (row (kept H) i + H (some none) (some none)) := by
  have w := h.orth (old i) (some none) (by simp [old])
  unfold dot at w
  rw [Fintype.sum_option,Fintype.sum_option] at w
  have u (j : T) : H (some none) (old j) = b := (h.symm _ _).trans (q j)
  change P H i * H (some none) none + (Q H i * H (some none) (some none) +
    ∑ j, kept H i j * H (some none) (old j)) = 0 at w
  simp only [u,q,← sum_mul] at w
  have sg : Sign (P H i * H (some none) none) := signs (h.sign _ _) (h.sign _ _)
  unfold Sign row
  rcases s with rfl|rfl <;> rcases sg with z|z <;> omega

theorem rigidity (h : Hadamard H) (size : Fintype.card T+2 = 4*n)
    (n8 : 8 ≤ n) (t : Tight H) : Board.Tile (kept H) := by
  obtain ⟨nz,constant⟩ := boundary h size n8 t
  have main (d : ℤ) (sd : Sign d) (c : H none none = d ∨ H (some none) (some none) = d)
      (r : ∀ i, Sign (row (kept H) i + d)) :
      ∀ i, row (kept H) i = 1 + kept H i i := by
    rcases sd with rfl|rfl
    · intro i
      have e := (kept_signed h).sign i i
      have v := nz i
      have w := r i
      unfold Sign at e v w
      unfold offset at v
      omega
    exfalso
    apply positive_corner h size n8 c
    intro i
    have e := (kept_signed h).sign i i
    have v := nz i
    have w := r i
    unfold Sign at e v w
    unfold offset at v
    omega
  refine ⟨kept_signed h,?_,?_⟩
  · rcases constant with ⟨a,sa,pa⟩|⟨b,sb,qb⟩
    · exact main _ (h.sign _ _) (.inl rfl) (rows_P h sa pa)
    exact main _ (h.sign _ _) (.inr rfl) (rows_Q h sb qb)
  intro i j ne
  rw [products h i j ne]
  have a : Sign (P H i * P H j) := signs (h.sign _ _) (h.sign _ _)
  have b : Sign (Q H i * Q H j) := signs (h.sign _ _) (h.sign _ _)
  rcases constant with ⟨v,sv,k⟩|⟨v,sv,k⟩
  · rw [k i,k j,sq_sign sv]
    unfold Sign at b
    omega
  rw [k i,k j,sq_sign sv]
  unfold Sign at a
  omega

theorem avoid_iff {c : T → T → Bool} (h : Hadamard H) (size : Fintype.card T+2 = 4*n)
    (n8 : 8 ≤ n) (col : ∀ i j, i ≠ j → kept H i j = val (c i j)) :
    (¬Contains c false (n-1) ∧ ¬Contains c true n) ↔ Board.Tile (kept H) := by
  classical
  refine ⟨fun a => rigidity h size n8 (tight_of_avoid h size col a.1 a.2),?_⟩
  intro tile
  have v : Valid (kept H) := ⟨tile.symm,fun i j _ => tile.sign i j⟩
  constructor
  all_goals
    rw [contains_iff col]
    rintro ⟨i,j,ne,u,lower⟩
    have a := four_pages v ne u
    have b := tile.bound i j ne
    have ri := tile.rows i
    have rj := tile.rows j
    simp only [val,↓reduceIte,Bool.false_eq_true] at a lower
    rcases tile.sign i i with k|k <;> rcases tile.sign j j with l|l <;> omega

theorem even (h : Hadamard H) (size : Fintype.card T+2 = 4*n)
    (n8 : 8 ≤ n) (par : n%2 = 0) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → kept H i j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n := by
  by_contra! b
  exact no_tile_six (by omega) ((avoid_iff h size n8 col).mp b)

variable {X : Type} [Fintype X] {A : X → X → ℤ}

def switched (A : X → X → ℤ) (e : Index T ≃ X) (d : T → ℤ) (i j : Index T) :=
  let s (x : Index T) := x.elim 1 (fun z => z.elim 1 d)
  s i * A (e i) (e j) * s j

theorem switch_hadamard (h : Hadamard A) (e : Index T ≃ X)
    {d : T → ℤ} (sd : ∀ i, Sign (d i)) : Hadamard (switched A e d) := by
  let s (x : Index T) := x.elim 1 (fun z => z.elim 1 d)
  have sn (i : Index T) : Sign (s i) := by
    rcases i with _|(_|x)
    · exact .inr rfl
    · exact .inr rfl
    exact sd x
  refine ⟨⟨?_,fun i j => signs (signs (sn i) (h.sign _ _)) (sn j)⟩,?_⟩
  · intro i j
    unfold switched
    rw [h.symm (e i) (e j)]
    ring
  intro i j ne
  have f (k : Index T) :
      switched A e d i k * switched A e d j k =
      s i*s j*(A (e i) (e k) * A (e j) (e k)) := by
    change s i*A (e i) (e k)*s k * (s j*A (e j) (e k)*s k) = _
    rcases sn k with a|a <;> rw [a] <;> ring
  have a : ∑ k, A (e i) (e k) * A (e j) (e k) = 0 :=
    (e.sum_comp (fun x => A (e i) x * A (e j) x)).trans (h.orth _ _ (e.injective.ne ne))
  simp only [dot,f,← mul_sum,a,mul_zero]

theorem even_switch (h : Hadamard A) (e : Index T ≃ X)
    (size : Fintype.card T+2 = 4*n) (n8 : 8 ≤ n) (par : n%2 = 0)
    {d : T → ℤ} (sd : ∀ i, Sign (d i)) {c : T → T → Bool}
    (col : ∀ i j, i ≠ j → d i * A (e (old i)) (e (old j)) * d j = val (c i j)) :
    Contains c false (n-1) ∨ Contains c true n :=
  even (switch_hadamard h e sd) size n8 par col

theorem at_64 (h : Hadamard A) (e : Index (Fin 254) ≃ X)
    {d : Fin 254 → ℤ} (sd : ∀ i, Sign (d i)) {c : Fin 254 → Fin 254 → Bool}
    (col : ∀ i j, i ≠ j → d i * A (e (old i)) (e (old j)) * d j = val (c i j)) :
    Contains c false 63 ∨ Contains c true 64 :=
  even_switch (n := 64) h e (by rw [Fintype.card_fin]) (by decide) (by decide) sd col

end Book.Puncture
