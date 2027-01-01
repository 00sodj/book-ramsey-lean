/-!
# Book Ramsey numbers from first principles

No imports beyond Lean's built-in prelude. Vertices of K_n are the
natural numbers less than n. True is blue. A diagonal choice has no
effect. Counts are integer sums of indicator functions.
-/

namespace KernelBooks

def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n

abbrev Matrix := Nat → Nat → Int
abbrev Colour := Nat → Nat → Bool

def edge (c : Colour) (t : Bool) (i j : Nat) : Int :=
  if i = j then 0 else if c i j = t then 1 else 0

/-- Number of possible page vertices. Both endpoints are excluded by edge. -/
def pages (n : Nat) (c : Colour) (t : Bool) (i j : Nat) : Int :=
  S n fun k => edge c t i k * edge c t j k

def Contains (n : Nat) (c : Colour) (t : Bool) (p : Nat) : Prop :=
  ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ c i j = t ∧ (p : Int) ≤ pages n c t i j

def Symmetric {α : Type} (n : Nat) (A : Nat → Nat → α) : Prop :=
  ∀ i j, i < n → j < n → A i j = A j i

def Forces (n a b : Nat) : Prop :=
  ∀ c : Colour, Symmetric n c → Contains n c false a ∨ Contains n c true b

def IsBookRamsey (a b n : Nat) : Prop :=
  Forces n a b ∧ ∀ m, m < n → ¬ Forces m a b

section Sums
variable {n i : Nat} {f g : Nat → Int}

theorem seqOfEq (e : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S, S, ih (fun j hj => e j (by omega)), e n (by omega)]

theorem sle (h : ∀ i, i < n → f i ≤ g i) : S n f ≤ S n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [S, S]
    exact Int.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem spoint (h : ∀ i, i < n → f i ≤ g i) (u : S n g ≤ S n f) :
    ∀ i, i < n → f i = g i := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [S, S] at u
    have hn := h n (by omega)
    have hp : ∀ i, i < n → f i ≤ g i := fun i hi => h i (by omega)
    have sm := sle hp
    intro i hi
    by_cases e : i = n
    · subst i; omega
    · exact ih hp (by omega) i (by omega)

theorem sc (n : Nat) (a : Int) : S n (fun _ => a) = (n : Int) * a := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sa (n : Nat) (f g : Nat → Int) :
    S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih]; omega

theorem ss (n : Nat) (f g : Nat → Int) :
    S n (fun i => f i - g i) = S n f - S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih]; omega

theorem sl (n : Nat) (a : Int) (f : Nat → Int) :
    S n (fun i => a * f i) = a * S n f := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Int.mul_add]

theorem sr (n : Nat) (f : Nat → Int) (a : Int) :
    S n (fun i => f i * a) = S n f * a := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Int.add_mul]

theorem swap (m n : Nat) (A : Matrix) :
    S m (fun i => S n fun j => A i j) = S n (fun j => S m fun i => A i j) := by
  induction m with
  | zero => simp [S, sc]
  | succ m ih => simp only [S, ih, sa]

def δ (i j : Nat) : Int := if i = j then 1 else 0

theorem sd (hi : i < n) (f : Nat → Int) : S n (fun j => δ i j * f j) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [S]
    by_cases t : i = n
    · subst i
      have e : S n (fun j => δ n j * f j) = S n (fun _ => 0) := by
        apply seqOfEq
        intro j hj
        simp [δ, show n ≠ j by omega]
      rw [e]
      simp [δ, sc]
    · rw [ih (by omega)]
      simp [δ,t]

theorem sd1 (hi : i < n) : S n (δ i) = 1 := by
  simpa using sd hi (fun _ => 1)

theorem sdR (hi : i < n) (f : Nat → Int) : S n (fun j => f j * δ i j) = f i := by
  rw [← sd hi f]
  exact seqOfEq (fun _ _ => Int.mul_comm ..)

end Sums


/-! A direct, integer-only verifier for the two adjacency matrices. -/
namespace Rows

abbrev Table := Bool → Nat → Nat

def digit (x i : Nat) := (x >>> (9*i)) % 512

theorem tally (x n : Nat) :
    ∃ k : Nat, (x : Int) = ((x >>> (9*n) : Nat) : Int) +
      S n (fun i => (digit x i : Int)) + 511 * k := by
  induction n with
  | zero => exact ⟨0, by simp [S]⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let t := x >>> (9*n)
    refine ⟨k + t / 512, ?_⟩
    rw [S, Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 9]
    change (x : Int) = ((t / 512 : Nat) : Int) +
      (S n (fun i => (digit x i : Int)) + ((t % 512 : Nat) : Int)) + _
    change (x : Int) = (t : Int) + _ + _ at h
    omega

def Small (n x : Nat) : Prop :=
  x >>> (9*n) = 0 ∧ ∀ i, i < n → digit x i ≤ 1

theorem count {n x : Nat} (hn : n < 511) (h : Small n x) :
    S n (fun i => (digit x i : Int)) = ((x % 511 : Nat) : Int) := by
  have h1 := sle (f := fun i => (digit x i : Int)) (g := fun _ => 1)
    (n := n) (fun i hi => by have := h.2 i hi; omega)
  have h0 := sle (n := n) (f := fun _ => 0)
    (g := fun i => (digit x i : Int)) (fun i _ => by omega)
  rw [sc, Int.mul_one] at h1
  rw [sc, Int.mul_zero] at h0
  obtain ⟨k,e⟩ := tally x n
  rw [h.1] at e
  omega

theorem inter {x y n : Nat} (hn : n < 511) (hx : Small n x) (hy : Small n y) :
    S n (fun i => (digit x i : Int) * (digit y i : Int)) =
      (((x &&& y) % 511 : Nat) : Int) := by
  have e (i : Nat) : digit (x &&& y) i = digit x i &&& digit y i := by
    unfold digit
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 9)
  have sm : Small n (x &&& y) := by
    constructor
    · rw [Nat.shiftRight_and_distrib, hx.1, hy.1]; rfl
    · intro i hi
      rw [e]
      exact Nat.le_trans Nat.and_le_left (hx.2 i hi)
  rw [← count hn sm]
  apply seqOfEq
  intro i hi
  rw [e]
  have hb := hx.2 i hi
  have hc := hy.2 i hi
  rcases (show digit x i = 0 ∨ digit x i = 1 by omega) with a|a <;>
    rcases (show digit y i = 0 ∨ digit y i = 1 by omega) with b|b <;>
    rw [a,b] <;> decide

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allB n f && f n

theorem unpack {n : Nat} {f : Nat → Bool} (h : allB n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · subst i; exact h.2
    · exact ih h.1 i (by omega)

def goodPair (a b : Nat) (w : Table) (i j : Nat) : Bool :=
  let r := digit (w false i) j
  let s := digit (w true i) j
  (r + s == 1) && (r == digit (w false j) i) && (s == digit (w true j) i) &&
    (if r == 1 then Nat.blt ((w false i &&& w false j) % 511) a
     else Nat.blt ((w true i &&& w true j) % 511) b)

def goodRow (n a b : Nat) (w : Table) (i : Nat) : Bool :=
  ((w false i >>> (9*n)) == 0) && ((w true i >>> (9*n)) == 0) &&
    (digit (w false i) i == 0) && (digit (w true i) i == 0) &&
    allB i (goodPair a b w i)

def paint (w : Table) : Colour := fun i j => digit (w true i) j == 1

structure Checked (n a b : Nat) (w : Table) : Prop where
  size : ∀ i, i < n → ∀ t, w t i >>> (9*n) = 0
  diag : ∀ i, i < n → ∀ t, digit (w t i) i = 0
  symm : ∀ i j, i < n → j < n → ∀ t, digit (w t i) j = digit (w t j) i
  one : ∀ i j, i < n → j < n → i ≠ j →
    digit (w false i) j + digit (w true i) j = 1
  limit : ∀ i j, i < n → j < n → i ≠ j → ∀ t, paint w i j = t →
    ((w t i &&& w t j) % 511) < (if t then b else a)

theorem sound {n a b : Nat} {w : Table}
    (ok : ∀ i, i < n → goodRow n a b w i = true) : Checked n a b w := by
  simp only [goodRow, Bool.and_eq_true, beq_iff_eq] at ok
  have low (i j : Nat) (hi : i < n) (hj : j < i) :
      digit (w false i) j + digit (w true i) j = 1 ∧
      (∀ t, digit (w t i) j = digit (w t j) i) ∧
      (∀ t, paint w i j = t → ((w t i &&& w t j) % 511) < (if t then b else a)) := by
    have p := unpack (ok i hi).2 j hj
    simp only [goodPair, Bool.and_eq_true, beq_iff_eq] at p
    refine ⟨p.1.1.1, ?_, ?_⟩
    · intro t
      cases t
      · exact p.1.1.2
      · exact p.1.2
    · intro t ht
      have s := p.1.1.1
      have m := p.2
      cases t <;> simp only [paint, beq_iff_eq, beq_eq_false_iff_ne] at ht
      · rw [ite_eq_left (by omega)] at m
        exact Nat.blt_eq.mp m
      · rw [ite_eq_right (by omega)] at m
        exact Nat.blt_eq.mp m
  have sym (i j : Nat) (hi : i < n) (hj : j < n) (t : Bool) :
      digit (w t i) j = digit (w t j) i := by
    by_cases e : j < i
    · exact (low i j hi e).2.1 t
    by_cases d : i = j
    · rw [d]
    exact ((low j i hj (by omega)).2.1 t).symm
  refine ⟨?_,?_,sym,?_,?_⟩
  · intro i hi t
    cases t
    · exact (ok i hi).1.1.1.1
    · exact (ok i hi).1.1.1.2
  · intro i hi t
    cases t
    · exact (ok i hi).1.1.2
    · exact (ok i hi).1.2
  · intro i j hi hj e
    by_cases h : j < i
    · exact (low i j hi h).1
    rw [sym i j hi hj false, sym i j hi hj true]
    exact (low j i hj (by omega)).1
  · intro i j hi hj e t ht
    by_cases h : j < i
    · exact (low i j hi h).2.2 t ht
    rw [Nat.and_comm]
    apply (low j i hj (by omega)).2.2 t
    unfold paint at ht ⊢
    rw [sym j i hj hi]
    exact ht

variable {n a b : Nat} {w : Table}

theorem Checked.small (q : Checked n a b w) (i : Nat) (hi : i < n) (t : Bool) :
    Small n (w t i) := by
  refine ⟨q.size i hi t, ?_⟩
  intro j hj
  by_cases e : i = j
  · subst j; rw [q.diag i hi]; decide
  have := q.one i j hi hj e
  cases t <;> omega

theorem Checked.entry (q : Checked n a b w) (i j : Nat) (hi : i < n) (hj : j < n)
    (t : Bool) : edge (paint w) t i j = (digit (w t i) j : Int) := by
  unfold edge
  by_cases e : i = j
  · subst j; simp [q.diag i hi]
  have s := q.one i j hi hj e
  rcases (show digit (w true i) j = 0 ∨ digit (w true i) j = 1 by omega) with u|u
  · have v : digit (w false i) j = 1 := by omega
    cases t <;> simp [e,paint,u,v]
  · have v : digit (w false i) j = 0 := by omega
    cases t <;> simp [e,paint,u,v]

theorem Checked.lower (q : Checked n a b w) (small : n < 511) :
    ∀ m, m ≤ n → ¬ Forces m a b := by
  intro m hm hf
  have sy : Symmetric m (paint w) := by
    intro i j hi hj
    unfold paint
    rw [q.symm i j (by omega) (by omega) true]
  have avoid (t : Bool) : ¬ Contains m (paint w) t (if t then b else a) := by
    rintro ⟨i,j,hi,hj,e,hc,hp⟩
    have h1 : i < n := by omega
    have h2 : j < n := by omega
    let f := fun k => (digit (w t i) k : Int) * (digit (w t j) k : Int)
    have eq : pages m (paint w) t i j = S m f := by
      apply seqOfEq
      intro k hk
      rw [q.entry i k h1 (by omega), q.entry j k h2 (by omega)]
    have hle : ∀ l, m ≤ l → S m f ≤ S l f := by
      intro l
      induction l with
      | zero =>
        intro h
        rw [show m = 0 by omega]
        exact Int.le_refl _
      | succ l ih =>
        intro h
        by_cases d : m = l+1
        · rw [d]; exact Int.le_refl _
        have sp : 0 ≤ f l := Int.mul_nonneg (by omega) (by omega)
        have ss := ih (by omega)
        rw [S]
        omega
    have h := hle n hm
    rw [eq] at hp
    unfold f at h hp
    rw [inter small (q.small i h1 t) (q.small j h2 t)] at h
    have := q.limit i j h1 h2 e t hc
    omega
  exact (hf (paint w) sy).elim (avoid false) (avoid true)

theorem verify (small : n < 511) (ok : allB n (goodRow n a b w) = true) :
    ∀ m, m ≤ n → ¬ Forces m a b :=
  (sound (unpack ok)).lower small

end Rows


/-! Equality in the double count at order 2(a+b)+1. -/
namespace Upper

def prod (n : Nat) (A B : Matrix) : Matrix :=
  fun i j => S n fun k => A i k * B k j

def deg (n : Nat) (A : Matrix) (i : Nat) : Int := S n (A i)
def allPairs (n : Nat) (A : Matrix) := S n fun i => S n (A i)
def shift (n : Nat) (A : Matrix) (m : Int) (i : Nat) := deg n A i - m

variable {n i j : Nat} {A : Matrix}

theorem col (sy : Symmetric n A) (hi : i < n) :
    S n (fun j => A j i) = deg n A i := by
  exact seqOfEq (fun j hj => sy _ _ hj hi)

theorem prodSum (sy : Symmetric n A) :
    allPairs n (prod n A A) = S n (fun i => deg n A i * deg n A i) := by
  have e (i : Nat) : S n (prod n A A i) = S n (fun k => A i k * deg n A k) := by
    unfold prod
    rw [swap]
    exact seqOfEq (fun k _ => sl n (A i k) (A k))
  unfold allPairs
  simp only [e]
  rw [swap]
  apply seqOfEq
  intro i hi
  rw [sr,col sy hi]

theorem bothZero (A : Matrix) (h : ∀ i j, i < n → j < n → A i j ≤ 0)
    (u : 0 ≤ allPairs n A) : ∀ i j, i < n → j < n → A i j = 0 := by
  have le (i : Nat) (hi : i < n) : S n (A i) ≤ 0 := by
    have e := sle (f := A i) (g := fun _ => 0) (n := n) fun j hj => h i j hi hj
    simpa [sc] using e
  have z : S n (fun _ => 0) = 0 := by simp [sc]
  have f := spoint le (by rw [z]; exact u)
  intro i j hi hj
  apply spoint (n := n) (f := A i) (g := fun _ => 0) (fun k hk => h i k hi hk) _ j hj
  rw [z, f i hi]
  exact Int.le_refl _

/-- Difference between the actual blue common-neighbour count and its
    upper bound, expressed in terms of degrees and the colour of the spine. -/
def err (n : Nat) (A : Matrix) (a b m : Int) : Matrix :=
  let r := shift n A m
  fun i j => prod n A A i j + r i * A i j + r j * A j i -
    (b - 1 - a) * A i j - r i - r j - a - δ i j * (m - a - r i)

theorem total (sy : Symmetric n A) (a b m : Int)
    (hm : m = a+b) (hn : (n : Int) = 2*m+1) :
    allPairs n (err n A a b m) =
      S n (fun i => shift n A m i * (3 * shift n A m i + a - b)) := by
  let r := shift n A m
  have d (i : Nat) (hi : i < n) :
      S n (fun j => δ i j * (m-a-r i)) = m-a-r i := sd hi (fun _ => m-a-r i)
  have u : allPairs n (err n A a b m) =
      S n (fun i => S n (prod n A A i) + r i * deg n A i + S n (fun j => r j * A j i)
        - (b-1-a)*deg n A i - n*r i - S n r - n*a - (m-a-r i)) := by
    apply seqOfEq
    intro i hi
    change S n (fun j => prod n A A i j + r i * A i j + r j * A j i -
          (b - 1 - a) * A i j - r i - r j - a - δ i j * (m - a - r i)) = _
    rw [ss, d i hi, ss, ss, ss, ss, sa, sa, sl, sl, sc, sc]
    rfl
  have p : S n (fun i => S n (fun j => r j * A j i)) =
      S n (fun i => r i * deg n A i) := by
    rw [swap]
    exact seqOfEq (fun i _ => sl n (r i) (A i))
  have qq := prodSum sy
  unfold allPairs at qq
  have z : S n (fun _ => S n r) = S n (fun i => n*r i) := by rw [sc, sl]
  rw [u, ss, ss, ss, ss, ss, sa, sa, qq, p, z]
  rw [← sa, ← sa, ← ss, ← ss, ← ss, ← ss, ← ss]
  apply seqOfEq
  intro i _
  unfold r shift
  rw [hn,hm]
  grind

theorem point (a b x : Int) (h : a ≤ b) (g : b ≤ a+2) :
    0 ≤ x*(3*x+a-b) ∧ (x*(3*x+a-b) = 0 → x = 0) := by
  by_cases e : x = 0
  · subst x; simp
  have ht : 0 < x*(3*x+a-b) := by
    by_cases p : 0 < x
    · exact Int.mul_pos p (by omega)
    have h' := Int.mul_pos (show 0 < -x by omega) (show 0 < -(3*x+a-b) by omega)
    rwa [Int.neg_mul_neg] at h'
  omega

theorem rigid (sy : Symmetric n A) {a b m : Int}
    (hm : m = a+b) (hn : (n : Int) = 2*m+1) (h : a ≤ b) (g : b ≤ a+2)
    (bd : ∀ i j, i < n → j < n → err n A a b m i j ≤ 0) :
    (∀ i, i < n → deg n A i = m) ∧
      (∀ i j, i < n → j < n →
        prod n A A i j = (m-a)*δ i j + a + (b-1-a)*A i j) := by
  let r := shift n A m
  let f := fun i => r i * (3*r i+a-b)
  have et : allPairs n (err n A a b m) = S n f := total sy a b m hm hn
  have z : S n (fun _ => 0) = 0 := by simp [sc]
  have l (i : Nat) (_hi : i < n) : 0 ≤ f i := (point a b (r i) h g).1
  have u (i : Nat) (hi : i < n) : S n (err n A a b m i) ≤ 0 := by
    rw [← z]
    exact sle (fun j hj => bd i j hi hj)
  have p := sle u
  have q := sle l
  rw [z] at p q
  have le : S n f ≤ 0 := by rw [← et]; exact p
  have zero (i : Nat) (hi : i < n) : shift n A m i = 0 :=
    (point a b (r i) h g).2 (spoint l (by rw [z]; exact le) i hi).symm
  constructor
  · intro i hi
    have := zero i hi
    unfold shift at this
    omega
  · intro i j hi hj
    have e := bothZero _ bd (by rw [et]; exact q) i j hi hj
    unfold err at e
    simp only [zero i hi,zero j hj] at e
    grind


variable {c : Colour}

theorem sym (hc : Symmetric n c) : Symmetric n (edge c true) := by
  intro i j hi hj
  unfold edge
  rw [hc i j hi hj]
  by_cases e : i = j
  · subst j; rfl
  · simp [e,Ne.symm e]

theorem diagonal (hc : Symmetric n c) (hi : i < n) :
    prod n (edge c true) (edge c true) i i = deg n (edge c true) i := by
  apply seqOfEq
  intro j hj
  rw [sym hc j i hj hi]
  unfold edge
  split
  · decide
  · split <;> decide

theorem red (hc : Symmetric n c) (hi : i < n) (hj : j < n) (e : i ≠ j)
    (p : c i j = false) :
    pages n c false i j = n - 2 - deg n (edge c true) i -
      deg n (edge c true) j + prod n (edge c true) (edge c true) i j := by
  let A := edge c true
  have f (k : Nat) (hk : k < n) : edge c false i k * edge c false j k =
      1 - δ i k - δ j k - A i k - A j k + A i k * A k j := by
    rw [show A k j = A j k from sym hc k j hk hj]
    by_cases x : i = k
    · subst k
      simp [A, edge, δ, Ne.symm e, (hc i j hi hj).symm, p]
    by_cases y : j = k
    · subst k; simp [A, edge, δ, e, p]
    cases a : c i k <;> cases b : c j k <;> simp [A,edge,δ,x,y,a,b] <;> decide
  unfold pages
  rw [seqOfEq f, sa, ss, ss, ss, ss, sc, sd1 hi, sd1 hj]
  change (n:Int)*1-1-1-deg n A i-deg n A j+prod n A A i j =
    (n:Int)-2-deg n A i-deg n A j+prod n A A i j
  omega

theorem avoided {a b : Nat} (hc : Symmetric n c)
    (notRed : ¬ Contains n c false a) (notBlue : ¬ Contains n c true b)
    {m : Int} (size : (n:Int) = 2*m+1) :
    ∀ i j, i < n → j < n → err n (edge c true) a b m i j ≤ 0 := by
  intro i j hi hj
  let A := edge c true
  have sy : A j i = A i j := sym hc j i hj hi
  change prod n A A i j + shift n A m i * A i j + shift n A m j * A j i -
    ((b:Int)-1-a)*A i j - shift n A m i - shift n A m j - a -
    δ i j*(m-a-shift n A m i) ≤ 0
  rw [sy]
  unfold shift
  by_cases e : i = j
  · subst j
    have d : prod n A A i i = deg n A i := diagonal hc hi
    have z : A i i = 0 := by simp [A,edge]
    rw [d,z]
    simp only [δ, ↓reduceIte, Int.mul_zero, Int.one_mul]
    omega
  rw [show δ i j = 0 by simp [δ,e],Int.zero_mul]
  cases p : c i j with
  | false =>
    have h : ¬ (a : Int) ≤ pages n c false i j :=
      fun hp => notRed ⟨i,j,hi,hj,e,p,hp⟩
    rw [red hc hi hj e p] at h
    rw [show A i j = 0 by simp [A,edge,e,p]]
    simp only [Int.mul_zero]
    unfold A
    omega
  | true =>
    have h : ¬ (b : Int) ≤ pages n c true i j :=
      fun hp => notBlue ⟨i,j,hi,hj,e,p,hp⟩
    have z : pages n c true i j = prod n A A i j := by
      apply seqOfEq
      intro k hk
      unfold A
      rw [sym hc k j hk hj]
    rw [z] at h
    rw [show A i j = 1 by simp [A,edge,e,p]]
    simp only [Int.mul_one]
    omega

theorem evenSum (sy : Symmetric n A) (d : ∀ i, i < n → A i i = 0) :
    ∃ k : Int, allPairs n A = 2*k := by
  let U : Matrix := fun i j => if i < j then A i j else 0
  have h (i j : Nat) (hi : i < n) (hj : j < n) : A i j = U i j + U j i := by
    by_cases p : i < j
    · simp [U,p,show ¬ j < i by omega]
    by_cases q : i = j
    · subst j; simp [U,d i hi]
    simp [U,p,show j < i by omega,sy i j hi hj]
  refine ⟨allPairs n U, ?_⟩
  have e (i : Nat) (hi : i < n) :
      S n (A i) = S n (U i) + S n (fun j => U j i) := by
    rw [← sa]
    exact seqOfEq (fun j hj => h i j hi hj)
  unfold allPairs
  rw [seqOfEq e, sa, ← swap n n U]
  change allPairs n U + allPairs n U = 2*allPairs n U
  omega

theorem adjacent : Forces 255 63 64 := by
  intro c hc
  apply Classical.byContradiction
  intro h
  have q := avoided (a := 63) (b := 64) (m := 127) hc
    (fun p => h (.inl p)) (fun p => h (.inr p)) (by decide)
  have r := (rigid (sym hc) (by decide) (by decide) (by decide) (by decide) q).1
  obtain ⟨k,hk⟩ := evenSum (sym hc) (by intro i _; simp [edge])
  unfold allPairs at hk
  unfold deg at r
  rw [seqOfEq r, sc] at hk
  omega


/-! An integer proof of the trace obstruction needed at order 285. -/

def trace (n : Nat) (A : Matrix) := S n fun i => A i i

def Square (n : Nat) (A : Matrix) (u : Int) : Prop :=
  ∀ i j, i < n → j < n → prod n A A i j = u * A i j

/-- Clear one row and one column without introducing fractions. -/
def clear (A : Matrix) (k : Nat) : Matrix :=
  fun i j => A k k * A i j - A i k * A k j

theorem Square.clearRow {u : Int} (h : Square n A u) (k : Nat) (hk : k < n) :
    Square n (clear A k) (A k k * u) := by
  intro i j hi hj
  let d := A k k
  have p (t : Nat) (_ : t < n) :
      clear A k i t * clear A k t j =
        (d*d)*(A i t*A t j) - (d*A k j)*(A i t*A t k) -
        (d*A i k)*(A k t*A t j) + (A i k*A k j)*(A k t*A t k) := by
    unfold clear d
    grind
  unfold prod
  rw [seqOfEq p, sa, ss, ss, sl, sl, sl, sl]
  change d*d*prod n A A i j - d*A k j*prod n A A i k -
      d*A i k*prod n A A k j + A i k*A k j*prod n A A k k = _
  rw [h i j hi hj,h i k hi hk,h k j hk hj,h k k hk hk]
  unfold clear d
  grind

theorem Square.traceClear {u : Int} (h : Square n A u) (k : Nat) (hk : k < n) :
    trace n (clear A k) = A k k * (trace n A - u) := by
  have p (i : Nat) (_ : i < n) :
      clear A k i i = A k k*A i i - A k i*A i k := by
    unfold clear
    rw [Int.mul_comm (A i k)]
  unfold trace
  rw [seqOfEq p,ss,sl]
  change A k k * trace n A - prod n A A k k = A k k * (trace n A - u)
  rw [h k k hk hk, Int.mul_comm u (A k k), Int.mul_sub]

/-- If A²=uA over the integers, its trace is an integer multiple of u.
    The weights f count rows that have yet to be cleared. -/
theorem traceAux (m : Nat) (A : Matrix) (u : Int) (f : Nat → Int)
    (h : Square n A u) (we : ∀ i, i < n → 0 ≤ f i)
    (bd : S n f ≤ (m : Int)) (z : ∀ i, i < n → f i = 0 → ∀ j, A i j = 0) :
    ∃ r : Int, trace n A = u*r := by
  induction m generalizing A u f with
  | zero =>
    have v := spoint we (by rw [sc, Int.mul_zero]; exact bd)
    refine ⟨0, ?_⟩
    have e : trace n A = S n (fun _ => 0) :=
      seqOfEq (fun i hi => z i hi (v i hi).symm i)
    rw [e,sc,Int.mul_zero,Int.mul_zero]
  | succ m ih =>
    by_cases pivot : ∃ k, k < n ∧ A k k ≠ 0
    · obtain ⟨k,hk,h0⟩ := pivot
      have fk : f k ≠ 0 := fun e => h0 (z k hk e k)
      let g := fun i => f i - δ k i
      have wb (i : Nat) (hi : i < n) : 0 ≤ g i := by
        have := we i hi
        unfold g δ
        split <;> subst_vars <;> omega
      have dec : S n g ≤ (m:Int) := by
        unfold g
        rw [ss, sd1 hk]
        omega
      have gone (i : Nat) (hi : i < n) (e : g i = 0) (j : Nat) :
          clear A k i j = 0 := by
        by_cases v : k = i
        · subst i; simp [clear]
        have zf : f i = 0 := by simpa [g, δ, v] using e
        simp [clear, z i hi zf]
      obtain ⟨r,hr⟩ := ih _ _ g (h.clearRow k hk) wb dec gone
      rw [h.traceClear k hk, Int.mul_assoc] at hr
      have := Int.eq_of_mul_eq_mul_left h0 hr
      refine ⟨r+1, ?_⟩
      rw [Int.mul_add, Int.mul_one]
      omega
    · refine ⟨0, ?_⟩
      have e : trace n A = S n (fun _ => 0) :=
        seqOfEq (fun i hi => Classical.byContradiction fun e => pivot ⟨i,hi,e⟩)
      rw [e,sc,Int.mul_zero,Int.mul_zero]

theorem Square.multiple {u : Int} (h : Square n A u) : ∃ r : Int, trace n A = u*r :=
  traceAux (n := n) n A u (fun _ => 1) h (by intros; decide)
    (by rw [sc, Int.mul_one]; exact Int.le_refl _) (by intros; contradiction)


/-- The blue graph forced by equality at 285 points would have
    A² = 72I + 70J + A. The integer matrix 19A+152I−10J would then
    satisfy P²=323P, which is impossible for its trace 40470. -/
def P (A : Matrix) : Matrix := fun i j => 19*A i j + 152*δ i j - 10

theorem project (sy : Symmetric n A) (hn : (n : Int) = 285)
    (d : ∀ i, i < n → deg n A i = 142)
    (a : ∀ i j, i < n → j < n → prod n A A i j = 72*δ i j + 70 + A i j) :
    Square n (P A) 323 := by
  intro i j hi hj
  have e (t : Nat) (_ : t < n) :
      P A i t * P A t j =
        361*(A i t * A t j) - 190*A i t - 190*A t j + 100 +
        δ i t * (152 * (19*A t j + 152*δ t j - 10)) +
        δ j t * (152 * (19*A i t - 10)) := by
    have q : δ t j = δ j t := by
      unfold δ
      by_cases h : t = j
      · subst t; rfl
      simp [h,Ne.symm h]
    unfold P
    rw [q]
    grind
  unfold prod
  rw [seqOfEq e,sa,sa,sa,ss,ss,sl,sl,sl,sc,sd hi,sd hj]
  have v := a i j hi hj
  unfold prod at v
  have x := d i hi
  unfold deg at x
  rw [v,x,col sy hj,d j hj,hn]
  unfold P
  omega

theorem gap : Forces 285 70 72 := by
  intro c hc
  apply Classical.byContradiction
  intro h
  have q := avoided (a := 70) (b := 72) (m := 142) hc
    (fun p => h (.inl p)) (fun p => h (.inr p)) (by decide)
  obtain ⟨d,a⟩ := rigid (sym hc) (by decide) (by decide) (by decide) (by decide) q
  have sq := project (sym hc) (by decide) d (by
    intro i j hi hj
    rw [a i j hi hj]
    change 72*δ i j + 70 + 1 * edge c true i j = _
    rw [Int.one_mul])
  obtain ⟨r,hr⟩ := sq.multiple
  have v (i : Nat) (_ : i < 285) : P (edge c true) i i = 142 := by
    simp [P,edge,δ]
  unfold trace at hr
  rw [seqOfEq v,sc] at hr
  omega

end Upper

/-! The digits in each of the four blocks come from the first row.
    The kernel checks the whole matrix, including symmetry and diagonal. -/
namespace Case254
open Rows
set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

private def cut (x d : Nat) := (x >>> (9*d)) % (1 <<< 1143)

private def word00 (d : Nat) :=
  cut 0x40000000040001000040200000000201008000001000000201000040001000040200000040001008000201008000200000000201008040200008000201000040000000000000008000201000040001008040201000000001000040201000040200008000001008000200008000201000000200000040201000000001008000200008000000008000000000000000008000000008000200008040000000040201000000200000040200008000200008040000008000201000040201000040000000040201008040001000040200008000000000000001000040200008000201008040200000000200008040200008040001000000201000040001000040200000040000008040200000000201000040001000000001000000000 d + (cut 0x200000040000000000001000040000008000200000000001000000201000040000000000001008040001008040200008040200000040201000000201008000000000000200000000201008000001008040201000040200000040000000040201008040000008000000008040001008040000008000001008040200000000001008000000008000200008040201008040000008000000000000200008000001000040000000000200000040200008000000000000201008000201008040001008040000008040200000040201000000000000040000000040201000000201008040200008040000008000000008040201008000001000000001008000201008000001000000201008040000000000201000000001000040001008040201 d <<< 1143)

private def word01 (d : Nat) :=
  cut 0x201008040001000040000000040200000000001008040200000040000008040200008040000000040000008040201008000000008000001008000201008040200000040201000000001000000000000040201000000201008000001008040001008040200008040200000000000008000201000000200000000001000040000008000200000000000008000001008040201008000200008000000008040000000000201008040000008000001008040001008000000008000001008040201000000001000000201000040201008040000008040200000000200000000000008040200000040201000000201008000201008040001008040000000000001000040200000040000000000200008000001000040000000000001000000201 d + (cut 0x201008000201008000200008000001008040000000040200008040000008000200008000001008000200000040000000040001008040000000000001000040000008000201008040201000040000008000200000000000008040200008000000008000001000040200000040001000040000008040001008000000008040200000040001000040201000040201000040201000040201000040001000000201008000000008040001008000001000040001000000201000040000008000000008000201008000000000000200008000001000040201008040200008000001000040000000000001008040001000000001000000200008040000008000200008000001008000201000000001008040000008000200008040200008040200 d <<< 1143)

private def word10 (d : Nat) :=
  cut 0x201008000201008000200008000001008040000000040200008040000008000200008000001008000200000040000000040001008040000000000001000040000008000201008040201000040000008000200000000000008040200008000000008000001000040200000040001000040000008040001008000000008040200000040001000040201000040201000040201000040201000040001000000201008000000008040001008000001000040001000000201000040000008000000008000201008000000000000200008000001000040201008040200008000001000040000000000001008040001000000001000000200008040000008000200008000001008000201000000001008040000008000200008040200008040200 d + (cut 0x1008000201008040200008000201000040001008040200008040000008000201008040200000000200000000001000000001008000000008040000000040201008040001008040000000040200000000000008000001008000201008000000000000201000040201000000200000000201000040200000000001008040200000040201000040001000000000000000201000040201008040001000040200008000201008040001008000001000040201008040000000040000000000200000000201000000001008000000008040201008000201008000000008040000000000001000000201000040201000000000000040200008040200000040000000040200008040000000000201008040000008040200008000200000000000 d <<< 1143)

private def word11 (d : Nat) :=
  cut 0x200008000201008000001008040200000000001008000201000000001000000201008000201000000000000040201000040200000040000000000001008000000008040200008040201008000000008040000000040200000000200000000001000000001008040201000040000008040001008040200008000201000040001008040201000040200000000000000040001000040201000000201008040000000000201000040200000000200000040201000040200000000000008040200008040000008000000000000201000000001008040001008040201000000001008000000008040000000040000000000200000000201008040200008000001008000201008040001000040200008000201008040200008040000 d + (cut 0x40000000040001000040200000000201008000001000000201000040001000040200000040001008000201008000200000000201008040200008000201000040000000000000008000201000040001008040201000000001000040201000040200008000001008000200008000201000000200000040201000000001008000200008000000008000000000000000008000000008000200008040000000040201000000200000040200008000200008040000008000201000040201000040000000040201008040001000040200008000000000000001000040200008000201008040200000000200008040200008040001000000201000040001000040200000040000008040200000000201000040001000000001000000000 d <<< 1143)

private def w (t : Bool) (i : Nat) : Nat :=
  if i < 127 then
    if t then word10 (127 - i) else word00 (127 - i)
  else
    if t then word11 (254 - i) else word01 (254 - i)

theorem lower : ∀ m, m ≤ 254 → ¬ Forces m 63 64 :=
  verify (w := w) (by decide) (by decide +kernel)

end Case254

/-! The digits in each of the four blocks come from the first row.
    The kernel checks the whole matrix, including symmetry and diagonal. -/
namespace Case284
open Rows
set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

private def cut (x d : Nat) := (x >>> (9*d)) % (1 <<< 1278)

private def word00 (d : Nat) :=
  cut 0x8040000008040000000000200008000201000000200000040001008000200008040000000040201008000000000040200008040200008040201008040200000040000000040000000000001008000000008040000000000001000000001000000201008040201008000201008000201000000000008040201000000001008000200008040001000000200000040200008000200000000001008000001008000201000000201000000000008000200008040000008000001000040200008000201000000001008040200000000001008000201008000201008040201008000001000000001000000000000040200000000201000000000000040000000040000008040201008040200008040200008040000000000201008040000000040200008000201000040000008000001008000200008000000000040200000040200 d + (cut 0x40201008040201000000201008000201008040200000040001000000200000040200000000201008040001000000000008000200008040001008000000000040001000040001000000200000040001008000000008000000000000000008040200008000200008000000008000200008040200000040000000000001008040200000040200008040200008000201008040001000000201000000200000000001008040201008040000008040200008040201008000001000040000008000001008000000008040201000040000000000200008000201000040200000000001000040001000040000008000001000040200000000200000000000000000201008000200008000200000000200008000201008000001000000000000040201008000001008000201008000200008040201000040000008040000008000000 d <<< 1278)

private def word01 (d : Nat) :=
  cut 0x200000040200000040001008040200008000201008000201000000201008040000000000001000000201008000200008000000008000200008000201008000000000000000008000000008040001000000200000040001000040001000000000008040001008000200008000000000040001008040200000000201000000200000040001000000201008040200008040200000040201008040201000000000008000001008000001000040201008000200008040200008040000008040201000000000000040000008040200008000200000000200008000200008040200000000000000000200000000201000040000008000001000040001000040000000000201000040200008000200000000001000040201008000000008040000008000001000040000008040201008000201008000001008040201008040000 d + (cut 0x201000000201008040001000040000008040001008000200000040001000000201008000000000040201008000001000000001000000000000000001008000201008000201008040200000040201000000201008040200008040200008040000000000000000040000000040000008040201000000000008040200000040001000000200008040001008000001000040001008040200000040200000000000008040000008040201000040001000000201000040200008000001000040000008040200000000001008040200000040000000040000000000000000040200008040200008040201008000001008040000008040201008000201008000201000000000000000001000000001000000201008040000000000201008000001000040000008000201000040200000040001000040201008000001008000000 d <<< 1278)

private def word10 (d : Nat) :=
  cut 0x201000000201008040001000040000008040001008000200000040001000000201008000000000040201008000001000000001000000000000000001008000201008000201008040200000040201000000201008040200008040200008040000000000000000040000000040000008040201000000000008040200000040001000000200008040001008000001000040001008040200000040200000000000008040000008040201000040001000000201000040200008000001000040000008040200000000001008040200000040000000040000000000000000040200008040200008040201008000001008040000008040201008000201008000201000000000000000001000000001000000201008040000000000201008000001000040000008000201000040200000040001000040201008000001008000000 d + (cut 0x8000000000000000008040000000040000000000001008000200008040001008000001008040000000000200008040201000040001000000200000040201008000200008000200008040001008000200000040201000040201008040201000000001000040001000040201000040001000000001008000201008040200000000001008000001000000001000040000000000200008040000008040001008040200000000000000000201000000001000000000000040200008000201000040200000040201000000000008000201008040001000040000008000001008040200008000200008000201000040200008000001008040001008040201008040000000040001000040001008040001000040000000040200008040201008000000000040200000040000000040001000000000008000201000000201000040201 d <<< 1278)

private def word11 (d : Nat) :=
  cut 0x8040001008000001008000200000000001000040000000040000008040000000000201008040200008040000000040001000040201000040001000040000000040201008040201000040201000000200008040001008000200008000200008040201000000200000040001000040201008000200000000001008040000008040001008000200008040000000000001000000001008000000000000000008040201000040200000040200008000000000040001000000001000000201000000000008040201008000201000000001000040001008040001000040001000000001008040201008040001008040000008000201000040200008000200008000201008040000008000001000040001008040200008000000000040201000000201000040200008000201000000000000040000000040200000000000000000201 d + (cut 0x8040000008040000000000200008000201000000200000040001008000200008040000000040201008000000000040200008040200008040201008040200000040000000040000000000001008000000008040000000000001000000001000000201008040201008000201008000201000000000008040201000000001008000200008040001000000200000040200008000200000000001008000001008000201000000201000000000008000200008040000008000001000040200008000201000000001008040200000000001008000201008000201008040201008000001000000001000000000000040200000000201000000000000040000000040000008040201008040200008040200008040000000000201008040000000040200008000201000040000008000001008000200008000000000040200000040200 d <<< 1278)

private def w (t : Bool) (i : Nat) : Nat :=
  if i < 142 then
    if t then word10 (142 - i) else word00 (142 - i)
  else
    if t then word11 (284 - i) else word01 (284 - i)

theorem lower : ∀ m, m ≤ 284 → ¬ Forces m 70 72 :=
  verify (w := w) (by decide) (by decide +kernel)

end Case284

theorem value_63_64 : IsBookRamsey 63 64 255 :=
  ⟨Upper.adjacent, fun m hm => Case254.lower m (by omega)⟩

#print axioms value_63_64

theorem value_70_72 : IsBookRamsey 70 72 285 :=
  ⟨Upper.gap, fun m hm => Case284.lower m (by omega)⟩

#print axioms value_70_72

end KernelBooks
