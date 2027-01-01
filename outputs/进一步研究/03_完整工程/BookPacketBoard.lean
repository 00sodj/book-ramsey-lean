import BookRamsey
import BookBipGrid

/-! ## BipPacketForm -/

/-!
# Local products between packets of orthogonal sign rows

A packet contains one, two or four rows. One extra code is used for
an empty packet. Across the four coordinates the original signs are
zero-padded. Their Walsh transforms are scaled by 4 divided by the
packet size. The small finite tables below are checked by the kernel,
including the symmetry of the allowed products and the Gram factors.
-/
namespace Book.BipPacketForm
open Finset

set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

abbrev Axis := Fin 4
abbrev Code := Fin 23
abbrev Mode := Fin 5

def width (m : Mode) : ℕ := if m.val < 3 then m.val else 4
def dimension (c : Code) : ℕ := (0x124924924924892448 >>> (3*c.val)) % 8
def affine (c : Code) : Prop := (0x4b3480 >>> c.val) % 2 = 1

def p (c : Code) (u : Axis) : ℤ :=
  (((0x2080a2022282a8082888aa0a2a8aa5052585a545655 >>> (2*(4*c.val+u.val)))%4 : ℕ):ℤ)-1

def f (c : Code) (u : Axis) : ℤ :=
  (((0x44406662262248442262448404442666622284444404662640446266222644484440448444044448444044484444 >>> (4*(4*c.val+u.val)))%16 : ℕ):ℤ)-4

def phi (c d : Code) : ℤ :=
  (((0x20618418410218410210208020410020010620418418210418210210008618208608418420610218410218408010218218218210418620210418210418008210410410410418410220618410208018410218608218210418210620418210008418210420010410410218418420608010210218410410410410210418418620008210210418218218218418410210208020618418410218218218210418210210008620418418210410410410410218408010218420610218410020410410210418008210418620210418208618218410208018410218410220618410410410410210008418210418210620418218218218408010210218410218418420608218608610008210210418210418418620010420020420618418410218410210208020410020010418210620418210008418210420010410410218408010218420610218410020410410008210210418210418418620010420020420618418410218410210208020410020010008210210418210418418620010420020410410410410410410410410410410410410 >>> (6*(23*c.val+d.val)))%64 : ℕ):ℤ)-16

def tile (c d : Code) : ℤ := 1-2*(((0xaaaaab5101108388af0f000089a8b33330007f8080e8882e022bfc000199998b220281e1e0238222011594aaaaa8aaaaab33330199998aaaaa8aaaaaaaaaaa000000 >>> (23*c.val+d.val))%2 : ℕ):ℤ)

def permitted (m : Mode) (c : Code) := dimension c = width m ∧ (m.val = 3 → affine c)

def join (m n : Mode) := 0 < width m ∧ width m = width n ∧
  (width m = 4 → m.val = 3 ∨ n.val = 3)

theorem inactive : ∀ c (u : Axis), dimension c ≤ u.val → f c u = 0 := by decide +kernel
theorem formula : ∀ c d, (∑ u, f c u * f d u) = phi c d := by decide +kernel
theorem signed : ∀ c d, Sign (tile c d) := by unfold Sign; decide +kernel

private theorem allowed : ∀ c d, 0 < dimension c → dimension c = dimension d →
    (dimension c = 4 → affine c ∨ affine d) →
    tile c d = tile d c ∧ 4 * tile c d = ∑ u, f c u * p d u := by
  unfold affine
  decide +kernel

theorem products {m n : Mode} {c d : Code} (h : join m n)
    (a : permitted m c) (b : permitted n d) :
    tile c d = tile d c ∧ 4 * tile c d = ∑ u, f c u * p d u := by
  apply allowed
  · rw [a.1]
    exact h.1
  · rw [a.1,b.1,h.2.1]
  · intro e
    rw [a.1] at e
    exact (h.2.2 e).imp a.2 b.2

private def addUp (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => addUp g k + g k

def total {n : ℕ} (g : Fin n → ℤ) := addUp (fun i => if e : i<n then g ⟨i,e⟩ else 0) n

theorem total_sum {n : ℕ} (g : Fin n → ℤ) : (∑ i, g i) = total g := by
  let F := fun (i : ℕ) => if e : i<n then g ⟨i,e⟩ else 0
  have aux (k : ℕ) : (∑ i : Fin k, F i.val) = addUp F k := by
    induction k with
    | zero => simp [addUp]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih,addUp]
  simpa [F,total] using aux n

end Book.BipPacketForm

/-! ## BipPacketBoard -/

/-!
# A certificate for symmetric block matrices on unequal groups

Each group uses packets from a local orthogonal system. A cell chooses
one packet at each end, one sign, and a small bilinear form. Different
groups have orthogonal rows by pairing the contributions with opposite
signs. For a single group, the certificate checks the weighted Gram
matrix of its local packets. All counts, pairings and signs are verified
independently of the algorithm used to construct them.
-/
namespace Book.BipPacketForm
open Finset

set_option maxHeartbeats 4400000
set_option maxRecDepth 16000

variable {n t r : ℕ}

structure Table (n t r : ℕ) where
  size : Fin t → ℕ
  typ : Fin n → Fin t
  mode : Fin t → Fin r → Mode
  code : (a : Fin t) → Fin r → Fin (size a) → Code
  mask : Fin t → ℕ
  word : Fin t → Fin r → Axis → ℕ
  select : Fin n → Fin n → Fin r
  eps : Fin n → Fin n → ℤ
  mate : Fin n → Fin n → Fin n → Fin n
  weight : Fin t → Fin r → ℤ

namespace Table

variable (d : Table n t r)

abbrev height (i : Fin n) := d.size (d.typ i)
abbrev Vertex := Σ i : Fin n, Fin (d.height i)

def choice (i j : Fin n) (x : Fin (d.height i)) :=
  d.code (d.typ i) (d.select i j) x

def board (u v : d.Vertex) : ℤ :=
  d.eps u.1 v.1 * tile (d.choice u.1 v.1 u.2) (d.choice v.1 u.1 v.2)

def term (i k : Fin n) (x : Fin (d.height i)) (z : Fin (d.height k)) (j : Fin n) : ℤ :=
  if d.select j i = d.select j k then
    d.eps i j * d.eps k j * ((d.height j : ℤ) * phi (d.choice i j x) (d.choice k j z))
  else 0

def Opposite (i k j : Fin n) : Prop :=
  let l := d.mate i k j
  d.select j i = d.select j k →
  d.select l i = d.select l k ∧ d.mate i k l = j ∧ d.height j = d.height l ∧
  d.select i j = d.select i l ∧ d.select k j = d.select k l ∧
  d.eps i j * d.eps k j = -(d.eps i l * d.eps k l)

def Counterpart (i : Fin n) : Prop :=
  ∀ k : Fin n, i.val < k.val → ∀ j, d.Opposite i k j

def Local (a : Fin t) (x : Fin (d.size a)) : Prop :=
  ∀ z, x ≠ z →
    total (fun c => d.weight a c * phi (d.code a c x) (d.code a c z)) ≤ 0

structure Verified : Prop where
  masks : ∀ a, BipGrid.Mask (d.size a) (d.mask a)
  legal : ∀ a c x, permitted (d.mode a c) (d.code a c x)
  entries : ∀ a c u x, p (d.code a c x) u = if u.val < width (d.mode a c)
    then BipGrid.value (d.word a c u) x.val else 0
  balance : ∀ a c (u : Axis), u.val < width (d.mode a c) →
    2*((d.word a c u &&& d.mask a)%4095) = d.size a
  orthogonal : ∀ a c e (u v : Axis), u.val < width (d.mode a c) →
    v.val < width (d.mode a e) →
    BipGrid.gram (d.size a) (d.mask a) (d.word a c u) (d.word a e v) =
      if c=e ∧ u=v then (d.size a : ℤ) else 0
  joins : ∀ i j, join (d.mode (d.typ i) (d.select i j)) (d.mode (d.typ j) (d.select j i))
  signs : ∀ i j, Sign (d.eps i j)
  symmetric : ∀ i j, d.eps i j = d.eps j i
  counts : ∀ i c, d.weight (d.typ i) c =
    total (fun j => if d.select i j = c then (d.height j : ℤ) else 0)
  pairs : ∀ i, d.Counterpart i
  bounds : ∀ a x, d.Local a x

variable {d}

namespace Verified
variable (h : d.Verified)
include h

theorem symmetricBoard (u v : d.Vertex) : d.board u v = d.board v u := by
  rw [board,board,h.symmetric u.1]
  exact congrArg _ (products (h.joins u.1 v.1) (h.legal _ _ u.2) (h.legal _ _ v.2)).1

theorem signsBoard (u v : d.Vertex) : Sign (d.board u v) := by
  have a := signed (d.choice u.1 v.1 u.2) (d.choice v.1 u.1 v.2)
  rw [board]
  rcases h.signs u.1 v.1 with e|e <;> rcases a with t|t <;>
    rw [e,t] <;> unfold Sign <;> decide

theorem scaled (i j : Fin n) (x : Fin (d.height i)) (y : Fin (d.height j)) :
    4*d.board ⟨i,x⟩ ⟨j,y⟩ =
      d.eps i j * ∑ u, f (d.choice i j x) u * p (d.choice j i y) u := by
  have a := (products (h.joins i j) (h.legal _ _ x) (h.legal _ _ y)).2
  unfold board choice
  dsimp only
  rw [← a]
  ring

theorem balanced (v : d.Vertex) : row d.board v = 0 := by
  rcases v with ⟨i,x⟩
  have b (j : Fin n) (u : Axis) : (∑ y, p (d.choice j i y) u) = 0 := by
    unfold choice
    simp only [h.entries]
    by_cases e : u.val < width (d.mode (d.typ j) (d.select j i))
    · simp only [e,↓reduceIte]
      exact BipGrid.sum_zero (h.masks _) _ (h.balance _ _ _ e)
    · simp [e]
  have block (j : Fin n) : (∑ y, d.board ⟨i,x⟩ ⟨j,y⟩) = 0 := by
    have e : 4*(∑ y, d.board ⟨i,x⟩ ⟨j,y⟩) = 0 := by
      rw [mul_sum]
      simp only [h.scaled,← mul_sum]
      rw [sum_comm]
      simp only [← mul_sum,b,mul_zero,sum_const_zero]
    omega
  rw [row,Fintype.sum_sigma]
  exact sum_eq_zero fun j _ => block j

theorem localGram (a : Fin t) (c e : Fin r) (u v : Axis) :
    (∑ x, p (d.code a c x) u * p (d.code a e x) v) =
      if c=e ∧ u=v ∧ u.val < width (d.mode a c) then (d.size a : ℤ) else 0 := by
  simp only [h.entries]
  by_cases l : u.val < width (d.mode a c)
  · by_cases r : v.val < width (d.mode a e)
    · simp only [l,r,↓reduceIte,BipGrid.products (h.masks a),h.orthogonal _ _ _ _ _ l r,and_true]
    · have ne : ¬(c=e ∧ u=v) := by
        rintro ⟨rfl,rfl⟩
        exact r l
      simp [r,l,ne]
  · simp [l]

omit h in
private theorem expand {Y : Type} [Fintype Y]
    (a b : Axis → ℤ) (P Q : Axis → Y → ℤ) :
    (∑ y, (∑ u, a u * P u y) * (∑ v, b v * Q v y)) =
      ∑ u, ∑ v, a u * b v * (∑ y, P u y * Q v y) := by
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _

theorem joined (i k j : Fin n) (x : Fin (d.height i)) (z : Fin (d.height k)) :
    (∑ y, (∑ u, f (d.choice i j x) u * p (d.choice j i y) u) *
          (∑ v, f (d.choice k j z) v * p (d.choice j k y) v)) =
    if d.select j i = d.select j k then
      (d.height j : ℤ) * phi (d.choice i j x) (d.choice k j z) else 0 := by
  rw [expand _ _ (fun u y => p (d.choice j i y) u) (fun v y => p (d.choice j k y) v)]
  simp only [choice,h.localGram]
  by_cases e : d.select j i = d.select j k
  · simp only [e,↓reduceIte,true_and]
    rw [← formula,mul_sum]
    apply sum_congr rfl
    intro u _
    by_cases a : u.val < width (d.mode (d.typ j) (d.select j k))
    · simp only [a,and_true,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
      exact mul_comm _ _
    · have b : dimension (d.code (d.typ i) (d.select i j) x) ≤ u.val := by
        rw [(h.legal _ _ x).1,(h.joins i j).2.1,e]
        omega
      simp [a,inactive _ _ b]
  · simp [e]

theorem gramPoint (i k j : Fin n) (x : Fin (d.height i)) (z : Fin (d.height k)) :
    16*(∑ y, d.board ⟨i,x⟩ ⟨j,y⟩ * d.board ⟨k,z⟩ ⟨j,y⟩) = d.term i k x z j := by
  have step (y : Fin (d.height j)) :
      16*(d.board ⟨i,x⟩ ⟨j,y⟩ * d.board ⟨k,z⟩ ⟨j,y⟩) =
        (4*d.board ⟨i,x⟩ ⟨j,y⟩) * (4*d.board ⟨k,z⟩ ⟨j,y⟩) := by ring
  rw [mul_sum]
  simp only [step,h.scaled]
  simp_rw [mul_mul_mul_comm (d.eps i j) _ (d.eps k j)]
  rw [← mul_sum,h.joined]
  unfold term
  split <;> simp

theorem gram (i k : Fin n) (x : Fin (d.height i)) (z : Fin (d.height k)) :
    16*dot d.board ⟨i,x⟩ ⟨k,z⟩ = ∑ j, d.term i k x z j := by
  rw [dot,Fintype.sum_sigma,mul_sum]
  exact sum_congr rfl fun j _ => h.gramPoint i k j x z

theorem cross (i k : Fin n) (lt : i.val < k.val) (x : Fin (d.height i)) (z : Fin (d.height k)) :
    dot d.board ⟨i,x⟩ ⟨k,z⟩ = 0 := by
  let m := fun j => if d.select j i = d.select j k then d.mate i k j else j
  have inv : Function.Involutive m := by
    intro j
    by_cases e : d.select j i = d.select j k
    · obtain ⟨a,b,_⟩ := h.pairs i k lt j e
      simp only [m,e,a,b,↓reduceIte]
    · simp only [m,e,↓reduceIte]
  have cancel (j : Fin n) : d.term i k x z (m j) = -d.term i k x z j := by
    by_cases e : d.select j i = d.select j k
    · obtain ⟨a,_,b,c,f,g⟩ := h.pairs i k lt j e
      simp only [m,e,a,term,choice,b,c,f,g,↓reduceIte,neg_mul,neg_neg]
    · simp [m,e,term]
  have perm := Equiv.sum_comp (Equiv.mk m m inv inv) (d.term i k x z)
  change (∑ j, d.term i k x z (m j)) = _ at perm
  simp only [cancel,sum_neg_distrib,← h.gram] at perm
  omega

theorem within (i : Fin n) (x z : Fin (d.height i)) (ne : x ≠ z) :
    dot d.board ⟨i,x⟩ ⟨i,z⟩ ≤ 0 := by
  let g := fun c => phi (d.code (d.typ i) c x) (d.code (d.typ i) c z)
  have aux (j : Fin n) : d.term i i x z j = (d.height j : ℤ) * g (d.select i j) := by
    have b : d.eps i j * d.eps i j = 1 := by
      rcases h.signs i j with e|e <;> rw [e] <;> decide
    simp only [term,↓reduceIte,b,one_mul,choice,g]
  have l : total (fun c => d.weight (d.typ i) c * g c) ≤ 0 := h.bounds (d.typ i) x z ne
  rw [← total_sum] at l
  simp only [h.counts,← total_sum,sum_mul,ite_mul,zero_mul] at l
  rw [sum_comm] at l
  simp only [sum_ite_eq,mem_univ,↓reduceIte] at l
  have e := h.gram i i x z
  simp only [aux] at e
  omega

theorem off (u v : d.Vertex) (ne : u ≠ v) : dot d.board u v ≤ 0 := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨k,z⟩
  rcases lt_trichotomy i k with lt|eq|gt
  · exact le_of_eq (h.cross i k lt x z)
  · subst k
    exact h.within i x z (fun e => ne (by rw [e]))
  · have f (a b : d.Vertex) : dot d.board a b = dot d.board b a :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [f]
    exact le_of_eq (h.cross k i gt z x)

omit h in
theorem cardinal {q : ℕ} (size : total (fun i => (d.height i : ℤ)) = 4*q) :
    Fintype.card d.Vertex = 4*q := by
  rw [← total_sum] at size
  simp only [Vertex,Fintype.card_sigma,Fintype.card_fin]
  exact_mod_cast size

theorem witnessGrid {q : ℕ} (size : total (fun i => (d.height i : ℤ)) = 4*q) :
    KLift.Witness q :=
  ⟨d.Vertex,inferInstance,d.board,cardinal size,⟨⟨h.symmetricBoard,h.signsBoard⟩,h.balanced,h.off⟩⟩

end Verified
end Table
end Book.BipPacketForm
