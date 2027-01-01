import BookRamsey
import BookTrim

/-! ## TrimOutside -/

/-!
# Removing more vertices

For k ≥ 4, an incidence sum outside the cut has magnitude at most k−4
unless one colour is seen just once. In that case its square is larger
by exactly 4(k−3). We charge this excess to a single row of the
transformed deficit matrix.
-/
namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X}
variable (h : Regular S (n+1)) (a : Hits S D) (many : 4 ≤ D.card)
include h

theorem boundary_sq (i : X) (hi : i ∈ D) : (cut S D i)^2 ≤ ((D.card : ℤ)-1)^2 := by
  have detail : ∀ j ∈ D.erase i, -1 ≤ S i j ∧ S i j ≤ 1 := by
    intro j hj
    have z := h.valid.2 i j (Ne.symm (mem_erase.mp hj).1)
    unfold Sign at z
    omega
  have upper := sum_le_sum (fun j hj => (detail j hj).2)
  have lower := sum_le_sum (fun j hj => (detail j hj).1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at upper lower
  unfold cut
  rw [← sum_erase_add _ _ hi,h.diag,add_zero]
  have hi' : ((D.erase i).card:ℤ) = D.card-1 := by
    have := card_erase_add_one hi
    omega
  rw [hi'] at upper lower
  nlinarith

include a many

theorem outside_sq (i : X) (hi : i ∉ D) :
    (4*(n:ℤ))^2 * ((cut S D i)^2 - (D.card-4:ℤ)^2) ≤
      4*(D.card-3:ℤ) * ∑ p ∈ D, (transform S (loss S p) i)^2 := by
  have pos : (0:ℤ) ≤ 4*(D.card-3:ℤ) := by omega
  let V (t : ℤ) := D.filter fun p => S i p=t
  have has (t : ℤ) (ht : Sign t) : 0 < (V t).card := by
    obtain ⟨p,u,v⟩ := some_hit h a many hi ht
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨u,v⟩⟩
  have g := has 1 (Or.inr rfl)
  have k := has (-1) (Or.inl rfl)
  have split : (V 1).card + (V (-1)).card = D.card ∧
      cut S D i = ((V 1).card:ℤ) - (V (-1)).card := by
    have add (j : X) (hj : j ∈ D) :
        (if S i j = 1 then 1 else (0:ℕ)) + (if S i j = -1 then 1 else 0) = 1 := by
      rcases h.valid.2 i j (fun e => hi (e.symm ▸ hj)) with e|e <;> rw [e] <;> decide
    have sub (j : X) (hj : j ∈ D) :
        S i j = (if S i j = 1 then 1 else (0:ℤ)) - (if S i j = -1 then 1 else 0) := by
      rcases h.valid.2 i j (fun e => hi (e.symm ▸ hj)) with e|e <;> rw [e] <;> decide
    simp only [V,cut,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    constructor
    · rw [← sum_add_distrib,sum_congr rfl add,sum_const,smul_eq_mul,mul_one]
    · rw [← sum_sub_distrib]
      exact sum_congr rfl sub
  by_cases z : 4 - (D.card : ℤ) ≤ cut S D i ∧ cut S D i ≤ (D.card:ℤ)-4
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by
      rcases z with ⟨lo,up⟩
      nlinarith)) (mul_nonneg pos (sum_nonneg (fun j _ => sq_nonneg _)))
  have choose : ∃ t, Sign t ∧ (V t).card=1 := by
    by_cases e : (V 1).card=1
    · exact ⟨1,Or.inr rfl,e⟩
    exact ⟨-1,Or.inl rfl,by omega⟩
  obtain ⟨t,ts,only⟩ := choose
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp only
  have m : p ∈ V t := by rw [hp];simp
  obtain ⟨mem,e⟩ := mem_filter.mp m
  have unique (j : X) (hj : j ∈ D) (u : S i j=t) : j=p := by
    have v : j ∈ V t := mem_filter.mpr ⟨hj,u⟩
    rwa [hp,mem_singleton] at v
  have s := single_le_sum (f := fun j => (transform S (loss S j) i)^2)
    (fun _ _ => sq_nonneg _) mem
  rw [scarce h a hi mem e unique] at s
  have w : (cut S D i)^2 - (D.card-4:ℤ)^2 = 4*(D.card-3:ℤ) := by
    rcases (show cut S D i=(D.card:ℤ)-2 ∨ cut S D i= 2-(D.card:ℤ) by omega) with u|u <;>
      rw [u] <;> ring
  rw [w,mul_comm]
  apply mul_le_mul_of_nonneg_left _ pos
  rcases ts with rfl|rfl <;> linarith only [s]

theorem outside_budget {F : ℤ} (diag : ∀ i ∈ D, F ≤ (transform S (loss S i) i)^2) (i : X) :
    (4*(n:ℤ))^2 * ((cut S D i)^2 - (D.card-4:ℤ)^2) ≤
      (if i ∈ D then (4*(n:ℤ))^2 * (6*(D.card:ℤ)-15) - 4*(D.card-3:ℤ)*F else 0) +
      4*(D.card-3:ℤ) * ∑ p ∈ D, (transform S (loss S p) i)^2 := by
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi]
    have horiz : (cut S D i)^2 - (D.card-4:ℤ)^2 ≤ 6*(D.card:ℤ)-15 := by
      linarith [boundary_sq h i hi]
    have vert := (diag i hi).trans
      (single_le_sum (f := fun p => (transform S (loss S p) i)^2) (fun _ _ => sq_nonneg _) hi)
    have p := mul_le_mul_of_nonneg_left horiz (sq_nonneg (4*(n:ℤ)))
    have q := mul_le_mul_of_nonneg_left vert (show (0:ℤ) ≤ 4*(D.card-3:ℤ) by omega)
    linarith only [p,q]
  · rw [ite_eq_right hi,zero_add]
    exact outside_sq h a many i hi

end Book.FourDeleted

/-! ## TrimMoment -/

/-!
# Second moment of the removed incidences

The diagonal contribution F is available when all loose edges at each
removed vertex have the same colour. Without that hypothesis we take
F = 0.
-/
namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X}

variable (h : Regular S (n+1))
include h

theorem general_lower {M : ℤ} (cap : ∀ p ∈ D, ∀ i ∈ D, loss S p i ≤ M) :
    D.card * (4*(n:ℤ)+1-(D.card-1:ℤ)*M) ≤ ∑ i, (cut S D i)^2 := by
  have bound (p : X) (hp : p ∈ D) :
      4*(n:ℤ)+1-(D.card-1:ℤ)*M ≤ ∑ j ∈ D, dot S p j := by
    have le := sum_le_sum (s := D.erase p) (fun j hj => cap p hp j (mem_of_mem_erase hj))
    have u : ((D.erase p).card:ℤ)=D.card-1 := by have := card_erase_add_one hp; omega
    rw [sum_const,nsmul_eq_mul,u] at le
    have e : (∑ j ∈ D, loss S p j) ≤ (D.card-1:ℤ)*M := by
      rw [← sum_erase_add _ _ hp,zero h,add_zero]
      exact le
    simp only [loss,sum_sub_distrib,sum_ite_eq,ite_eq_left hp] at e
    have := h.size
    omega
  have eq : (∑ i, (cut S D i)^2) = ∑ j ∈ D, ∑ k ∈ D, dot S j k := by
    simp only [cut,pow_two,dot,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    rw [h.valid.1 i j,h.valid.1 i k]
    ring
  rw [eq]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

def possible (n k M F : ℤ) : Prop :=
  (4*n)^2 * (k*(4*n+1-(k-1)*M) - (4*n+2)*(k-4)^2) ≤
    k*((4*n)^2*(6*k-15)-4*(k-3)*F) + 4*(k-3)*(k*((4*n+1)*(M*(4*n))))

theorem general (many : 4 ≤ D.card) (a : Hits S D) {M F : ℤ}
    (cap : ∀ p ∈ D, ∀ i, loss S p i ≤ M)
    (diag : ∀ i ∈ D, F ≤ (transform S (loss S i) i)^2) :
    possible n D.card M F := by
  have lo := general_lower h (fun p hp i _ => cap p hp i)
  have up := sum_le_sum (s := univ) (fun i _ => outside_budget h a many diag i)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,sum_comm] at up
  have sz : (Fintype.card X:ℤ)=4*(n:ℤ)+2 := by have := h.size;omega
  rw [sz] at up
  have e := sum_le_sum (fun p hp => energy h p (cap p hp))
  rw [sum_const,nsmul_eq_mul] at e
  unfold possible
  have low := mul_le_mul_of_nonneg_left lo (sq_nonneg (4*(n:ℤ)))
  have high := mul_le_mul_of_nonneg_left e (show (0:ℤ) ≤ 4*(D.card-3:ℤ) by omega)
  linarith only [low,up,high]

theorem one_colour {d : X → ℤ} (v : Cover S d) (i : X) :
    (transform S (loss S i) i)^2 = (4*(n:ℤ))^2 := by
  have same (j : X) : loss S i j*S i j = loss S i j*d i := by
    by_cases e : i=j
    · subst j
      rw [zero h,zero_mul,zero_mul]
    by_cases u : dot S i j < 0
    · rw [((v.loose h i j e).mp u).1]
    have z : dot S i j=0 := by have := h.off i j e;omega
    simp [loss,e,z]
  unfold transform
  simp_rw [same,← sum_mul,total h]
  rcases v.sign i with e|e <;> rw [e] <;> ring

theorem labelled (many : 4 ≤ D.card) (a : Hits S D) {d : X → ℤ} (v : Cover S d) :
    possible n D.card 4 ((4*(n:ℤ))^2) := by
  apply general h many a
  · intro p _ i
    by_cases e : p=i
    · subst p
      rw [zero h]
      decide
    rw [loss,ite_eq_right e,v.exact_products h p i e]
    rcases v.sign p with x|x <;> rcases v.sign i with y|y <;>
      rcases h.valid.2 p i e with z|z <;> rw [x,y,z] <;> decide
  · intro i _
    rw [one_colour h v]

end Book.FourDeleted

/-! ## TrimSix -/

/-!
# Deleting four, five or six vertices from a tile

The diagonal term rules out trimming to 4n−4 points as well, once n ≥ 59.
For n = 64 this includes all 252-, 253- and 254-point induced subgraphs
of a 258-point tile.
-/
namespace Book.FourDeleted
open Finset Saturation
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : X → X → ℤ} {n : ℕ} {D : Finset X}

def CutSize (n k : ℕ) : Prop :=
  (k=4 ∧ 9 ≤ n) ∨ (k=5 ∧ 18 ≤ n) ∨ (k=6 ∧ 59 ≤ n)

theorem impossible {k : ℕ} (ok : CutSize n k) : ¬ possible n k 4 ((4*(n:ℤ))^2) := by
  intro h
  unfold possible at h
  rcases ok with ⟨rfl,hn⟩|⟨rfl,hn⟩|⟨rfl,hn⟩ <;> norm_num at h
  · have p : (9:ℤ) ≤ n := by omega
    have a : 1 ≤ (n:ℤ)^2-8*n-1 := by nlinarith
    nlinarith only [p,h,mul_le_mul_of_nonneg_left a (Int.natCast_nonneg n)]
  · have p : (18:ℤ) ≤ n := by omega
    have a : 1 ≤ 2*(n:ℤ)^2-34*n-5 := by nlinarith
    nlinarith only [p,h,mul_le_mul_of_nonneg_left a (Int.natCast_nonneg n)]
  · have p : (59:ℤ) ≤ n := by omega
    have a : 1 ≤ (n:ℤ)^2-58*n-9 := by nlinarith
    nlinarith only [p,h,mul_le_mul_of_nonneg_left a (Int.natCast_nonneg n)]

theorem cut_covered (h : Regular S (n+1)) (sz : CutSize n D.card) {d : X → ℤ} (v : Cover S d) :
    Contains (keep S D) false (n-1) ∨ Contains (keep S D) true n := by
  by_contra! bad
  exact impossible sz (labelled h (by unfold CutSize at sz;omega)
    (hits_of_avoid h bad.1 bad.2) v)

theorem cut_tile {C : X → X → ℤ} (a : Board.Tile C) (sz : Fintype.card X = 4*n+2)
    (count : CutSize n D.card) :
    Contains (keep C D) false (n-1) ∨ Contains (keep C D) true n := by
  let K := put C (fun i => -C i i)
  have reg : Regular K (n+1) := Saturation.erase a (by omega)
  have cv : Cover K (fun i => C i i) := by
    apply (cover_iff_tile reg).mpr
    have eq : put K (fun i => C i i) = C := by
      funext i j
      by_cases u : i=j
      · subst j
        simp [K,put]
      · simp [K,put,u]
    rwa [eq]
  have tr (b : Bool) (k : ℕ) (z : Contains (keep K D) b k) :
      Contains (keep C D) b k := by
    have key (i j : {x // x ∉ D}) (ne : i ≠ j) : keep C D i j = keep K D i j := by
      have e : i.val ≠ j.val := fun u => ne (Subtype.ext u)
      simp [keep,K,put,e]
    obtain ⟨i,j,ne,e,f,w⟩ := z
    refine ⟨i,j,ne,(key i j ne).trans e,f,fun t => ?_⟩
    obtain ⟨x,y,u,v⟩ := w t
    exact ⟨x,y,(key _ _ x.symm).trans u,(key _ _ y.symm).trans v⟩
  exact (cut_covered reg count cv).imp (tr _ _) (tr _ _)

theorem trim_258 {C : X → X → ℤ} (a : Board.Tile C) (sz : Fintype.card X = 258)
    (lo : 4 ≤ D.card) (hi : D.card ≤ 6) :
    Contains (keep C D) false 63 ∨ Contains (keep C D) true 64 :=
  cut_tile (n := 64) a sz (by unfold CutSize; omega)

theorem five_64 (h : Regular S 65) (five : D.card=5)
    (r : ¬ Contains (keep S D) false 63) (b : ¬ Contains (keep S D) true 64) :
    ∃ p ∈ D, ∃ i, p ≠ i ∧
      (pages S (S p i) p i).card + 4 + (if S p i=1 then 1 else 2) ≤ 65 := by
  by_contra! bad
  have cap (p : X) (hp : p ∈ D) (i : X) : loss S p i ≤ 12 := by
    by_cases ne : p=i
    · subst p
      rw [zero (n := 64) h]
      decide
    have z := bad p hp i ne
    rw [loss,ite_eq_right ne,h.page_equation p i ne]
    split <;> split at z <;> omega
  have key := general (n := 64) h (by omega) (hits_of_avoid (n := 64) h r b) cap
    (F := 0) (fun _ _ => sq_nonneg _)
  rw [five] at key
  exact (by unfold possible; decide : ¬ possible ((64:ℕ):ℤ) ((5:ℕ):ℤ) 12 0) key

end Book.FourDeleted
