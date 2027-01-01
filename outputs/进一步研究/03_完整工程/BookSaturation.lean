import BookRamsey
import BookMarked

/-! ## MarkedObstruction -/

/-!
# Why the two exceptions matter

Suppose the diagonal is the product of two distinct columns everywhere.
At an order congruent to four modulo eight the only possibility is
order four. This obstruction does not apply when the two marked
positions are excluded from the product condition.
-/

namespace Book.MarkedHadamard
open Finset Barrier

variable {X : Type} [Fintype X]

private theorem twice_mod (f : X → X → ℤ) (sym : ∀ j k, f j k = f k j)
    (eight : ∀ j k, f j k % 8 = 0) :
    (∑ j, ∑ k, f j k) % 16 = (∑ j, f j j) % 16 := by
  classical
  let e := Fintype.equivFin X
  let g (j k : X) := if e j < e k then f j k else 0
  have eq (j k : X) : f j k = g j k + g k j + if j = k then f j j else 0 := by
    by_cases h : j = k
    · subst k
      simp [g]
    rcases lt_or_gt_of_ne (e.injective.ne h) with hl | hr
    · simp [g,hl,not_lt_of_ge hl.le,h]
    · simp [g,hr,not_lt_of_ge hr.le,h,sym j k]
  have em : (∑ j, ∑ k, g j k) % 8 = 0 := by
    have t := mod_sum 8 (fun j => ∑ k, g j k) (fun _ => 0) (by
      intro j
      have v := mod_sum 8 (g j) (fun _ => 0) (by
        intro k
        unfold g
        split
        · exact eight j k
        · rfl)
      simpa using v)
    simpa using t
  have tot : (∑ j, ∑ k, f j k) =
      (∑ j, ∑ k, g j k) + (∑ j, ∑ k, g j k) + ∑ j, f j j := by
    calc
      _ = ∑ j, ∑ k, (g j k + g k j + if j = k then f j j else 0) :=
        sum_congr rfl fun j _ => sum_congr rfl fun k _ => eq j k
      _ = _ := by
        simp only [sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
        rw [sum_comm (f := fun j k => g k j)]
  omega

section Normalized
variable [DecidableEq X] {H : X → X → ℤ} {a b : X}

/-- A positive diagonal entry away from the two marked positions
would give two incompatible residues for the same weighted sum. -/
private theorem positive_mod (h : Hadamard H) (unit : ∀ j, H j a = 1)
    (diag : ∀ j, H j j = H j b) (ne : a ≠ b)
    {i : X} (ia : i ≠ a) (ib : i ≠ b) (pos : H i i = 1) :
    ((Fintype.card X : ℤ) * Fintype.card X) % 16 =
      (2 * (Fintype.card X : ℤ)) % 16 := by
  let t : ℤ := Fintype.card X
  let u (j : X) := 1 - H i j
  let f (j k : X) := (1 - H j k) * u j * u k
  have ortho (x y : X) : dot H x y = if x = y then t else 0 := by
    by_cases e : x = y
    · subst y
      have sq (z : X) : H x z * H x z = 1 := by
        rcases h.sign x z with c | c <;> rw [c] <;> decide
      simp [dot,sq,t]
    · simp [e,h.orth _ _ e]
  have rows (j : X) : (∑ k, H j k) = if j = a then t else 0 := by
    have eq := ortho j a
    simpa only [dot,h.symm a _,unit,mul_one] using eq
  have su : (∑ k, u k) = t := by
    simp [u,sum_sub_distrib,rows,ia,t]
  have inner (j : X) : (∑ k, H j k * u k) =
      (if j = a then t else 0) - (if j = i then t else 0) := by
    simp only [u,mul_sub,mul_one,sum_sub_distrib,rows]
    rw [← ortho j i]
    rfl
  have sumf : (∑ j, ∑ k, f j k) = t*t := by
    have block (j : X) : (∑ k, f j k) = u j * t - u j * ∑ k, H j k * u k := by
      rw [← su, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      unfold f
      ring
    simp only [block,inner,sum_sub_distrib,mul_sub,mul_ite,mul_zero,sum_ite_eq',
      mem_univ,↓reduceIte,← sum_mul,su]
    simp [u,unit,pos]
  have diagf : (∑ j, f j j) = 2*t := by
    have one (j : X) :
        f j j = 2 * (1 - H b j - H i j + H b j * H i j) := by
      unfold f u
      rw [diag,h.symm j b]
      rcases h.sign i j with c | c <;> rw [c] <;> ring
    have db : (∑ j, H b j * H i j) = 0 := h.orth b i (Ne.symm ib)
    simp only [one,← mul_sum,sum_add_distrib,sum_sub_distrib,rows,db,
      ite_eq_right ia,ite_eq_right (Ne.symm ne),sum_const,card_univ,nsmul_eq_mul]
    simp [t]
  have sym (j k : X) : f j k = f k j := by
    unfold f
    rw [h.symm j k]
    ring
  have eight (j k : X) : f j k % 8 = 0 := by
    unfold f u
    rcases h.sign j k with d | d <;> rcases h.sign i j with c | c <;>
      rcases h.sign i k with v | v <;> rw [d,c,v] <;> decide
  have z := twice_mod f sym eight
  rw [sumf,diagf] at z
  exact z

private theorem obstruction (h : Hadamard H) (unit : ∀ j, H j a = 1)
    (diag : ∀ j, H j j = H j b) (ne : a ≠ b)
    (size : Fintype.card X % 8 = 4) : Fintype.card X = 4 := by
  have neg (i : X) (ia : i ≠ a) (ib : i ≠ b) : H i i = -1 := by
    rcases h.sign i i with d | d
    · exact d
    have bad := positive_mod h unit diag ne ia ib d
    have vals : (Fintype.card X : ℤ) % 16 = 4 ∨ (Fintype.card X : ℤ) % 16 = 12 := by
      omega
    rw [Int.mul_emod] at bad
    rcases vals with v | v <;> rw [v] at bad <;> omega
  have bound (i : X) :
      H b i ≤ -1 + (if i = a then 2 else 0) + (if i = b then 2 else 0) := by
    rw [h.symm b i,← diag]
    by_cases ia : i = a
    · rcases h.sign i i with e | e <;> rw [e] <;> split_ifs <;> omega
    by_cases ib : i = b
    · rcases h.sign i i with e | e <;> rw [e] <;> split_ifs <;> omega
    rw [neg i ia ib,ite_eq_right ia,ite_eq_right ib]
    decide
  have zero := h.orth b a (Ne.symm ne)
  simp only [dot,h.symm a _,unit,mul_one] at zero
  have lim := sum_le_sum (fun i (_ : i ∈ univ) => bound i)
  simp only [zero, sum_add_distrib, sum_ite_eq',mem_univ,↓reduceIte,sum_const,
    card_univ,nsmul_eq_mul] at lim
  omega

end Normalized

theorem FullOrder.four_only {r : ℕ} (f : FullOrder r) (hr : r % 8 = 4) : r = 4 := by
  classical
  obtain ⟨X,fX,H,a,b,hc,h,ne,mark⟩ := f
  let K (i j : X) := H a a * H i a * H i j * H j a
  have sym (i j : X) : K i j = K j i := by
    unfold K
    rw [h.symm i j]
    ring
  have prod {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> unfold Sign <;> decide
  have signs (i j : X) : Sign (K i j) :=
    prod (prod (prod (h.sign _ _) (h.sign _ _)) (h.sign _ _)) (h.sign _ _)
  have orth (i j : X) (e : i ≠ j) : dot K i j = 0 := by
    have eq (k : X) : K i k * K j k =
        H i a * H j a * (H i k * H j k) := by
      unfold K
      rcases h.sign a a with z | z <;> rcases h.sign k a with w | w <;>
        rw [z,w] <;> ring
    unfold dot
    simp_rw [eq]
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (h.orth _ _ e)
  have unit (i : X) : K i a = 1 := by
    unfold K
    rcases h.sign a a with z | z <;> rcases h.sign i a with w | w <;>
      rw [z,w] <;> decide
  have corner : H b a = 1 := by
    have t := mark b
    rcases h.sign b b with z | z <;> rw [z] at t <;> omega
  have diag (i : X) : K i i = K i b := by
    unfold K
    rw [mark i,corner]
    rcases h.sign i a with z | z <;> rw [z] <;> ring
  rw [← hc]
  exact obstruction ⟨⟨sym,signs⟩,orth⟩ unit diag ne (by rwa [hc])

theorem not_full_324 : ¬FullOrder 324 :=
  fun f => absurd (f.four_only (by decide)) (by decide)

section Tile

/-- At an order congruent to six modulo eight, the ordinary tile
construction always fails. The two-matrix lift can still apply. -/
theorem no_tile_six (size : Fintype.card X % 8 = 6)
    {C : X → X → ℤ} (h : Board.Tile C) : False := by
  classical
  have residue : Fintype.card X % 4 = 2 := by omega
  obtain ⟨i, neg⟩ : ∃ i, C i i = -1 := by
    by_contra! hh
    have plus (j : X) := (h.sign j j).resolve_left (hh j)
    have eq : trace C = Fintype.card X := by simp [trace,plus]
    have tr := trace_options h residue
    omega
  let t : ℤ := Fintype.card X
  let u (j : X) := 1 - C i j
  let f (j k : X) := (1 - C j k) * u j * u k
  have su : (∑ k, u k) = t := by
    have r := h.rows i
    unfold row at r
    simp [u,sum_sub_distrib,r,neg,t]
  have inner (j : X) : (∑ k, C j k * u k) =
      2 - (if j = i then t+2 else 0) := by
    simp only [u,mul_sub,mul_one,sum_sub_distrib]
    change row C j - dot C j i = _
    rw [h.rows,gram_exact h residue,neg]
    unfold t
    ring
  have sumf : (∑ j, ∑ k, f j k) = t*t + 4 := by
    have block (j : X) : (∑ k, f j k) = u j * t - u j * ∑ k, C j k * u k := by
      rw [← su, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      unfold f
      ring
    simp only [block,inner,sum_sub_distrib,mul_sub,mul_ite,mul_zero,sum_ite_eq',
      mem_univ,↓reduceIte,← sum_mul,su]
    simp only [u,neg]
    ring
  have cu : (∑ j, C j j * u j) = -2 := by
    have v : (∑ j, dot C j i) = 2 + trace C := by
      simp only [gram_exact h residue,neg,sum_sub_distrib,← sum_mul,sum_ite_eq',
        mem_univ,↓reduceIte, sum_const, nsmul_eq_mul, card_univ, trace]
      ring
    have row0 := h.rows i
    unfold row at row0
    rw [neg] at row0
    have hv : (∑ j, dot C j i) = ∑ j, C j j * C i j := by
      unfold dot
      rw [sum_comm]
      have eq (j : X) : (∑ k, C k j * C i j) = (1 + C j j)*C i j := by
        rw [← sum_mul,← h.rows]
        unfold row
        simp_rw [h.symm _ j]
      simp only [eq,add_mul,one_mul,sum_add_distrib,row0]
      ring
    rw [hv] at v
    simp only [u,mul_sub,mul_one,sum_sub_distrib,v,trace]
    ring
  have diagf : (∑ j, f j j) = 2*t+4 := by
    have one (j : X) : f j j = 2 * (u j - C j j * u j) := by
      unfold f u
      rcases h.sign i j with c | c <;> rw [c] <;> ring
    simp only [one,← mul_sum,sum_sub_distrib,su,cu]
    ring
  have sym (j k : X) : f j k = f k j := by
    unfold f
    rw [h.symm j k]
    ring
  have eight (j k : X) : f j k % 8 = 0 := by
    unfold f u
    rcases h.sign j k with d | d <;> rcases h.sign i j with c | c <;>
      rcases h.sign i k with v | v <;> rw [d,c,v] <;> decide
  have bad := twice_mod f sym eight
  rw [sumf,diagf,Int.add_emod,Int.mul_emod] at bad
  have vals : t % 16 = 6 ∨ t % 16 = 14 := by unfold t; omega
  unfold t at bad vals
  rcases vals with v | v <;> rw [v] at bad <;> omega

end Tile
end Book.MarkedHadamard

/-! ## MarkedTrace -/

/-!
# Balanced diagonal for ordinary tiles

A completed tile has trace zero or negative four. The latter option
is impossible at even orders greater than four by integrality of
the trace of a spectral projector. This forces an equal number of
positive and negative diagonal entries in the tile.
-/

namespace Book.MarkedHadamard
open Finset Barrier

variable {X : Type} [Fintype X] {H : X → X → ℤ}

set_option maxHeartbeats 600000 in
theorem trace_square (h : Hadamard H) (pos : 0 < Fintype.card X) :
    ∃ k : ℕ, trace H ^ 2 =
      (Fintype.card X : ℤ) * (2 * (k : ℤ) - (Fintype.card X : ℤ)) ^ 2 := by
  classical
  let n : ℝ := Fintype.card X
  let r : ℝ := Real.sqrt n
  have hp : 0 < n := Nat.cast_pos.mpr pos
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r ^ 2 = n := Real.sq_sqrt hp.le
  let S : Matrix X X ℝ := Matrix.of fun i j => (H i j : ℝ)
  have ss : S * S = (r ^ 2) • (1 : Matrix X X ℝ) := by
    rw [hr2]
    ext i j
    have step : (S*S) i j = (dot H i j : ℝ) := by
      simp only [Matrix.mul_apply, S, Matrix.of_apply, dot, Int.cast_sum, Int.cast_mul]
      exact sum_congr rfl (fun k _ => by rw [h.symm k j])
    rw [step]
    by_cases e : i = j
    · subst j
      have sq (k : X) : H i k * H i k = 1 := by
        rcases h.sign i k with c | c <;> rw [c] <;> decide
      simp [dot,sq,n]
    · simp [h.orth i j e,e]
  let E := (1/2 : ℝ) • ((1 : Matrix X X ℝ) + r⁻¹ • S)
  have ee : E * E = E := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      one_mul,mul_one,ss]
    match_scalars <;> field_simp <;> ring
  have integ : ∃ k : ℕ, E.trace = (k : ℝ) := by
    have e : IsIdempotentElem E.toLin' := by
      change E.toLin' ∘ₗ E.toLin' = E.toLin'
      rw [← Matrix.toLin'_mul, ee]
    have p := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr e
    exact ⟨_, E.trace_toLin'_eq.symm.trans p.trace⟩
  obtain ⟨k,hk⟩ := integ
  refine ⟨k,?_⟩
  have ts : S.trace = (trace H : ℝ) := by
    simp [Matrix.trace,Matrix.diag,S,trace]
  have eq : (trace H : ℝ) = r * (2 * (k : ℝ) - n) := by
    simp only [E,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,ts,smul_eq_mul] at hk
    field_simp at hk
    unfold n
    linarith
  have eq2 : (trace H : ℝ)^2 = n * (2 * (k : ℝ) - n)^2 := by
    rw [eq,mul_pow,hr2]
  unfold n at eq2
  exact_mod_cast eq2

theorem small_trace (h : Hadamard H) (large : 4 < Fintype.card X)
    (even : Fintype.card X % 2 = 0) (lo : -4 ≤ trace H) (hi : trace H ≤ 4) :
    trace H = 0 := by
  obtain ⟨k,hk⟩ := trace_square h (by omega)
  by_contra n
  have nz : 2 * (k : ℤ) - (Fintype.card X : ℤ) ≠ 0 := by
    intro e
    simp [e,n] at hk
  have abs : 4 ≤ (2 * (k : ℤ) - (Fintype.card X : ℤ)) ^ 2 := by
    rcases (show 2 * (k : ℤ) - (Fintype.card X : ℤ) ≤ -2 ∨
        2 ≤ 2 * (k : ℤ) - (Fintype.card X : ℤ) from by omega) with h1 | h2
    · nlinarith
    · nlinarith
  have large' : 5 ≤ (Fintype.card X : ℤ) := by omega
  have lb := mul_le_mul large' abs (by decide : (0 : ℤ) ≤ 4) (by omega)
  nlinarith

theorem trace_zero (h : Board.Tile H) (size : Fintype.card X % 4 = 2)
    (large : 2 < Fintype.card X) : trace H = 0 := by
  have t : trace (complete H) = 2 * trace H := by
    unfold trace
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [complete,trace]
    ring
  have a := trace_options h size
  have b := small_trace (complete_marked h size).toHadamard
    (by simp only [Index,Fintype.card_option]; omega)
    (by simp only [Index,Fintype.card_option]; omega) (by omega) (by omega)
  omega

end Book.MarkedHadamard

/-! ## Saturation -/

/-!
# Regular witnesses for consecutive book numbers

A saturated edge has as many pages as its colour permits. Give each vertex
one of the two colours and require that every saturated edge has an
endpoint labelled in the opposite colour. This condition admits an exact
Hadamard completion. When the labelling exists it is unique.
-/

namespace Book.Saturation
open Finset MarkedHadamard

variable {T : Type} [Fintype T] {K C : T → T → ℤ} {d : T → ℤ} {n : ℕ}

structure Regular (K : T → T → ℤ) (n : ℕ) : Prop where
  size : Fintype.card T + 2 = 4*n
  valid : Valid K
  diag : ∀ i, K i i = 0
  rows : ∀ i, row K i = 1
  off : ∀ i j, i ≠ j → dot K i j ≤ 0

/-- With the regularity hypotheses, zero inner product is precisely
saturation of the edge. -/
structure Cover (K : T → T → ℤ) (d : T → ℤ) : Prop where
  sign : ∀ i, Sign (d i)
  hits : ∀ i j, i ≠ j → dot K i j = 0 → d i = -K i j ∨ d j = -K i j

theorem Regular.exact_value (h : Regular K n) : IsBookRamsey (n-1) n (4*n-1) := by
  classical
  have z := h.size
  refine ⟨consecutive_upper n (by omega), fun m hm => ?_⟩
  apply witness h.valid _ _ (by omega)
  all_goals
    intro i j e col
    have p := four_pages h.valid e col
    have u := h.off i j e
    rw [h.rows,h.rows,h.diag,h.diag] at p
    omega

theorem Regular.page_equation [DecidableEq T] (h : Regular K n) (i j : T)
    (ne : i ≠ j) :
    dot K i j = 4 * ((pages K (K i j) i j).card + (if K i j = 1 then (1:ℤ) else 2) - n) := by
  have z := h.size
  have k := four_pages h.valid ne (rfl : K i j = K i j)
  rw [h.rows,h.rows,h.diag,h.diag] at k
  rcases h.valid.2 i j ne with e|e <;> rw [e] at k ⊢ <;> norm_num at k ⊢ <;> omega

section Diagonal
variable [DecidableEq T]

/-- Add d to the diagonal. -/
def put (K : T → T → ℤ) (d : T → ℤ) (i j : T) := K i j + if i=j then d i else 0

private theorem rows (K : T → T → ℤ) (d : T → ℤ) (i : T) :
    row (put K d) i = row K i + d i := by
  simp [put,row,sum_add_distrib]

private theorem products (v : Valid K) (d : T → ℤ) (i j : T) (ne : i ≠ j) :
    dot (put K d) i j = dot K i j + (d i + d j) * K i j := by
  simp only [dot,put,add_mul,mul_add,sum_add_distrib,mul_ite,ite_mul,
    mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  rw [ite_eq_right ne, v.1 j i]
  ring

theorem cover_iff_tile (h : Regular K n) : Cover K d ↔ Board.Tile (put K d) := by
  constructor
  · intro a
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i j
      by_cases z : i=j
      · rw [z]
      simp [put,z,Ne.symm z,h.valid.1 i j]
    · intro i j
      by_cases z : i=j
      · subst j
        simpa [put,h.diag] using a.sign i
      simpa [put,z] using h.valid.2 i j z
    · intro i
      rw [rows,h.rows]
      simp [put,h.diag]
    · intro i j ne
      rw [products h.valid d i j ne]
      have p := h.page_equation i j ne
      have q := h.off i j ne
      have gap : dot K i j = 0 ∨ dot K i j ≤ -4 := by omega
      rcases gap with z|z
      · rw [z,zero_add]
        rcases a.hits i j ne z with w|w
        · rw [w]
          rcases h.valid.2 i j ne with k|k <;> rcases a.sign j with v|v <;>
            rw [k,v] <;> decide
        · rw [w]
          rcases h.valid.2 i j ne with k|k <;> rcases a.sign i with u|u <;>
            rw [k,u] <;> decide
      have r : (d i + d j) * K i j ≤ 2 := by
        rcases h.valid.2 i j ne with k|k <;> rcases a.sign i with u|u <;>
          rcases a.sign j with v|v <;> rw [u,v,k] <;> decide
      omega
  · intro a
    have sd (i : T) : Sign (d i) := by simpa [put,h.diag] using a.sign i i
    refine ⟨sd, fun i j ne e => ?_⟩
    have z := a.bound i j ne
    rw [products h.valid d i j ne,e] at z
    rcases sd i with u|u <;> rcases sd j with v|v <;> rcases h.valid.2 i j ne with k|k <;>
      rw [u,v,k] at z <;> omega

theorem cover_iff_marked (h : Regular K n) : Cover K d ↔
    ∃ H : Index T → Index T → ℤ, Marked H ∧ core H = put K d := by
  have z := h.size
  rw [cover_iff_tile h,tile_iff (by omega)]

/-- Erasing the diagonal of a tile produces a regular witness. -/
theorem erase (a : Board.Tile C) (size : Fintype.card T + 2 = 4*n) :
    Regular (put C (fun i => -C i i)) n := by
  have v : Valid C := ⟨a.symm,fun i j _ => a.sign i j⟩
  refine ⟨size,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i j
    by_cases e : i=j
    · rw [e]
    simp [put,e,Ne.symm e,a.symm i j]
  · intro i j e
    simpa [put,e] using a.sign i j
  · intro i
    simp [put]
  · intro i
    rw [rows,a.rows]
    ring
  · intro i j e
    rw [products v _ _ _ e,gram_exact a (by omega),ite_eq_right e]
    rcases a.sign i i with x|x <;> rcases a.sign j j with y|y <;>
      rcases a.sign i j with z|z <;> rw [x,y,z] <;> decide

end Diagonal

theorem of_tile (a : Board.Tile C) (size : Fintype.card T + 2 = 4*n) :
    IsBookRamsey (n-1) n (4*n-1) := by
  classical
  exact (erase a size).exact_value

theorem of_marked {H : Index T → Index T → ℤ} (a : Marked H)
    (size : Fintype.card T + 2 = 4*n) : IsBookRamsey (n-1) n (4*n-1) :=
  of_tile (tile a) size

theorem Cover.exact_products (a : Cover K d) (h : Regular K n)
    (i j : T) (ne : i ≠ j) :
    dot K i j = -1 - d i * d j - (d i + d j) * K i j := by
  classical
  have size := h.size
  have g := gram_exact ((cover_iff_tile h).mp a) (by omega) i j
  rw [products h.valid d i j ne,ite_eq_right ne] at g
  have t (x : T) : put K d x x = d x := by simp [put,h.diag]
  rw [t,t] at g
  linarith

theorem Cover.loose (a : Cover K d) (h : Regular K n) (i j : T) (ne : i ≠ j) :
    dot K i j < 0 ↔ d i = K i j ∧ d j = K i j := by
  rw [a.exact_products h i j ne]
  rcases h.valid.2 i j ne with k|k <;> rcases a.sign i with x|x <;>
    rcases a.sign j with y|y <;> rw [x,y,k] <;> decide

theorem Cover.even_impossible (a : Cover K d) (h : Regular K n) (e : n % 2 = 0) : False := by
  classical
  have := h.size
  exact no_tile_six (by omega) ((cover_iff_tile h).mp a)

theorem Cover.balance (a : Cover K d) (h : Regular K n) (large : 2 ≤ n) :
    ∑ i, d i = 0 := by
  classical
  have := h.size
  have z := trace_zero ((cover_iff_tile h).mp a) (by omega) (by omega)
  simpa [trace,put,h.diag] using z

private theorem norm_row (h : Regular K n) (i : T) :
    dot K i i = (Fintype.card T : ℤ) - 1 := by
  classical
  have s (j : T) : K i j * K i j = 1 - if i=j then 1 else 0 := by
    by_cases z : i = j
    · subst j
      simp [h.diag]
    rcases h.valid.2 i j z with e|e <;> simp [z,e]
  simp [dot,s,sum_sub_distrib]

private theorem dot_sum (h : Regular K n) (i : T) :
    (∑ j, dot K i j) = 1 := by
  unfold dot
  rw [sum_comm]
  have s (k : T) : (∑ j, K i k * K j k) = K i k := by
    rw [← mul_sum]
    have e (j : T) : K j k = K k j := h.valid.1 j k
    conv_lhs => rhs; arg 2; ext j; rw [e]
    rw [show (∑ j, K k j) = 1 from h.rows k,mul_one]
  simp_rw [s]
  exact h.rows i

/-- The loose edges form an (n−1)-regular graph, all of whose components
are monochromatic and coloured by their vertex labels. -/
theorem Cover.loose_count [DecidableEq T] (a : Cover K d) (h : Regular K n) (i : T) :
    (univ.filter fun j => i ≠ j ∧ dot K i j < 0).card + 1 = n := by
  have e (j : T) : dot K i j =
      (if i=j then (Fintype.card T : ℤ) - 1 else 0) -
      (if i ≠ j ∧ dot K i j < 0 then (4 : ℤ) else 0) := by
    by_cases z : i = j
    · subst j
      simp [norm_row h i]
    rw [ite_eq_right z,a.exact_products h i j z]
    rcases h.valid.2 i j z with k|k <;> rcases a.sign i with x|x <;>
      rcases a.sign j with y|y <;> rw [x,y,k] <;> simp [z]
  have su := dot_sum h i
  rw [sum_congr rfl (fun j _ => e j)] at su
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← sum_filter,
    sum_const, nsmul_eq_mul] at su
  have := h.size
  omega

theorem Cover.unique (a : Cover K d) (h : Regular K n) (large : 2 ≤ n)
    {d' : T → ℤ} (b : Cover K d') : d = d' := by
  classical
  funext i
  have pos : 0 < (univ.filter fun j => i ≠ j ∧ dot K i j < 0).card := by
    have := a.loose_count h i
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨_,e,z⟩ := mem_filter.mp hj
  exact ((a.loose h i j e).mp z).1.trans ((b.loose h i j e).mp z).1.symm

end Book.Saturation
