import BookRamsey
import BookPolarity

/-! ## EvenCutTrace -/

/-!
# The cubic trace removes the square-order exception

After identifying the parts along the matching, average the two
internal sign matrices. The result D has integral entries, trace zero
and row sum two. It satisfies DB + BD = -4 I with the relabelled core B.
Taking a cubic trace yields (q+1) tr(D³) = 8q. Its even left factor
tr(D³) makes this impossible once q ≥ 4.
-/
namespace Book.EvenPolarity
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

section MatrixProof
open Matrix

private theorem cubic (D G : Matrix X X ℤ) (z : D.trace = 0)
    (h : D*G + G*D = (-4 : ℤ) • (1 : Matrix X X ℤ)) :
    ((G*G)*(D*(D*D))).trace = 0 := by
  have comm : G*(D*D) = D*D*G := by
    have eq : (D*G+G*D)*D = D*(D*G+G*D) := by
      rw [h,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
    rw [add_mul,mul_add,Matrix.mul_assoc D G D,Matrix.mul_assoc G D D,
      ← Matrix.mul_assoc D D G,add_comm (D*D*G)] at eq
    exact add_left_cancel eq
  have p : (G*(D*D)).trace = 0 := by
    have eq := congrArg (fun A : Matrix X X ℤ => (A*D).trace) h
    simp only [add_mul,Matrix.smul_mul,one_mul,trace_add,trace_smul,
      smul_eq_mul,z,mul_zero] at eq
    have u : (D*G*D).trace = (G*(D*D)).trace := by
      rw [Matrix.mul_assoc,trace_mul_comm D,Matrix.mul_assoc]
    rw [u,Matrix.mul_assoc G D D] at eq
    omega
  have eq := congrArg (fun A : Matrix X X ℤ => (G*(A*(D*D))).trace) h
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,trace_add,
    trace_smul,smul_eq_mul,p,mul_zero] at eq
  have u : (G*(D*G*(D*D))).trace = (G*G*(D*(D*D))).trace := by
    rw [Matrix.mul_assoc D G,comm,← Matrix.mul_assoc D,← Matrix.mul_assoc,
      trace_mul_comm _ G,← Matrix.mul_assoc]
  rw [u,Matrix.mul_assoc G D,← Matrix.mul_assoc G G] at eq
  omega

omit [DecidableEq X] in
private theorem even_cubic (D : Matrix X X ℤ)
    (sym : ∀ i j, D i j = D j i) (zero : ∀ i, D i i = 0) :
    ∃ z : ℤ, (D*(D*D)).trace = 2*z := by
  let f (i j : X) := D i j * (D*D) j i
  have sym2 (i j : X) : (D*D) i j = (D*D) j i := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [sym i k,sym k j,mul_comm]
  let e := Fintype.equivFin X
  let g (i j : X) := if e i < e j then f i j else 0
  have step (i j : X) : f i j = g i j + g j i := by
    rcases lt_trichotomy (e i) (e j) with l|m|r
    · simp [g,l,not_lt.mpr l.le]
    · have := e.injective m
      subst j
      simp [g,f,zero]
    · simp [g,r,not_lt.mpr r.le,f,sym i j,sym2 j i]
  refine ⟨∑ i, ∑ j, g i j,?_⟩
  change (∑ i, (D*(D*D)) i i) = _
  have a (i : X) : (D*(D*D)) i i = ∑ j, f i j := Matrix.mul_apply
  simp_rw [a,step,sum_add_distrib]
  rw [sum_comm (f := fun i j => g j i),two_mul]

set_option maxHeartbeats 500000 in
theorem cubic_obstruction (D G : Matrix X X ℤ) (size : 4 ≤ Fintype.card X)
    (sym : ∀ i j, D i j = D j i) (zero : ∀ i, D i i = 0)
    (rows : ∀ i, (∑ j, D i j) = 2)
    (sq : G*G = ((Fintype.card X:ℤ)+1) • (1 : Matrix X X ℤ) -
      Matrix.of fun _ _ => (1:ℤ))
    (anti : D*G + G*D = (-4 : ℤ) • (1 : Matrix X X ℤ)) : False := by
  let J : Matrix X X ℤ := Matrix.of fun _ _ => 1
  have z : D.trace = 0 := by simp [Matrix.trace,Matrix.diag,zero]
  have DJ : D*J = (2:ℤ) • J := by
    ext i j
    simp [Matrix.mul_apply,J,rows]
  have Jt : J.trace = Fintype.card X := by simp [Matrix.trace,Matrix.diag,J]
  have d3 : ((D*(D*D))*J).trace = 8*(Fintype.card X:ℤ) := by
    simp only [Matrix.mul_assoc,DJ,Matrix.mul_smul,trace_smul,smul_eq_mul,Jt]
    ring
  obtain ⟨t,ht⟩ := even_cubic D sym zero
  change G*G = ((Fintype.card X:ℤ)+1) • (1 : Matrix X X ℤ) - J at sq
  have eq := cubic D G z anti
  rw [trace_mul_comm,sq,mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    smul_eq_mul,d3,ht] at eq
  have k : ((Fintype.card X:ℤ)+1)*(4-t) = 4 := by linarith
  have h : 4 ≤ (Fintype.card X:ℤ) := by omega
  rcases (show t ≤ 3 ∨ 4 ≤ t by omega) with e|e <;> nlinarith

end MatrixProof

variable {P Q B : X → X → ℤ} {a c : ℤ}

/- No signed internal layers can satisfy the matching equation with a
Hadamard design once q ≥ 4. -/
set_option maxHeartbeats 600000 in
theorem impossible_matching (size : 4 ≤ Fintype.card X)
    (p : Level P a) (b : Core B) (r : Level Q c)
    (pSign : ∀ i j, i ≠ j → Sign (P i j))
    (qSign : ∀ i j, i ≠ j → Sign (Q i j))
    (ac : a+c = 4)
    (ok : ∀ i j, gap P B Q 0 i j = 0 ∨ gap P B Q 0 i j ≤ -4) : False := by
  obtain ⟨e,he⟩ := matching p b r ac ok
  have sy := (polarity p b r ac e he).1
  let R (i j : X) := Q (e i) (e j)
  let D : Matrix X X ℤ := Matrix.of fun i j => (P i j + R i j) / 2
  let G : Matrix X X ℤ := Matrix.of fun i j => B i (e j)
  have rs (i j : X) : R i j = R j i := r.symm _ _
  have ds (i j : X) : D i j = D j i := by
    simp only [D, Matrix.of_apply, p.symm i j,rs i j]
  have dg (i : X) : D i i = 0 := by simp [D,R,p.zero,r.zero]
  have twice (i j : X) : 2 * D i j = P i j + R i j := by
    by_cases t : i=j
    · subst j
      simp [dg,p.zero,R,r.zero]
    have u : Sign (R i j) := qSign _ _ (e.injective.ne t)
    simp only [D,Matrix.of_apply]
    rcases pSign i j t with k|k <;> rcases u with w|w <;> rw [k,w] <;> decide
  have rows (i : X) : (∑ j, D i j) = 2 := by
    have z : (∑ j, R i j) = c := (e.sum_comp (Q (e i))).trans (r.rows _)
    have w := sum_congr (rfl : (univ : Finset X) = univ) fun j _ => twice i j
    rw [← mul_sum,sum_add_distrib,p.rows,z] at w
    omega
  have gs (i j : X) : G i j = G j i := sy i j
  have edge (i j : X) :
      (∑ k, P i k * G k j) + (∑ k, R j k * G i k) =
         if i=j then -4 else 0 := by
    have eq := he i (e j)
    simp only [gap,zero_mul,add_zero,Equiv.apply_eq_iff_eq] at eq
    simp only [eq_comm (a := i) (b := j)]
    rw [← eq]
    congr 1
    exact e.sum_comp (fun k => Q (e j) k * B i k)
  apply cubic_obstruction D G size ds dg rows
  · ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply,smul_eq_mul]
    simp_rw [gs _ j]
    by_cases v : i=j
    · subst j
      have s (k : X) : G i k * G i k = 1 := by
        have t : Sign (G i k) := b.sign _ _
        rcases t with z|z <;> rw [z] <;> decide
      simp [s]
    have t : (∑ k, G i k * G j k) = -1 :=
      (e.sum_comp (fun k => B i k * B j k)).trans (b.gram i j v)
    simp [v,t]
  · ext i j
    have eq :
        2 * ((D*G + G*D) i j) =
          ((∑ k, P i k * G k j) + ∑ k, R j k * G i k) +
          ((∑ k, P j k * G k i) + ∑ k, R i k * G j k) := by
      simp only [Matrix.add_apply,Matrix.mul_apply,mul_add,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [ds k j,gs k i,gs k j]
      linear_combination G j k * twice i k + G i k * twice j k
    rw [edge,edge] at eq
    simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    by_cases h : i=j
    · subst j; simp at eq ⊢; omega
    · simp [h,Ne.symm h] at eq ⊢; omega

variable {K : Bool × X → Bool × X → ℤ} {n : ℕ}

private theorem no_bounds_aux (h : Layers K a c) (size : Fintype.card X + 1 = 2*n)
    (large : 3 ≤ n) (control : 7 ≤ n ∨ a+c=4) (free : Bounds K n) : False := by
  let P (i j : X) := K (false,i) (false,j)
  let Q (i j : X) := K (true,i) (true,j)
  let B (i j : X) := K (false,i) (true,j)
  have p : Level P a := ⟨fun i j => h.valid.1 _ _,fun i => h.diag _,h.left⟩
  have r : Level Q c := ⟨fun i j => h.valid.1 _ _,fun i => h.diag _,h.right⟩
  have b : Core B := ⟨fun i j => h.valid.2 _ _ (by simp),h.external,h.design⟩
  have left (i : X) : row K (false,i) = a-1 := by
    unfold row
    rw [Fintype.sum_prod_type,Fintype.sum_bool,h.external,h.left]; omega
  have right (j : X) : row K (true,j) = c-1 := by
    have v (i : X) : K (true,j) (false,i) = rev B j i := h.valid.1 _ _
    unfold row
    rw [Fintype.sum_prod_type,Fintype.sum_bool,h.right]
    simp_rw [v,b.flip.rows]
    omega
  have ok (i j : X) : gap P B Q (a+c-4) i j = 0 ∨ gap P B Q (a+c-4) i j ≤ -4 := by
    have g : gap P B Q (a+c-4) i j = dot K (false,i) (true,j) +
        (a+c-4)*K (false,i) (true,j) := by
      unfold dot
      rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm (∑ z, K (false,i) (true,z) * _)]
      unfold gap
      congr 2
      · exact sum_congr rfl fun z _ => by rw [h.valid.1 (true,j) (false,z)]
      · exact sum_congr rfl fun z _ => mul_comm _ _
    have ne : (false,i) ≠ (true,j) := by simp
    have t := four_pages h.valid ne (rfl : K (false,i) (true,j) = _)
    have u := free i j
    rw [Fintype.card_prod,Fintype.card_bool,left,right,h.diag,h.diag] at t
    rw [g]
    rcases h.valid.2 _ _ ne with v|v <;> rw [v] at t u ⊢ <;> norm_num at t u ⊢ <;> omega
  have ac : a+c=4 := by
    rcases control with h7|w
    · exact force_sum (by omega) p b r fun i j => by have := ok i j; omega
    · exact w
  rw [ac,show (4:ℤ)-4=0 by decide] at ok
  exact impossible_matching (by omega) p b r
    (fun i j ne => h.valid.2 _ _ (by simp [ne]))
    (fun i j ne => h.valid.2 _ _ (by simp [ne])) ac ok

/-- Without any restriction on the square class of 2n, a cross spine
already exceeds the page bound. -/
theorem Layers.no_bounds (h : Layers K a c) (size : Fintype.card X + 1 = 2*n)
    (large : 7 ≤ n) : ¬ Bounds K n :=
  no_bounds_aux h size (by omega) (Or.inl large)

omit [DecidableEq X] in
private theorem core_order {b : ℤ} (size : 2 ≤ Fintype.card X)
    (sg : ∀ i j, Sign (B i j)) (sb : Sign b) (rows : ∀ i, ∑ j, B i j = b)
    (gr : ∀ i j, i ≠ j → dot B i j = -1) : Fintype.card X % 4 = 3 := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp size
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  have p (z : X) : (4:ℤ) ∣ (1 + B x z + B y z + B x z * B y z) := by
    rcases sg x z with u|u <;> rcases sg y z with v|v <;> rw [u,v] <;> decide
  have e := dvd_sum (s := univ) (fun z _ => p z)
  have q := gr x y ne
  unfold dot at q
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,rows,q] at e
  rcases sb with r|r <;> omega

omit [DecidableEq X] in
private theorem low_dot (h : Valid K) (size : Fintype.card X + 1 = 2*n)
    (i : Bool) (x y : X) (low : agreeing K i x y < n) :
    (∑ z, K (i,x) (!i,z) * K (i,y) (!i,z)) ≤ -1 := by
  have s (v z : X) := h.2 (i,v) (!i,z) (by cases i <;> simp)
  have e (z : X) : K (i,x) (!i,z) * K (i,y) (!i,z) =
      2 * (if K (i,x) (!i,z) = K (i,y) (!i,z) then 1 else 0) - 1 := by
    rcases s x z with a|a <;> rcases s y z with b|b <;> rw [a,b] <;> decide
  have f : (∑ z, K (i,x) (!i,z) * K (i,y) (!i,z)) =
      2 * (agreeing K i x y : ℤ) - Fintype.card X := by
    simp_rw [e,sum_sub_distrib,← mul_sum]
    simp [agreeing]
  omega

omit [DecidableEq X] in
/-- Every equal split in every regular witness at n ≥ 3 has a pair of
vertices in one part giving equal colours to at least n vertices opposite. -/
theorem every_regular_cut (h : Saturation.Regular K n) (large : 3 ≤ n) :
    ∃ i x y, x ≠ y ∧ n ≤ agreeing K i x y := by
  classical
  by_contra! bad
  have size : Fintype.card X + 1 = 2*n := by
    have t := h.size
    rw [Fintype.card_prod,Fintype.card_bool] at t
    omega
  let B (i j : X) := K (false,i) (true,j)
  have gr (x y : X) (ne : x ≠ y) : dot B x y ≤ -1 :=
    low_dot h.valid size false x y (bad false x y ne)
  have gc (x y : X) (ne : x ≠ y) : dot (rev B) x y ≤ -1 := by
    have z (t v : X) : K (true,v) (false,t) = B t v := h.valid.1 _ _
    have k := low_dot h.valid size true x y (bad true x y ne)
    simp only [Bool.not_true,z] at k
    exact k
  have sg (x y : X) : Sign (B x y) := h.valid.2 _ _ (by simp)
  obtain ⟨b,sb,cr,_,gg⟩ := cut_balanced (by omega) sg gr gc
  have ev := core_order (by omega) sg sb cr gg
  apply no_bounds_aux (cut_layers h (by omega) bad) size large (Or.inr (by decide))
  intro i j
  have ne : (false,i) ≠ (true,j) := by simp
  have u := h.page_equation _ _ ne
  have v := h.off _ _ ne
  split <;> split at u <;> omega

end Book.EvenPolarity
