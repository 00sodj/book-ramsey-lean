import BookRamsey
import BookConferenceEdits

/-! ## EvenEditShort -/

/-!
# Second-moment control when the red side is at least half the old graph

An arbitrary edit may contribute to the error at many old vertices
only through its two endpoints. The upper bound on one negative
contribution improves by two units since a blue edge has to change.
-/
namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ} {M U h s e G : ℤ}

private theorem scalar_short (h e G w m d g : ℤ)
    (wm : w*m = (-h-1)*m) (lo : h-1 ≤ w) (hi : w+2*(m-d) ≤ 1-h)
    (mark : m^2 = m) (mp : 0 ≤ m) (dp : 0 ≤ d) (dc : d ≤ e-2)
    (gp : 0 ≤ g) (gc : g ≤ G) :
    (g+2*(m-d))^2 + 2*w*(g+2*(m-d)) ≤
      (G+2*(1-h))*g + 4*(-h)*m + 4*(e-1-h)*d := by
  have g2 := mul_le_mul_of_nonneg_right gc gp
  have d2 := mul_le_mul_of_nonneg_right dc dp
  have wg := mul_le_mul_of_nonneg_right hi gp
  have wd := mul_le_mul_of_nonneg_right lo dp
  have md := mul_nonneg mp dp
  linarith

theorem Budget.short (b : Budget C c n M U h s e G) (half : h ≤ 0) (large : 4 ≤ e) :
    s^2 + 2*h*(h+1)*s ≤ (G+2*(1-h))*G + 4*(-h)*U + 4*(e-1-h)*e := by
  let B := redSide c
  let w := floorAt B h
  let m := mark (quiet C c)
  let d := debt C c
  let g := slack C c h
  let f := excess C B h
  have local_bound (i : X) (_ : i ∈ univ) :
      (f i)^2 + 2*w i*f i ≤
        (G+2*(1-h))*g i + 4*(-h)*m i + 4*(e-1-h)*d i := by
    have form : f i = g i + 2*(m i - d i) := by
      unfold g slack d debt m f B
      ring
    have mm : (m i)^2 = m i := by unfold m mark; split <;> decide
    have pos : 0 ≤ m i := by unfold m mark; split <;> decide
    have wm : w i*m i = (-h-1)*m i := by
      by_cases k : i ∈ B
      · simp only [w,floorAt,k,↓reduceIte]
      · unfold B at k
        simp only [m,mark,quiet,mem_filter,k,false_and,↓reduceIte,mul_zero]
    have lo : h-1 ≤ w i := by unfold w floorAt; split <;> omega
    have hi : w i + 2*(m i - d i) ≤ 1-h := by
      have gx := gains_nonneg (C:=C) (c:=c) i
      have lx := losses_nonneg (C:=C) (c:=c) i
      unfold w floorAt B m d debt spare
      split <;> omega
    rw [form]
    exact scalar_short _ _ _ _ _ _ _ wm lo hi mm pos (parts i).2.1 (b.debt_cap large i)
      (b.gpos i) (b.gcap i)
  have sum := sum_le_sum local_bound
  simp only [sum_add_distrib,← mul_sum] at sum
  have eq := b.total_energy
  rw [sum_add_distrib] at eq
  have mx : ∑ i, m i ≤ U := by rw [show m = mark (quiet C c) by rfl,sum_mark]; exact b.upper
  have bb : 0 ≤ G := b.gmax
  have up₁ := mul_le_mul_of_nonneg_left b.gsum (show 0 ≤ G+2*(1-h) by omega)
  have up₂ := mul_le_mul_of_nonneg_left mx (show 0 ≤ 4*(-h) by omega)
  have up₃ := mul_le_mul_of_nonneg_left b.debt_total (show 0 ≤ 4*(e-1-h) by omega)
  rw [← eq]
  exact sum.trans (add_le_add (add_le_add up₁ up₂) up₃)

end Book.EvenEdits

/-! ## EvenEditAction -/

/-!
# The action of the old conference matrix on the excess vector

For f = C 1_B − h 1 + (2h+1) 1_B and s = ∑ f, the vector
Cf − (2h+1)f equals s on B and −s elsewhere. Its diagonal
coordinate is absent from the sum for Cf, sharpening the bound
on the size of a single coordinate.
-/
namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ} {M U h s e G : ℤ}

omit [DecidableEq X] in
theorem abs_row (hc : Conference C) (f : X → ℤ) (i : X) :
    |∑ j, C i j * f j| + |f i| ≤ ∑ j, |f j| := by
  classical
  have a (j : X) : |C i j * f j| = |f j| - if i=j then |f i| else 0 := by
    by_cases z : i=j
    · subst j
      simp [hc.diag]
    rcases hc.valid.2 i j z with w|w <;> simp [w,z]
  have t : |∑ j, C i j * f j| ≤ ∑ j, |C i j * f j| := abs_sum_le_sum_abs _ _
  simp only [a,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte] at t
  exact (le_sub_iff_add_le.mp t)

theorem transport (hc : Conference C) (B : Finset X)
    (card : (Fintype.card X:ℤ) = 2*B.card+2*h+1)
    (hs : s = B.card*(2*h+1) - Fintype.card X*h) (i : X) :
    (∑ j, C i j * excess C B h j) =
      (2*h+1)*excess C B h i + if i ∈ B then s else -s := by
  have one (j : X) : C i j * excess C B h j =
      C i j * slice C B j - C i j * h + if j ∈ B then (2*h+1)*C i j else 0 := by
    unfold excess floorAt
    split <;> ring
  have bal : ∑ j, C i j = 0 := hc.balanced i
  simp only [one,sum_add_distrib,sum_sub_distrib,action hc,← sum_mul,bal,zero_mul,sub_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  rw [← show slice C B i = ∑ j ∈ B, C i j by rfl]
  unfold excess floorAt
  rw [hs,card]
  split <;> ring

namespace Budget
variable (b : Budget C c n M U h s e G)
include b

theorem abs_mass : ∑ i, |excess C (redSide c) h i| ≤ s + 4*e := by
  have loc (i : X) (_ : i ∈ univ) :
      |excess C (redSide c) h i| ≤ excess C (redSide c) h i + 4*debt C c i := by
    have ng := (parts (C:=C) (c:=c) i).2.1
    have ok := b.gpos i
    have m : 0 ≤ mark (quiet C c) i := by unfold mark; split <;> decide
    unfold debt at *
    unfold slack at ok
    rw [abs_le]
    constructor <;> omega
  have w := sum_le_sum loc
  rw [sum_add_distrib,← mul_sum,mass _ _ _ b.avoid.conf,← b.hs] at w
  have := b.debt_total
  omega

theorem abs_cap (pos : 0 ≤ h) (i : X) :
    |excess C (redSide c) h i| ≤ (s+4*e+|s|)/(2*h+2) := by
  have card : (Fintype.card X:ℤ) = 2*(redSide c).card+2*h+1 := by
    have := b.avoid.size
    have d := b.hh
    unfold height at d
    omega
  have z := (abs_row b.avoid.conf (excess C (redSide c) h) i).trans b.abs_mass
  rw [transport b.avoid.conf _ card b.hs] at z
  rw [Int.le_ediv_iff_mul_le (by omega : 0 < 2*h+2)]
  have d : -( |s| ) ≤ (if i ∈ redSide c then s else -s) ∧
      (if i ∈ redSide c then s else -s) ≤ |s| := by
    split <;> constructor <;> linarith [le_abs_self s,neg_le_abs s]
  by_cases u : 0 ≤ excess C (redSide c) h i
  · rw [abs_of_nonneg u] at z ⊢
    have k := (le_abs_self _).trans (le_sub_iff_add_le.mpr z)
    linarith
  · rw [abs_of_neg (not_le.mp u)] at z ⊢
    have k := (neg_le_abs _).trans (le_sub_iff_add_le.mpr z)
    linarith

theorem long (pos : 0 ≤ h) :
    s^2 + 2*h*(h+1)*s ≤ ((s+4*e+|s|)/(2*h+2))*(s+4*e) +
      2*h*s + 4*(2*h+1)*(M-2-(redSide c).card) := by
  let B := redSide c
  let L := (s+4*e+|s|)/(2*h+2)
  let f := excess C B h
  have lp : 0 ≤ L := by
    have z : 0 ≤ s+4*e := (sum_nonneg (fun i _ => abs_nonneg _)).trans b.abs_mass
    exact Int.ediv_nonneg (add_nonneg z (abs_nonneg _)) (by omega)
  have one (i : X) (_ : i ∈ univ) : (f i)^2 ≤ L*|f i| := by
    have z := mul_le_mul_of_nonneg_right (b.abs_cap pos i) (abs_nonneg (excess C (redSide c) h i))
    rw [← sq, sq_abs] at z
    exact z
  have sqs := sum_le_sum one
  rw [← mul_sum] at sqs
  have sq_le : ∑ i, (f i)^2 ≤ L*(s+4*e) :=
    sqs.trans (mul_le_mul_of_nonneg_left b.abs_mass lp)
  have two (i : X) : 2 * floorAt B h i * f i =
      2*h*f i - if i ∈ B then 2*(2*h+1)*f i else 0 := by
    unfold floorAt
    split <;> ring
  have total : ∑ i, f i = s := (mass C B h b.avoid.conf).trans b.hs.symm
  have cross : ∑ i, 2 * floorAt B h i * f i =
      2*h*s - 2*(2*h+1)*∑ i ∈ B, f i := by
    simp only [two,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,total]
  have bx : 2*(2*h+1)*(2*(B.card:ℤ)-2*(M-2)) ≤ 2*(2*h+1)*∑ i ∈ B, f i :=
    mul_le_mul_of_nonneg_left b.in_red (by omega)
  have q : ∑ i, ((f i)^2 + 2 * floorAt B h i * f i) = s^2 + 2*h*(h+1)*s := b.total_energy
  rw [sum_add_distrib,cross] at q
  change s^2 + 2*h*(h+1)*s ≤ L*(s+4*e)+2*h*s+4*(2*h+1)*(M-2-B.card)
  linarith

end Budget
end Book.EvenEdits

/-! ## EvenEditTest -/

/-!
# A one-dimensional integer test for a lower bound on old edges changed

Once the value of h is fixed, the first two moments, the action
of C and the cut discrepancy give four numerical obstructions.
The test may use any upper bound M on directed changes.
-/
namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ} {M U h s e G : ℤ}

theorem Budget.cut (b : Budget C c n M U h s e G)
    (sa : ((redSide c).card:ℤ) < Fintype.card X) (sb : 0 < ((redSide c).card:ℤ))
    (pos : 0 ≤ (redSide c).card*(h+1)-s-2*e) :
    Fintype.card X * ((redSide c).card*(h+1)-s-2*e)^2 ≤
      (((Fintype.card X:ℤ)-(redSide c).card)*(redSide c).card)^2 := by
  let B := redSide c
  let f := excess C B h
  let d := debt C c
  have z (i : X) : 0 ≤ f i + 2*d i := by
    have k := b.gpos i
    have m : 0 ≤ mark (quiet C c) i := by unfold mark; split <;> decide
    unfold f B d debt
    unfold slack at k
    omega
  have sub : ∑ i ∈ B, (f i + 2*d i) ≤ ∑ i, (f i + 2*d i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => z i
  simp only [sum_add_distrib,← mul_sum] at sub
  have df : 0 ≤ ∑ i ∈ B, d i := sum_nonneg fun i _ => (parts i).2.1
  have ds : ∑ i, d i ≤ e := b.debt_total
  have sf : ∑ i, f i = s := (mass C B h b.avoid.conf).trans b.hs.symm
  have a (i : X) (hi : i ∈ B) : f i = slice C B i + (h+1) := by
    simp only [f,excess,floorAt,hi,↓reduceIte]
    ring
  rw [sum_congr rfl a,sum_add_distrib,sum_const,nsmul_eq_mul] at sub
  have t : B.card*(h+1)-s-2*e ≤ -(∑ i ∈ B, slice C B i) := by omega
  have u := mul_self_le_mul_self pos t
  rw [neg_mul_neg,← sq,← sq] at u
  have v := mul_le_mul_of_nonneg_left u (show (0:ℤ) ≤ Fintype.card X by omega)
  exact v.trans (cut_sq b.avoid.conf B _ _ rfl rfl (sub_pos.mpr sa) sb)

def blocked (n M U h : ℤ) : Prop :=
  let q := 4*n - 3
  let b := 2*n - 2 - h
  let s := b*(2*h+1) - q*h
  let e := M - b + U
  let G := s + 2*(M-b)
  let target := s^2 + 2*h*(h+1)*s
  G < 0 ∨
    (h ≤ 0 ∧ 4 ≤ e ∧ (G+2*(1-h))*G + 4*(-h)*U + 4*(e-1-h)*e < target) ∨
    (0 ≤ h ∧ ((s+4*e+|s|)/(2*h+2))*(s+4*e) + 2*h*s +
       4*(2*h+1)*(M-2-b) < target) ∨
    (b < q ∧ 0 < b ∧ 0 ≤ b*(h+1)-s-2*e ∧
       ((q-b)*b)^2 < q * (b*(h+1)-s-2*e)^2)

instance (n M U h : ℤ) : Decidable (blocked n M U h) := by unfold blocked; infer_instance

theorem Budget.clear (b : Budget C c n M U h s e G) : ¬ blocked n M U h := by
  have q : 4*(n:ℤ)-3 = Fintype.card X := by have := b.avoid.size; omega
  have t : 2*(n:ℤ)-2-h = (redSide c).card := by rw [b.hh,height]; ring
  unfold blocked
  simp only [q,t,← b.hs,← b.he,← b.hg]
  rintro (k | ⟨lo,hu,k⟩ | ⟨lo,k⟩ | ⟨sa,sb,pos,k⟩)
  · exact k.not_ge b.gmax
  · exact k.not_ge (b.short lo hu)
  · exact k.not_ge (b.long lo)
  · exact k.not_ge (b.cut sa sb pos)

def test (n p U r : ℕ) : Prop :=
  n%4=0 ∧ 4*(n:ℤ)-3 < ((U:ℤ)+1)^2 ∧
  2*(p:ℤ)-2 - (n-1:ℤ) < ((r:ℤ)+1)^2 ∧
  ∀ k : Fin (2*r+1), blocked n (2*(p:ℤ)-2) U ((k.val:ℤ)-r)

instance (n p U r : ℕ) : Decidable (test n p U r) := by unfold test; infer_instance

theorem edit_lower (a : Avoid C c n) {p u r : ℕ} (pass : test n p u r) :
    (p:ℤ) ≤ edits C c := by
  by_contra! bad
  obtain ⟨mult,top,rad,checker⟩ := pass
  let M := 2*(p:ℤ)-2
  let h := height c n
  have cost : 2*edits C c ≤ M := by unfold M; omega
  have quiet_bound : ((quiet C c).card:ℤ) ≤ u := by
    have q := a.quiet_bound
    have z := a.size
    by_contra! t
    have w := mul_self_le_mul_self (show (0:ℤ) ≤ u+1 by omega)
      (show (u:ℤ)+1 ≤ (quiet C c).card by omega)
    rw [← sq,← sq] at w
    omega
  have small : h^2 < ((r:ℤ)+1)^2 := by
    have v := a.basic
    unfold h
    omega
  have rr : -(r:ℤ) ≤ h ∧ h ≤ r := by
    constructor
    · by_contra! t
      have w := mul_self_le_mul_self (show (0:ℤ) ≤ r+1 by omega)
        (show (r:ℤ)+1 ≤ -h by omega)
      rw [neg_mul_neg,← sq,← sq] at w
      omega
    · by_contra! t
      have w := mul_self_le_mul_self (show (0:ℤ) ≤ r+1 by omega)
        (show (r:ℤ)+1 ≤ h by omega)
      rw [← sq,← sq] at w
      omega
  let k : Fin (2*r+1) := ⟨(h+r).toNat,by omega⟩
  have eq : (k.val:ℤ) - r = h := by simp only [k]; omega
  have g := checker k
  rw [eq] at g
  let s := (redSide c).card*(2*h+1) - Fintype.card X*h
  let e := M - (redSide c).card + u
  let G := s + 2*(M - (redSide c).card)
  have b : Budget C c n M u h s e G :=
    ⟨a,cost,quiet_bound,a.loss_exists mult,rfl,rfl,rfl,rfl⟩
  exact b.clear g

end Book.EvenEdits

/-! ## EvenEdit -/

/-!
# Quantitative bounds on one-point extensions

The old graph is an arbitrary conference graph, and old edges of
either colour may change. For the fourteen page counts below, every
extension avoiding both books changes at least n−1 unordered old
edges. When the final graph is regular, n+1 changes are necessary
for every positive multiple of four.
-/
namespace Book.EvenEdits
open Finset EvenConference
variable {X : Type} [Fintype X] {C : X → X → ℤ}
    {c : Option X → Option X → Bool} {n : ℕ}

theorem Avoid.regular [DecidableEq X] (a : Avoid C c n) (m : n%4 = 0)
    (r : ∀ x, row (signed c) x = 1) :
    (n:ℤ) + 1 ≤ edits C c := by
  have off (i : X) : signed c (some i) none = signed c none (some i) := by
    simp [signed,a.symm (some i) none]
  have first : ∑ i, signed c none (some i) = 1 := by
    have v := r none
    rwa [row,Fintype.sum_option,show signed c none none = 0 by simp [signed],zero_add] at v
  have each (i : X) : signed c none (some i) + 2*gains C c i - 2*losses C c i = 1 := by
    have bal : ∑ j, C i j = 0 := a.conf.balanced i
    have v := r (some i)
    rw [row,Fintype.sum_option,off] at v
    simp only [a.signed_old,sum_sub_distrib,sum_add_distrib,← mul_sum,bal] at v
    unfold gains losses
    omega
  have z := sum_congr (s₁:=univ) rfl (fun i _ => each i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,first,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at z
  have := a.size
  have := a.total
  have := a.loss_exists m
  omega

section Tests
variable [DecidableEq X]
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem lower_48 (a : Avoid C c 48) : 47 ≤ edits C c :=
  edit_lower (p:=47) (u:=13) (r:=6) a (by decide +kernel)

theorem lower_52 (a : Avoid C c 52) : 51 ≤ edits C c :=
  edit_lower (p:=51) (u:=14) (r:=7) a (by decide +kernel)

theorem lower_60 (a : Avoid C c 60) : 59 ≤ edits C c :=
  edit_lower (p:=59) (u:=15) (r:=7) a (by decide +kernel)

theorem lower_64 (a : Avoid C c 64) : 63 ≤ edits C c :=
  edit_lower (p:=63) (u:=15) (r:=7) a (by decide +kernel)

theorem lower_68 (a : Avoid C c 68) : 67 ≤ edits C c :=
  edit_lower (p:=67) (u:=16) (r:=8) a (by decide +kernel)

theorem lower_76 (a : Avoid C c 76) : 75 ≤ edits C c :=
  edit_lower (p:=75) (u:=17) (r:=8) a (by decide +kernel)

theorem lower_80 (a : Avoid C c 80) : 79 ≤ edits C c :=
  edit_lower (p:=79) (u:=17) (r:=8) a (by decide +kernel)

theorem lower_84 (a : Avoid C c 84) : 83 ≤ edits C c :=
  edit_lower (p:=83) (u:=18) (r:=9) a (by decide +kernel)

theorem lower_96 (a : Avoid C c 96) : 95 ≤ edits C c :=
  edit_lower (p:=95) (u:=19) (r:=9) a (by decide +kernel)

theorem lower_100 (a : Avoid C c 100) : 99 ≤ edits C c :=
  edit_lower (p:=99) (u:=19) (r:=9) a (by decide +kernel)

theorem lower_104 (a : Avoid C c 104) : 103 ≤ edits C c :=
  edit_lower (p:=103) (u:=20) (r:=10) a (by decide +kernel)

theorem lower_116 (a : Avoid C c 116) : 115 ≤ edits C c :=
  edit_lower (p:=115) (u:=21) (r:=10) a (by decide +kernel)

theorem lower_120 (a : Avoid C c 120) : 119 ≤ edits C c :=
  edit_lower (p:=119) (u:=21) (r:=10) a (by decide +kernel)

theorem lower_144 (a : Avoid C c 144) : 143 ≤ edits C c :=
  edit_lower (p:=143) (u:=23) (r:=11) a (by decide +kernel)

end Tests

section Paley
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
local instance : Fact (Nat.Prime 269) := ⟨by decide⟩
local instance : Fact (Nat.Prime 317) := ⟨by decide⟩

theorem at_68 {c : Option (ZMod 269) → Option (ZMod 269) → Bool}
    (sym : ∀ x y, c x y = c y x) (few : edits paley c < 67) :
    Contains c false 67 ∨ Contains c true 68 := by
  by_contra! bad
  exact few.not_ge (lower_68 ⟨paley_conference (by rw [ZMod.card]),
    by rw [ZMod.card],sym,bad.1,bad.2⟩)

theorem at_80 {c : Option (ZMod 317) → Option (ZMod 317) → Bool}
    (sym : ∀ x y, c x y = c y x) (few : edits paley c < 79) :
    Contains c false 79 ∨ Contains c true 80 := by
  by_contra! bad
  exact few.not_ge (lower_80 ⟨paley_conference (by rw [ZMod.card]),
    by rw [ZMod.card],sym,bad.1,bad.2⟩)

end Paley
end Book.EvenEdits
