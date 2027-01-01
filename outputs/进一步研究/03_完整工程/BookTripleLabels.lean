import BookRamsey
import BookBip298

/-! ## BipTernary -/

/-!
# Three disjoint weighing arrays of order 27 and weight 9

Equal labels at both ends give a symmetric matrix. In particular the same
construction works for the ordinary and the bipartite Ramsey problem.
-/

namespace Book.BipPackets.Ternary
open Finset WalshShift

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

abbrev Pos := Fin 3 × Fin 3 × Fin 3
def idx (x : Pos) : ℕ := 9*x.1.val + 3*x.2.1.val + x.2.2.val
def pos (z : ℕ) : Pos := (Fin.ofNat 3 (z/9), Fin.ofNat 3 (z/3), Fin.ofNat 3 z)
def channel (x : Pos) : Fin 3 := Fin.ofNat 3 ((0x11649aa6421900 >>> (2*idx x)) % 4)
def sg (x : Pos) : ℤ := if Nat.testBit 0x109206b (idx x) then -1 else 1
def mate (x y : Pos) : Pos := pos ((0x5f006801700000a80c00001503400000000000018000000000012a00400052873d4009034005c0000160680000100600000c034006800300000480600000901a00000000000002209ba700300003c0060000001609600000240000040680000160d0000000e000000000000000002920c8000c812a000007000004228b02c0001e0014000001805480a800000000202e00000b05c0000000001c0014007c2c08000070013000000000002000282206440f0001600260000000000098016045c080100000a0014000000000008002209b18003c0005800880000016032c1700340000000680000300300000000005800401ce2c00000008002c0000009009503400680000540000000c0080000001800005000000000000010020003213d00300000a0000000000004000000064141000004c00600ae2c00c00000001e00000002800000600000000000ce400000141002403480b801a00000c01a00000005c0000000001e003c108cd004000060000000000480ba80c0018000030058000048000000001c000004000000000004a81900000100201800002400000000000100060000e05240a0000050000000000032200c0001c000012000009000000000000a801800038420 >>> (5*(27*idx x+idx y))) % 32)

theorem signs (x : Pos) : Sign (sg x) := by unfold sg Sign; split <;> simp
theorem regular : Regular channel 9 := by unfold Regular; decide +kernel
theorem paired : Paired channel channel sg mate := by unfold Paired; decide +kernel

variable {d : ℕ} [NeZero d]
private def line (x : Fin d × Pos) := (x.1, channel x.2)
private def move (x y : Fin d × Pos) := (x.1, mate x.2 y.2)

private theorem side {X : Type} [Fintype X] {v : Fin d × Fin 3 → X → ℤ}
    (h : Design.Frame v) : Rect line line (fun x => sg x.2) move v := by
  refine ⟨fun x => signs _, h.sign, h.balanced, h.ortho, ?_, ?_⟩
  · intro x y ne
    have e (z : Fin d) :
        (∑ a : Pos, v (z,channel a) x * v (z,channel a) y) =
        (9 : ℤ) * ∑ k, v (z,k) x * v (z,k) y :=
      count regular (fun k => v (z,k) x * v (z,k) y)
    have eq : (∑ a : Fin d × Pos, v (line a) x * v (line a) y) =
        (9 : ℤ) * ∑ k, v k x * v k y := by
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
      exact sum_congr rfl fun z _ => e z
    rw [eq,h.dual x y ne]
    decide
  · rintro ⟨a,x⟩ ⟨b,y⟩ ne eq
    obtain ⟨rfl,t⟩ := Prod.mk.inj eq
    obtain ⟨f,g,_,u,l⟩ := paired x y (fun z => ne (by rw [z])) t
    have ht : channel x = channel y := t
    simp only [move,line,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,sub_self,
      zero_add,f,g,ht,u,l,and_self]

theorem hadamard {X : Type} [Fintype X] {H : X → X → ℤ} (h : Design.Hadamard H)
    (d : ℕ) [NeZero d] (u : ℕ) (hc : Fintype.card X = 3*d+1) (hu : 3*d+1=4*u) :
    KLift.Witness (9*(3*d)*u) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let e : Fin d × Fin 3 ≃ ↥((univ : Finset X).erase p) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
      card_erase_of_mem (mem_univ p),card_univ]
    omega)
  have b := Design.frame h p
  have v : Design.Frame (fun i => Design.normalize H p (e i)) := by
    refine ⟨fun i => b.sign (e i), fun i => b.balanced (e i),
      fun i j ne => b.ortho (e i) (e j) (fun t => ne (e.injective t)),?_⟩
    intro x y ne
    rw [Equiv.sum_comp e (fun t => Design.normalize H p t x * Design.normalize H p t y)]
    exact b.dual x y ne
  have a := side v
  refine ⟨(Fin d × Pos) × X, inferInstance, _,?_,⟨⟨?_,a.full⟩,a.rows,a.nonpos⟩⟩
  · have c : Fintype.card Pos = 27 := by simp [Pos]
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,c,hc,hu]
    ring
  · intro i j
    unfold Rect.mat
    rw [add_comm i.1, mul_comm (Design.normalize _ _ _ j.2)]

theorem paley_second (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hr : p^e%12 = 1) :
    KLift.Witness (9*(2*p^e+1)*((p^e+1)/2)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  have h := KCross.twice_had (Board.border_ok
    (paley_conference (F := GaloisField p e) (by rw [card]; omega)) Fintype.card_pos)
  let d := (2*p^e+1)/3
  have ed : 2*p^e+1 = 3*d := by unfold d; omega
  let _ : NeZero d := ⟨by omega⟩
  rw [ed]
  apply hadamard ⟨h.sign,h.orth⟩ d
  · rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_option,card]
    omega
  · omega

theorem joint (k : ℕ) :
    let q := 61^(110*k+1)
    let n := 9*(2*q+1)*((q+1)/2)+1
    k < n ∧ Even n ∧ KTwo.IsRamsey n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) := by
  let q := 61^(110*k+1)
  let u := (q+1)/2
  let m := 9*(2*q+1)*u
  have hq : q%1452 = 61 := by
    unfold q
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (61^110),
      show 61^110%1452=1 by decide,one_pow]
    decide
  have hu : q+1 = 2*u := by unfold u; omega
  have hlt : k < q := lt_of_le_of_lt (by omega : k ≤ 110*k+1)
    (Nat.lt_pow_self (by decide : 1 < (61 : ℕ)))
  have b : 9*(2*q+1) ≤ m := Nat.le_mul_of_pos_right _ (by omega : 0 < u)
  have w : KLift.Witness m := paley_second 61 (110*k+1) (by decide) (by omega)
    (by change q%12=1; omega)
  have r : (4*m+1)%121 = 55 := by
    have eq : 4*m+1 = 18*(2*q+1)*(q+1)+1 := by unfold m; rw [hu]; ring
    obtain ⟨a,ha⟩ : ∃ a : ℕ, q=121*a+61 := ⟨q/121,by omega⟩
    rw [eq,ha,show 18*(2*(121*a+61)+1)*(121*a+61+1)+1 =
      121*(4356*a^2+4446*a+1134)+55 by ring]
    omega
  change k < m+1 ∧ Even (m+1) ∧ KTwo.IsRamsey (m+1) (4*(m+1)-3) ∧
    Bip.IsRamsey (m+1) (4*(m+1)-3)
  rw [show 4*(m+1)-3 = 4*m+1 by omega]
  refine ⟨by omega,?_,w.nonsquare (by omega) ?_,w.bip (by omega)⟩
  · unfold m
    rw [Nat.even_iff,Nat.add_mod,Nat.mul_mod (9*(2*q+1)),Nat.mul_mod 9 (2*q+1),
      show (2*q+1)%2=1 by omega,show u%2=1 by omega]
  · exact KTwo.not_two_squares (p := 11) (by decide) (by decide) (by omega)
      (by change ¬121∣4*m+1; omega)

theorem value_34318 : KTwo.IsRamsey 34318 137269 ∧ Bip.IsRamsey 34318 137269 :=
  (joint 0).2.2

end Book.BipPackets.Ternary

/-! ## BipLayerBound -/

/-!
# A necessary asymmetry in balanced two-layer certificates

Take two balanced words on C₂ × G as in Book.Bip.Pair. If |G| is odd,
the directed cross correlation at each displacement is 2 modulo 4.
Small sums of two squares then force cross-layer shifts with complete
cancellation and opposite signs in the two directions.
-/
namespace Book.Bip.LayerBound
open Finset

variable {G : Type} [Fintype G] [AddCommGroup G]

structure Admissible (A B : Fin 2 × G → ℤ) : Prop where
  signA : ∀ x, Sign (A x)
  signB : ∀ x, Sign (B x)
  sumA : ∑ x, A x = 0
  sumB : ∑ x, B x = 0
  bound : ∀ x, x ≠ 0 → Double.corr A B x ≤ 0

def half (A : Fin 2 × G → ℤ) (i : Fin 2) := ∑ x, A (i,x)
def cross (A : Fin 2 × G → ℤ) (d : G) := ∑ x, A (0,x) * A (1,x+d)
def direct (A B : Fin 2 × G → ℤ) (d : G) := cross A d + cross B d
def energy (A B : Fin 2 × G → ℤ) := half A 0 ^ 2 + half B 0 ^ 2
def zeros (A B : Fin 2 × G → ℤ) := univ.filter fun d : G => Double.corr A B (1,d) = 0
def Reflects (A : Fin 2 × G → ℤ) := ∃ u : G, ∀ i x, A (i,x) = A (i,u-x)

private theorem shift_sum {I : Type} [Fintype I] [AddCommGroup I] (f : I → ℤ) (x : I) :
    ∑ d, f (x+d) = ∑ d, f d := Equiv.sum_comp (Equiv.addLeft x) f

omit [AddCommGroup G] in
private theorem halves (A : Fin 2 × G → ℤ) (s : ∑ x, A x = 0) :
    half A 0 + half A 1 = 0 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two] at s
  exact s

private theorem cross_sum (A : Fin 2 × G → ℤ) (s : ∑ x, A x = 0) :
    ∑ d, cross A d = -(half A 0 ^ 2) := by
  have r := halves A s
  have eq : ∑ d, cross A d = half A 0 * half A 1 := by
    unfold cross half
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro z _
    rw [← mul_sum,shift_sum (fun x => A (1,x))]
  rw [eq,show half A 1 = -half A 0 by omega]
  ring

private theorem cross_rev (A : Fin 2 × G → ℤ) (d : G) :
    ∑ x, A (1,x) * A (0,x+d) = cross A (-d) := by
  unfold cross
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
  apply sum_congr rfl
  intro x _
  change A (1,x) * A (0,x+d) = A (0,x+d) * A (1,x+d+ -d)
  rw [add_neg_cancel_right,mul_comm]

theorem decomposition (A B : Fin 2 × G → ℤ) (d : G) :
    Double.corr A B (1,d) = direct A B d + direct A B (-d) := by
  rw [Double.corr,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Prod.mk_add_mk,zero_add,
    show (1:Fin 2)+1=0 by decide,sum_add_distrib,cross_rev]
  unfold direct cross
  ring

private theorem total_zero {I : Type} [Fintype I] [AddCommGroup I]
    (A B : I → ℤ) (s : ∑ x, A x = 0) (t : ∑ x, B x = 0) :
    ∑ d, Double.corr A B d = 0 := by
  unfold Double.corr
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [sum_add_distrib,← mul_sum,← mul_sum,shift_sum A,shift_sum B,s,t]
  ring

private theorem odd_square (x : ℤ) (hx : x%2=1) : x^2%8=1 := by
  obtain ⟨p,h|h⟩ : ∃ p : ℤ, x=4*p+1 ∨ x=4*p+3 := ⟨x/4,by omega⟩
  · rw [h,show (4*p+1)^2=8*(2*p^2+p)+1 by ring]
    omega
  · rw [h,show (4*p+3)^2=8*(2*p^2+3*p+1)+1 by ring]
    omega

omit [AddCommGroup G] in
private theorem half_odd (A : Fin 2 × G → ℤ) (s : ∀ x, Sign (A x))
    (odd : Fintype.card G % 2 = 1) : half A 0 % 2 = 1 := by
  have v : 2 ∣ ∑ x : G, (A (0,x) - 1) := by
    apply dvd_sum
    intro x _
    rcases s (0,x) with e|e <;> rw [e] <;> decide
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at v
  unfold half
  omega

private theorem cross_mod (A : Fin 2 × G → ℤ) (s : ∀ x, Sign (A x))
    (b : ∑ x, A x = 0) (d : G) :
    4 ∣ cross A d + (Fintype.card G : ℤ) := by
  have r := halves A b
  unfold half at r
  have v : 4 ∣ ∑ x : G, (A (0,x) * A (1,x+d) + A (0,x) + A (1,x+d) + 1) := by
    apply dvd_sum
    intro x _
    rcases s (0,x) with e|e <;> rcases s (1,x+d) with f|f <;> rw [e,f] <;> decide

  have v' : (∑ x : G, A (1,x+d)) = ∑ x : G, A (1,x) :=
    Equiv.sum_comp (Equiv.addRight d) (fun x => A (1,x))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,v',sum_const,card_univ,nsmul_eq_mul,mul_one] at v
  unfold cross
  omega

variable {A B : Fin 2 × G → ℤ}

theorem Admissible.cross_total (h : Admissible A B) :
    ∑ d : G, Double.corr A B (1,d) = -2 * energy A B := by
  have e : ∑ d, direct A B (-d) = ∑ d, direct A B d := Equiv.sum_comp (Equiv.neg G) (direct A B)
  simp only [decomposition,sum_add_distrib,e]
  unfold direct energy
  rw [sum_add_distrib,cross_sum A h.sumA,cross_sum B h.sumB]
  ring

theorem Admissible.upper (h : Admissible A B) :
    energy A B ≤ 2 * (Fintype.card G : ℤ) := by
  classical
  have t := total_zero A B h.sumA h.sumB
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,h.cross_total] at t
  have e : Double.corr A B 0 = 4 * (Fintype.card G : ℤ) := by
    have each (z : Fin 2 × G) : A z * A (z+0) + B z * B (z+0) = 2 := by
      rw [add_zero]
      rcases h.signA z with x|x <;> rcases h.signB z with y|y <;> rw [x,y] <;> decide
    simp only [Double.corr,each,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
      Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have w : (∑ d ∈ (univ : Finset G).erase 0, Double.corr A B (0,d)) ≤ 0 := by
    apply sum_nonpos
    intro d hd
    exact h.bound _ (fun eq => (mem_erase.mp hd).1 (congrArg Prod.snd eq))
  rw [← sum_erase_add _ _ (mem_univ (0:G))] at t
  change Double.corr A B (0,0) = _ at e
  omega

theorem Admissible.direct_mod (h : Admissible A B) (odd : Fintype.card G%2=1) (d : G) :
    direct A B d % 4 = 2 := by
  have a := cross_mod A h.signA h.sumA d
  have b := cross_mod B h.signB h.sumB d
  unfold direct
  omega

theorem Admissible.congruence (h : Admissible A B) (odd : Fintype.card G%2=1) :
    energy A B % 8 = 2 := by
  have a := odd_square _ (half_odd A h.signA odd)
  have b := odd_square _ (half_odd B h.signB odd)
  unfold energy
  omega

theorem Admissible.gap (h : Admissible A B) (odd : Fintype.card G%2=1) :
    2 * (Fintype.card G : ℤ) - energy A B ≤ 2 * (zeros A B).card := by
  have w : (∑ d : G, Double.corr A B (1,d)) ≤
      ∑ d : G, ((if Double.corr A B (1,d) = 0 then (4:ℤ) else 0) - 4) := by
    apply sum_le_sum
    intro d _
    have a := h.direct_mod odd d
    have b := h.direct_mod odd (-d)
    have c := h.bound (1,d) (fun e => one_ne_zero (congrArg Prod.fst e))
    rw [decomposition] at c ⊢
    split <;> omega
  rw [h.cross_total,sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul] at w
  unfold zeros
  omega

theorem Admissible.opposite (h : Admissible A B) (odd : Fintype.card G%2=1)
    {d : G} (hd : d ∈ zeros A B) :
    (2 ≤ direct A B d ∧ direct A B (-d) ≤ -2) ∨
    (direct A B d ≤ -2 ∧ 2 ≤ direct A B (-d)) := by
  have a := h.direct_mod odd d
  have b := (mem_filter.mp hd).2
  rw [decomposition] at b
  omega

theorem Reflects.even {F : Fin 2 × G → ℤ} (r : Reflects F) (d : G) :
    cross F d = cross F (-d) := by
  obtain ⟨u,p⟩ := r
  unfold cross
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subLeft u)]
  apply sum_congr rfl
  intro x _
  change F (0,x) * F (1,x+d) = F (0,u-x) * F (1,u-x+ -d)
  rw [p 0 x,p 1 (x+d),show u-(x+d)=u-x+ -d by abel]

theorem Admissible.no_zeros (h : Admissible A B) (odd : Fintype.card G%2=1)
    (a : Reflects A) (b : Reflects B) : (zeros A B).card = 0 := by
  by_contra e
  obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  have f := h.opposite odd hd
  unfold direct at f
  rw [a.even d,b.even d] at f
  omega

omit [AddCommGroup G] in
private theorem squares {k : ℕ} (e : energy A B = k) : ∃ x y : ℕ, k=x^2+y^2 := by
  refine ⟨(half A 0).natAbs,(half B 0).natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simpa [energy,sq_abs] using e.symm

theorem Admissible.square_obstruction (h : Admissible A B) (odd : Fintype.card G%2=1)
    (a : Reflects A) (b : Reflects B) :
    ∃ x y : ℕ, 2*Fintype.card G=x^2+y^2 := by
  have w := h.gap odd
  rw [h.no_zeros odd a b] at w
  have r := h.upper
  apply squares (A := A) (B := B)
  omega

theorem Admissible.at_238 (h : Admissible A B) (size : Fintype.card G=237) :
    4 ≤ (zeros A B).card ∧ ¬ (Reflects A ∧ Reflects B) := by
  have odd : Fintype.card G%2=1 := by omega
  have u := h.upper
  have l := h.gap odd
  have m := h.congruence odd
  have ex : energy A B ≠ 474 := by
    intro e
    exact KTwo.not_two_squares (d:=474) (p:=3) (by decide) (by decide) (by decide)
      (by decide) (squares (A := A) (B := B) e)
  have v : 4 ≤ (zeros A B).card := by omega
  refine ⟨v,fun r => ?_⟩
  rw [h.no_zeros odd r.1 r.2] at v
  omega

theorem Admissible.at_302 (h : Admissible A B) (size : Fintype.card G=301) :
    8 ≤ (zeros A B).card ∧ ¬ (Reflects A ∧ Reflects B) := by
  have odd : Fintype.card G%2=1 := by omega
  have u := h.upper
  have l := h.gap odd
  have m := h.congruence odd
  have ex : energy A B ≠ 602 := by
    intro e
    exact KTwo.not_two_squares (d:=602) (p:=7) (by decide) (by decide) (by decide)
      (by decide) (squares (A := A) (B := B) e)
  have ex' : energy A B ≠ 594 := by
    intro e
    exact KTwo.not_two_squares (d:=594) (p:=11) (by decide) (by decide) (by decide)
      (by decide) (squares (A := A) (B := B) e)
  have v : 8 ≤ (zeros A B).card := by omega
  refine ⟨v,fun r => ?_⟩
  rw [h.no_zeros odd r.1 r.2] at v
  omega

end Book.Bip.LayerBound
