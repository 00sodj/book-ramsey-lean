import BookRamsey

/-! ## DesignLift -/

namespace Book.KLift
open Finset

variable {X : Type} [Fintype X] {K : X → X → ℤ} {q : ℕ}

theorem from_cut (h : Conference K) (size : Fintype.card X = 4*q+1) :
    Witness q := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  exact ⟨↥(univ.erase p), inferInstance, _, by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ,size]
    omega, Bip.cut_balanced h p⟩

theorem from_upper (hq : 3 ≤ q) (h : KTwo.IsRamsey (q+1) (4*q+2)) : Witness q := by
  rw [show 4*q+2=4*(q+1)-2 by omega] at h
  obtain ⟨A,a⟩ := (KTwo.conference_iff (q+1) (by omega)).mp h
  exact from_cut a (by rw [Fintype.card_fin]; omega)

theorem from_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (size : p^e = 4*q+1) :
    Witness q := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,hF,A,c,a⟩ := has_conference_of_prime_power p e he (by omega)
  exact from_cut a (c.trans size)

theorem from_design (h : Design.Hadamard K) (pos : 0 < Fintype.card X)
    (size : (Fintype.card X-1)*Fintype.card X = 4*q) : Witness q := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp pos
  have f := Design.frame h p
  refine ⟨↥(univ.erase p) × X,inferInstance,_,?_,
    ⟨⟨(Design.valid f).1,?_⟩,Design.rows f,Design.nonpos f⟩⟩
  · rw [Fintype.card_prod,Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ,size]
  · intro i j
    by_cases ij : i=j
    · subst j
      exact Or.inl (Design.diag f _)
    exact (Design.valid f).2 _ _ ij

theorem design_prime (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hr : p^e % 4 = 3) (size : p^e*(p^e+1) = 4*q) : Witness q := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  apply from_design (Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hr))
  · rw [Fintype.card_option]
    omega
  · rwa [Fintype.card_option,card,Nat.add_sub_cancel]

theorem thirtythree : Witness 33 :=
  design_prime 11 1 (by decide) (by decide) (by decide) (by decide)

theorem five : Witness 5 := ⟨Fin 20,inferInstance,_,rfl,BipSix.checked⟩

end Book.KLift

/-! ## PSField -/

/-!
# A finite-field model for the parameters of Pavčević and Spence

The target sign design has v = 2q²+2q+1 and distinct row products 1.
The fixed part has 2q+1 indices. The rest is indexed by two copies of
the affine plane. Two quadratic equations, taken together, always
have two solutions counting the equations separately.
-/

namespace Book.PS
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev chi (x : F) : ℤ := quadraticChar F x

def eps (F : Type) [Field F] [Fintype F] [DecidableEq F] := chi (-1 : F)

theorem eps_sign : Sign (eps F) := (quadraticChar_dichotomy
  (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))).symm

theorem sig_sq {a : ℤ} (h : Sign a) : a*a = 1 := by
  rcases h with rfl|rfl <;> decide

theorem chi_neg (x : F) : chi (-x) = eps F * chi x := by
  unfold eps chi
  rw [← map_mul,neg_one_mul]

def delta (x : F) : ℤ := if x = 0 then 1 else 0

omit [Fintype F] in
theorem delta_neg (x : F) : delta (-x) = delta x := by simp [delta]

theorem sum_delta : (∑ x : F, delta x) = 1 := by simp [delta]

theorem sum_chi (hc : ringChar F ≠ 2) : (∑ x : F, chi x) = 0 :=
  quadraticChar_sum_zero hc

omit [Fintype F] [DecidableEq F] in
theorem two_ne (hc : ringChar F ≠ 2) : (2:F) ≠ 0 := by
  intro eq
  have h : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using eq)
  rcases (Nat.dvd_prime Nat.prime_two).mp h with a|a
  · have t := (ringChar.spec F 1).mpr (show ringChar F ∣ 1 from a ▸ dvd_refl _)
    simp at t
  exact hc a

/-- A simultaneous choice of three nonzero denominators. -/
structure Params (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  s : F
  hc : ringChar F ≠ 2
  mid : s ≠ 0
  left : s-1 ≠ 0
  right : s+1 ≠ 0
  pair : chi (s-1) = -chi (s+1)

theorem params (hc : ringChar F ≠ 2) (big : 5 ≤ Fintype.card F) :
    Nonempty (Params F) := by
  have ne : (1:F) ≠ -1 := by
    intro e
    exact two_ne hc (by rw [← one_add_one_eq_two]; exact (congrArg (· + (1:F)) e).trans (neg_add_cancel _))
  have sm : (∑ z : F, chi (z-1) * chi (z+1)) = -1 := by
    rw [← paley_dot hc 1 (-1) ne, dot]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.neg F)]
    simp only [paley, Equiv.neg_apply, sub_neg_eq_add, chi]
    apply sum_congr rfl
    intro z _
    rw [show -1+z=z-1 by ring,add_comm 1 z,mul_comm]
  by_contra h
  have bound (z : F) :
      1 - (if z=1 then 1 else 0) - (if z = -1 then 1 else 0) -
        (if z=0 then 2 else 0) ≤ chi (z-1) * chi (z+1) := by
    by_cases z1 : z=1
    · subst z
      simp [chi,ne]
    by_cases zn : z = -1
    · subst z
      simp [chi,Ne.symm ne]
    have l := sub_ne_zero.mpr z1
    have r := mt eq_neg_of_add_eq_zero_left zn
    have ll : Sign (chi (z-1)) := (quadraticChar_dichotomy l).symm
    have rr : Sign (chi (z+1)) := (quadraticChar_dichotomy r).symm
    by_cases z0 : z=0
    · rcases ll with a|a <;> rcases rr with b|b <;> rw [a,b] <;> split_ifs <;> omega
    have m : chi (z-1) ≠ -chi (z+1) := fun e => h ⟨⟨z,hc,z0,l,r,e⟩⟩
    rcases ll with a|a <;> rcases rr with b|b <;> rw [a,b] at m ⊢ <;> split_ifs <;> omega
  have q := sum_le_sum (s := univ) (fun z _ => bound z)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,↓reduceIte,sm] at q
  omega

def shift (t x i y : F) := i + (x+y)^2/t

omit [DecidableEq F] in
theorem affine (hc : ringChar F ≠ 2) {t x z : F} (ht : t ≠ 0) (hx : x ≠ z)
    (i j : F) (g : F → ℤ) :
    (∑ y, g (shift t x i y - shift t z j y)) = ∑ y, g y := by
  have m : 2*(x-z)/t ≠ 0 := div_ne_zero (mul_ne_zero (two_ne hc)
    (sub_ne_zero.mpr hx)) ht
  let e := (Equiv.mulLeft₀ _ m).trans (Equiv.addLeft (i-j+(x^2-z^2)/t))
  rw [← e.sum_comp g]
  apply sum_congr rfl
  intro y _
  congr 1
  change i+(x+y)^2/t-(j+(z+y)^2/t) = i-j+(x^2-z^2)/t+2*(x-z)/t*y
  ring

theorem square_count (hc : ringChar F ≠ 2) (a : F) :
    (∑ x : F, if x^2 = a then (1:ℤ) else 0) = chi a+1 := by
  have e : (univ.filter fun x : F => x^2=a) = {x : F | x^2 = a}.toFinset := by
    ext x
    simp
  rw [← sum_filter, e, sum_const,nsmul_eq_mul,mul_one]
  exact quadraticChar_card_sqrts hc a

set_option maxHeartbeats 500000 in
theorem cross_count (hc : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) (ht' : t+1 ≠ 0)
    (x z i j : F) :
    (∑ y, delta (shift t x i y - shift (t+1) z j y)) =
      chi t * chi (t+1) * chi (j-i+(x-z)^2) + 1 := by
  let d := (t * (t+1)) * (j-i+(x-z)^2)
  let e := Equiv.addLeft ((t+1)*x-t*z)
  unfold chi
  rw [← map_mul,← map_mul,← square_count hc]
  conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro y _
  change (if shift t x i y - shift (t+1) z j y = 0 then (1:ℤ) else 0) =
    if ((t+1)*x-t*z+y)^2=d then 1 else 0
  have h : t*(t+1)*(shift t x i y - shift (t+1) z j y) = ((t+1)*x-t*z+y)^2-d := by
    unfold shift d
    field_simp
    ring
  have eq : ((t+1)*x-t*z+y)^2=d ↔ shift t x i y - shift (t+1) z j y = 0 := by
    rw [← sub_eq_zero,← h,mul_eq_zero,or_iff_right (mul_ne_zero ht ht')]
  simp only [eq]

end
end Book.PS

/-! ## PSPlane -/

/-! The quadratic arrays on two copies of the plane. -/

namespace Book.PS
open Finset
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def D (x y : F) := chi (x+y)

theorem D_sym (x y : F) : D x y = D y x := by rw [D,D,add_comm]

theorem Dsum (hc : ringChar F ≠ 2) (x : F) :
    ∑ y, D x y = 0 := (Equiv.sum_comp (Equiv.addLeft x) chi).trans (sum_chi hc)

theorem Ddot (hc : ringChar F ≠ 2) (x z : F) :
    ∑ y, D x y * D z y = (Fintype.card F:ℤ) * delta (x-z) - 1 := by
  by_cases e : x=z
  · subst z
    have f (y : F) : D x y * D x y = 1 - (if y = -x then 1 else 0) := by
      by_cases a : y = -x
      · simp [D,chi,a]
      rw [ite_eq_right a,sub_zero]
      exact sig_sq (quadraticChar_dichotomy
        (show x+y ≠ 0 by exact mt eq_neg_of_add_eq_zero_right a)).symm
    simp [f,sum_sub_distrib,delta]
  rw [delta,ite_eq_right (sub_ne_zero.mpr e),mul_zero,zero_sub]
  have b := paley_dot hc x z e
  unfold dot at b
  rw [← Equiv.sum_comp (Equiv.neg F)] at b
  simpa only [D,chi,paley, Equiv.neg_apply,sub_neg_eq_add] using b

def entry (u : ℤ) (t y : F) := u * D t y + if y = -t then 1 else 0

theorem entry_sym (u : ℤ) (t y : F) : entry u t y = u*chi (t+y) + delta (t+y) := by
  simp [entry,D,delta,add_eq_zero_iff_eq_neg']

theorem entry_sign {u : ℤ} (hu : Sign u) (t y : F) : Sign (entry u t y) := by
  rw [entry_sym]
  by_cases e : t+y=0
  · simp [e,chi,delta,Sign]
  rw [delta,ite_eq_right e,add_zero]
  rcases hu with rfl|rfl <;> rcases quadraticChar_dichotomy e with h|h <;>
    simp [Sign,chi,h]

theorem entry_sum (hc : ringChar F ≠ 2) (u : ℤ) (t : F) :
    (∑ y, entry u t y) = 1 := by
  simp [entry,sum_add_distrib,← mul_sum,Dsum hc]

theorem entry_dot (hc : ringChar F ≠ 2) (u v : ℤ) (x z : F) :
    (∑ y, entry u x y * entry v z y) =
      u*v*((Fintype.card F:ℤ)*delta (x-z)-1) +
      (u+v*eps F)*chi (x-z) + delta (x-z) := by
  have f (y : F) : entry u x y * entry v z y =
      u*v*(D x y*D z y) + (if y = -z then u*D x y else 0) +
      (if y = -x then v*D z y else 0) +
      (if y = -x then delta (x-z) else 0) := by
    by_cases h : y = -x
    · subst y
      by_cases hz : x=z <;> simp [entry,delta,sub_eq_zero,hz] <;> ring
    simp only [entry,ite_eq_right h,add_zero]
    split <;> ring
  simp only [f,sum_add_distrib,← mul_sum,Ddot hc,sum_ite_eq', mem_univ,↓reduceIte]
  rw [D,D,← sub_eq_add_neg,← sub_eq_add_neg,show z-x= -(x-z) by abel,chi_neg]
  ring

def sg (a : Bool) : ℤ := if a then -1 else 1

def wt (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : Bool) : ℤ :=
  if a = b then 1 else -eps F

def den (s : F) (a b : Bool) : F :=
  if a then (if b then s+1 else s) else (if b then s else s-1)

theorem wt_sign (a b : Bool) : Sign (wt F a b) := by
  have h := eps_sign (F := F)
  unfold wt
  split
  · exact Or.inr rfl
  rcases h with h|h <;> simp [h,Sign]

theorem den_ne (p : Params F) (a b : Bool) : den p.s a b ≠ 0 := by
  cases a <;> cases b
  · exact p.left
  · exact p.mid
  · exact p.mid
  · exact p.right

abbrev Side (F : Type) := Bool × F
abbrev Grid (F : Type) := Side F × F

def W (p : Params F) (u v : Grid F) :=
  entry (wt F u.1.1 v.1.1) (shift (den p.s u.1.1 v.1.1) u.1.2 u.2 v.1.2) v.2

theorem W_sym (p : Params F) (u v : Grid F) : W p u v = W p v u := by
  rcases u with ⟨⟨a,x⟩,i⟩
  rcases v with ⟨⟨b,y⟩,j⟩
  have h : den p.s a b = den p.s b a := by cases a <;> cases b <;> rfl
  have g : wt F a b = wt F b a := by simp [wt,eq_comm]
  unfold W
  simp only [entry_sym,shift,h,g,show y+x=x+y by abel,
    show j+(x+y)^2/den p.s b a+i=i+(x+y)^2/den p.s b a+j by abel]

theorem W_sign (p : Params F) (u v : Grid F) : Sign (W p u v) :=
  entry_sign (wt_sign _ _) _ _

theorem W_sum (p : Params F) (u : Grid F) (v : Side F) :
    (∑ j : F, W p u (v,j)) = 1 := by
  simp only [W,entry_sum p.hc]
 
def halfGram (p : Params F) (u v : Grid F) (b : Bool) :=
  ∑ y : F, ∑ l : F, W p u ((b,y),l) * W p v ((b,y),l)

theorem decompose (p : Params F) (a c b : Bool) (x z i j : F) :
    let d := fun y => shift (den p.s a b) x i y - shift (den p.s c b) z j y
    let e := wt F a b
    let f := wt F c b
    let q : ℤ := Fintype.card F
    halfGram p ((a,x),i) ((c,z),j) b =
      e*f*(q*(∑ y, delta (d y))-q) + (e+f*eps F)*(∑ y, chi (d y)) +
      ∑ y, delta (d y) := by
  simp only [halfGram, W, entry_dot p.hc, sum_add_distrib, ← mul_sum,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem different (p : Params F) (a b : Bool) {x z : F} (h : x ≠ z) (i j : F) :
    halfGram p ((a,x),i) ((a,z),j) b = 1 := by
  rw [decompose]
  have aff := affine p.hc (den_ne p a b) h i j
  simp only [aff delta,aff chi,sum_delta,sum_chi p.hc,mul_one,sub_self,mul_zero,
    zero_add]

theorem same (p : Params F) (a b : Bool) (x : F) {i j : F} (h : i ≠ j) :
    halfGram p ((a,x),i) ((a,x),j) b =
      (Fintype.card F:ℤ)*(-1 + (wt F a b + wt F a b * eps F)*chi (i-j)) := by
  rw [decompose]
  simp only [shift,add_sub_add_right_eq_sub,delta,ite_eq_right (sub_ne_zero.mpr h),
    sum_const,card_univ,nsmul_eq_mul,sig_sq (wt_sign a b)]
  ring

theorem opposite (p : Params F) (b : Bool) (x z i j : F) :
    let t := den p.s false b
    let k := chi t * chi (t+1) * chi (j-i+(x-z)^2) + 1
    let q : ℤ := Fintype.card F
    halfGram p ((false,x),i) ((true,z),j) b = -eps F*(q*k-q)+k := by
  have w : wt F false b * wt F true b = -eps F := by cases b <;> simp [wt]
  have z0 : wt F false b + wt F true b * eps F = 0 := by
    have sq := sig_sq (eps_sign (F := F))
    cases b <;> simp [wt,neg_mul,sq]
  have et : den p.s true b = den p.s false b + 1 := by cases b <;> simp [den]
  have ht := den_ne p true b
  rw [et] at ht
  rw [decompose]
  simp only [w,z0,zero_mul,add_zero,et,cross_count p.hc (den_ne p false b) ht]

private theorem both (p : Params F) (u v : Grid F) :
    dot (W p) u v = halfGram p u v true + halfGram p u v false := by
  simp only [dot,Grid,Side,Fintype.sum_prod_type,Fintype.sum_bool,halfGram]

private theorem cross (p : Params F) (x z i j : F) :
    dot (W p) ((false,x),i) ((true,z),j) = 2 := by
  rw [both, opposite, opposite]
  simp only [den, Bool.false_eq_true,↓reduceIte,sub_add_cancel,p.pair]
  ring

theorem Wdot (p : Params F) (u v : Grid F) (h : u ≠ v) :
    dot (W p) u v = if u.1=v.1 then -2*(Fintype.card F:ℤ) else 2 := by
  rcases u with ⟨⟨a,x⟩,i⟩
  rcases v with ⟨⟨c,z⟩,j⟩
  by_cases ac : a=c
  · subst c
    by_cases xz : x=z
    · subst z
      have ij : i ≠ j := fun g => h (by rw [g])
      rw [ite_eq_left rfl,both,same p a true x ij,same p a false x ij]
      have e := sig_sq (eps_sign (F := F))
      cases a <;> simp [wt,neg_mul,e] <;> ring
    · simp [both,different p _ _ xz,xz]
  · cases a <;> cases c
    · contradiction
    · exact cross p x z i j
    · have t : ∀ u v, dot (W p) u v = dot (W p) v u :=
        fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
      rw [t,cross]
      simp
    · contradiction

end
end Book.PS

/-! ## PSBorder -/

/-! Rows fixed by the field translations and the rectangular sign array. -/
namespace Book.PS
open Finset
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def A (x y : F) := chi (x-y)
def I (x y : F) : ℤ := if x=y then 1 else 0

theorem rowsA (hc : ringChar F ≠ 2) (x : F) : ∑ y, A x y = 0 :=
  (Equiv.sum_comp (Equiv.subLeft x) chi).trans (sum_chi hc)

theorem colsA (hc : ringChar F ≠ 2) (x : F) : ∑ y, A y x = 0 :=
  (Equiv.sum_comp (Equiv.subRight x) chi).trans (sum_chi hc)

theorem gramA (hc : ringChar F ≠ 2) (x z : F) :
    (∑ y, A x y*A z y) = (Fintype.card F:ℤ) * I x z - 1 := by
  have w := Ddot hc x z
  rw [← Equiv.sum_comp (Equiv.neg F)] at w
  simpa only [I,D,A,Equiv.neg_apply,sub_eq_add_neg,delta,add_neg_eq_zero] using w

theorem gramAt (hc : ringChar F ≠ 2) (x z : F) :
    (∑ y, A y x*A y z) = (Fintype.card F:ℤ) * I x z - 1 := by
  rw [← gramA hc]
  apply sum_congr rfl
  intro y _
  unfold A
  rw [show y-x= -(x-y) by abel,show y-z= -(z-y) by abel,chi_neg,chi_neg,
    mul_mul_mul_comm, sig_sq eps_sign,one_mul]

omit [Field F] in
theorem gramI (x z : F) :
    (∑ y, I x y*I z y) = I x z := by simp [I]

abbrev Fixed (F : Type) := Option (Side F)

def kind : Fixed F → Bool
  | none => false
  | some (a,_) => a

def B (u v : Fixed F) : ℤ := if kind u && kind v then -1 else 1

def T : Fixed F → Side F → ℤ
  | none, (b,_) => -sg b
  | some (false,x),(b,y) => A x y + sg b * I x y
  | some (true,x),(b,y) => I x y - sg b * A y x

omit [Field F] [Fintype F] [DecidableEq F] in
theorem Bsign (u v : Fixed F) : Sign (B u v) := by unfold B Sign; split <;> simp
omit [Field F] [Fintype F] [DecidableEq F] in
theorem Bsym (u v : Fixed F) : B u v = B v u := by rw [B,B,Bool.and_comm]

theorem Tsign (u : Fixed F) (v : Side F) : Sign (T u v) := by
  rcases v with ⟨b,y⟩
  rcases u with _|⟨(_|_),x⟩
  · cases b <;> simp [Sign,sg,T]
  · by_cases e : x=y
    · cases b <;> simp [Sign,e,sg,T,A,chi,I]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr e) with h|h <;>
      simp [Sign,T,I,e,A,chi,h]
  · by_cases e : x=y
    · cases b <;> simp [Sign,e,sg,T,A,chi,I]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm e)) with h|h <;>
      cases b <;> simp [Sign,T,I,e,A,chi,h,sg]

theorem Tsum (hc : ringChar F ≠ 2) (u : Fixed F) :
    (∑ x, T u x) = if kind u then 2 else 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rcases u with _|⟨(_|_),x⟩ <;>
    simp [kind,sg,T,sum_add_distrib,
      sum_sub_distrib,rowsA hc,colsA hc,I]

theorem BT (hc : ringChar F ≠ 2) (u : Fixed F) (v : Side F) :
    (∑ z, B u z * T z v) = if kind u then -1 else 1 := by
  rcases v with ⟨b,y⟩
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  unfold B
  generalize kind u = a
  -- The two field sums vanish, leaving just the two diagonal entries.
  cases a <;> cases b <;>
    simp [kind,T,sg,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,rowsA hc,colsA hc,I]

omit [Field F] [DecidableEq F] in
theorem Bdot (u v : Fixed F) :
    dot B u v = if kind u = kind v then 2*(Fintype.card F:ℤ)+1 else 1 := by
  rw [dot,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  unfold B
  generalize kind u = a
  generalize kind v = b
  cases a <;> cases b <;> simp [kind] <;> ring

theorem Tdot (hc : ringChar F ≠ 2) (u v : Fixed F) (h : u ≠ v) :
    (∑ y, T u y * T v y) = if kind u = kind v then -2 else 0 := by
  have a (x z : F) : (∑ y, I x y * A z y) = A z x := by simp [I,ite_mul]
  have b (x z : F) : (∑ y, A x y * I z y) = A x z := by simp [I,mul_ite]
  have c (x z : F) : (∑ y, I x y * A y z) = A x z := by simp [I,ite_mul]
  have d (x z : F) : (∑ y, A y x * I z y) = A z x := by simp [I,mul_ite]
  have s (x : F) : ∑ y, I x y = 1 := by simp [I]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rcases u with _|⟨(_|_),x⟩ <;> rcases v with _|⟨(_|_),z⟩
  · contradiction
  all_goals
    simp only [kind,T,sg,Bool.false_eq_true,↓reduceIte,neg_neg,one_mul,
      mul_one,mul_neg,neg_mul,add_mul,sub_mul,mul_add,mul_sub,sum_add_distrib,
      sum_sub_distrib,sum_neg_distrib,gramA hc,gramAt hc,gramI,a,b,c,d,s,rowsA hc,colsA hc]
  all_goals
    simp at h
    simp [I,h]
  all_goals ring

theorem Tcolumns (hc : ringChar F ≠ 2) (u v : Side F) :
    (∑ j, T j u * T j v) =
      if u = v then 2*(Fintype.card F:ℤ)+1 else -1 := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,z⟩
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  have ii (i j : F) : (∑ y, I y i*I y j) = I i j := by simp [I,eq_comm]
  have l (z x : F) : (∑ y, I y x * A z y) = A z x := by simp [I,ite_mul]
  have m (z x : F) : (∑ y, I y x * A y z) = A x z := by simp [I,ite_mul]
  have r (z x : F) : (∑ y, A z y * I y x) = A z x := by simp [I,mul_ite]
  have t (z x : F) : (∑ y, A y z * I y x) = A x z := by simp [I,mul_ite]
  cases a <;> cases b <;>
    simp only [T,sg,Bool.false_eq_true,↓reduceIte,one_mul,
      add_mul,sub_mul,mul_add,mul_sub,mul_neg,neg_mul,neg_neg,sum_add_distrib,
      sum_sub_distrib,sum_neg_distrib,gramA hc,gramAt hc,ii,l,m,r,t]
  all_goals by_cases h : x=z <;> simp [I,h] <;> ring

end
end Book.PS

/-! ## PSDesign -/

/-!
# A sign mate of order 2q²+2q+1

The symmetric designs with these parameters are due to M. O. Pavčević
and E. Spence, Some new symmetric designs, J. Combin. Des. 7 (1999),
426–430. Here the entries are specified by two translated quadratics.
The finite-field construction and both Gram identities are proved below.
-/

namespace Book.PS
open Finset
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Index (F : Type) := Fixed F ⊕ Grid F

def X (p : Params F) : Index F → Index F → ℤ
  | .inl u,.inl v => B u v
  | .inl u,.inr v => T u v.1
  | .inr u,.inl v => T v u.1
  | .inr u,.inr v => W p u v

theorem symm (p : Params F) (i j : Index F) : X p i j = X p j i := by
  rcases i with a|a <;> rcases j with b|b
  · exact Bsym a b
  · rfl
  · rfl
  exact W_sym p a b

theorem signs (p : Params F) (i j : Index F) : Sign (X p i j) := by
  rcases i with a|a <;> rcases j with b|b
  · exact Bsign a b
  · exact Tsign a b.1
  · exact Tsign b a.1
  exact W_sign p a b

private theorem fixed_dot (p : Params F) (u v : Fixed F) (h : u ≠ v) :
    dot (X p) (.inl u) (.inl v) = 1 := by
  have z : (∑ j : Grid F, T u j.1 * T v j.1) =
      (Fintype.card F:ℤ) * ∑ y, T u y * T v y := by
    rw [Fintype.sum_prod_type,mul_sum]
    simp
  rw [dot,Fintype.sum_sum_type]
  change dot B u v + (∑ j : Grid F, T u j.1 * T v j.1) = 1
  rw [z,Bdot,Tdot p.hc u v h]
  split <;> ring

private theorem mixed_dot (p : Params F) (u : Fixed F) (v : Grid F) :
    dot (X p) (.inl u) (.inr v) = 1 := by
  have z : (∑ j : Grid F, T u j.1 * W p v j) = ∑ y, T u y := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,W_sum,mul_one]
  rw [dot,Fintype.sum_sum_type]
  change (∑ j, B u j*T j v.1) + (∑ j : Grid F, T u j.1 * W p v j) = 1
  rw [z,BT p.hc,Tsum p.hc]
  split <;> decide

private theorem main_dot (p : Params F) (u v : Grid F) (h : u ≠ v) :
    dot (X p) (.inr u) (.inr v) = 1 := by
  rw [dot,Fintype.sum_sum_type]
  change (∑ j, T j u.1*T j v.1) + dot (W p) u v = 1
  rw [Tcolumns p.hc,Wdot p u v h]
  split <;> ring

theorem off (p : Params F) (i j : Index F) (h : i ≠ j) : dot (X p) i j = 1 := by
  rcases i with a|a <;> rcases j with b|b
  · exact fixed_dot p a b (fun e => h (by rw [e]))
  · exact mixed_dot p a b
  · exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (mixed_dot p b a)
  exact main_dot p a b (fun e => h (by rw [e]))

theorem mate (p : Params F) : KPolarity.Mate (X p) := by
  have e : Bip.tr (X p) = X p := funext (fun i => funext (fun j => symm p j i))
  exact ⟨signs p, off p, by rw [e]; exact off p⟩

omit [Field F] [DecidableEq F] in
theorem order : Fintype.card (Index F) = 2*(Fintype.card F)^2 + 2*Fintype.card F + 1 := by
  simp only [Index,Fixed,Side,Grid,Fintype.card_sum,Fintype.card_option,
    Fintype.card_prod,Fintype.card_bool]
  ring

theorem design (r e : ℕ) (hr : r.Prime) (he : e ≠ 0)
    (ho : r^e%2 = 1) (big : 5 ≤ r^e) :
    ∃ (V : Type) (_ : Fintype V) (Y : V → V → ℤ),
      Fintype.card V = 2*(r^e)^2+2*r^e+1 ∧ (∀ i j, Y i j = Y j i) ∧ KPolarity.Mate Y := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let _ := Fintype.ofFinite (GaloisField r e)
  have card : Fintype.card (GaloisField r e) = r^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card r e he]
  have hc : ringChar (GaloisField r e) ≠ 2 := by
    rw [Ne,FiniteField.even_card_iff_char_two,card]
    omega
  obtain ⟨p⟩ := params hc (by omega)
  exact ⟨Index (GaloisField r e),inferInstance,X p,by rw [order,card],symm p,mate p⟩

end
end Book.PS

namespace Book.KLift

theorem ps_conference {I : Type} [Fintype I] {C : I → I → ℤ} (s : Conference C)
    (r e : ℕ) (hr : r.Prime) (he : e ≠ 0) (ho : r^e%2 = 1) (big : 5 ≤ r^e)
    (size : Fintype.card I = 2*(r^e)^2+2*r^e+1) :
    Witness (2*(r^e)^2+2*r^e+1) := by
  obtain ⟨V,iV,Y,card,_,a⟩ := PS.design r e hr he ho big
  exact of_conference_mate s a size card

theorem ps_prime_power (r e p f : ℕ) (hr : r.Prime) (he : e ≠ 0)
    (ho : r^e%2 = 1) (big : 5 ≤ r^e) (hp : p.Prime) (hf : f ≠ 0)
    (size : p^f = 2*(r^e)^2+2*r^e+1) : Witness (p^f) := by
  obtain ⟨V,iV,Y,card,_,a⟩ := PS.design r e hr he ho big
  have mod : p^f%4=1 := by
    rw [size]
    generalize r^e = b at *
    have hs : b^2%2=1 := by rw [Nat.pow_mod,ho]
    omega
  exact paley_mate a p f hp hf mod (card.trans size.symm)

theorem sixtyone : Witness 61 :=
  ps_prime_power 5 1 61 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem oneThirteen : Witness 113 :=
  ps_prime_power 7 1 113 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end Book.KLift

namespace Book.KTwo

theorem lower_62 : ∀ m, m < 245 → ¬ Forces m 62 := KLift.sixtyone.lower

theorem value_114 : IsRamsey 114 453 :=
  KLift.oneThirteen.nonsquare (by decide)
    (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide))

end Book.KTwo

/-! ## Ordinary81 -/

namespace Book

set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

namespace KLift

/-- Balanced symmetric witnesses throughout a finite interval. -/
theorem through_80 (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 80) : Witness m := by
  interval_cases m
  · exact one
  · exact dyadic 1
  · exact skew_prime_power 3 1 (by decide) (by decide) (by decide)
  · exact dyadic 2
  · exact five
  · exact dyadic_prime_power 3 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 7 1 (by decide) (by decide) (by decide)
  · exact dyadic 3
  · exact from_power 37 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 5 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 11 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 3 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 53 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 7 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 61 1 (by decide) (by decide) (by decide)
  · exact dyadic 4
  · exact seventeen
  · exact dyadic_prime_power 3 2 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 19 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 5 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_cut Verma85.checked (by decide)
  · exact dyadic_prime_power 11 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 23 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 3 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 101 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 13 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 3 3 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 7 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_cut Ridge117.conference (by decide)
  · exact (show Witness 15 from from_power 61 1 (by decide) (by decide) (by decide)).pow_two_mul 1
  · exact skew_prime_power 31 1 (by decide) (by decide) (by decide)
  · exact dyadic 5
  · exact thirtythree
  · exact dyadic_prime_power 17 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact thirtyfive
  · exact dyadic_prime_power 3 2 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 149 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 19 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 157 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 5 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact fortyone
  · exact (show Witness 21 from from_cut Verma85.checked (by decide)).pow_two_mul 1
  · exact skew_prime_power 43 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 11 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 181 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 23 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 47 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 3 1 3 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 197 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 5 2 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact fiftyone
  · exact dyadic_prime_power 13 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact fiftythree
  · exact dyadic_prime_power 3 3 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact of_amicable (Amicable.available_paley 3 3 (by decide) (by decide) (by decide)).double
  · exact dyadic_prime_power 7 1 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 229 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 29 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_prime_power 59 1 (by decide) (by decide) (by decide)
  · exact (show Witness 15 from from_power 61 1 (by decide) (by decide) (by decide)).pow_two_mul 2
  · exact sixtyone
  · exact dyadic_prime_power 31 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact skew_next 31 1 (by decide) (by decide) (by decide)
  · exact dyadic 6
  · exact sixtyfive
  · exact (show Witness 33 from thirtythree).pow_two_mul 1
  · exact skew_prime_power 67 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 17 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 277 1 (by decide) (by decide) (by decide)
  · exact (show Witness 35 from thirtyfive).pow_two_mul 1
  · exact skew_prime_power 71 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 3 2 2 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact from_power 293 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 37 1 0 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact seventyfive
  · exact dyadic_prime_power 19 1 1 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)
  · exact seventyseven
  · exact (show Witness 39 from from_power 157 1 (by decide) (by decide) (by decide)).pow_two_mul 1
  · exact skew_prime_power 79 1 (by decide) (by decide) (by decide)
  · exact dyadic_prime_power 5 1 3 (by decide) (by decide) (by rw [Nat.odd_iff]; decide)

end KLift

namespace KTwo

theorem lower_through_81 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 81) :
    ∀ m, m < 4*n-3 → ¬Forces m n := by
  have w := (KLift.through_80 (n-1) (by omega) (by omega)).lower
  rwa [show 4*(n-1)+1 = 4*n-3 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] at w

theorem endpoints_through_81 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 81) :
    IsRamsey n (4*n-3) ∨ IsRamsey n (4*n-2) := by
  by_cases h : 4 ≤ n
  · exact diagonal_alternative n h (lower_through_81 n lo hi)
  interval_cases n
  · exact Or.inr (upper_prime_power 5 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (upper_prime_power 3 2 (by decide) (by decide) (by decide) (by decide))

theorem value_30 : IsRamsey 30 118 := of_conference Ridge117.conference (by decide) (by decide)
theorem value_39 : IsRamsey 39 154 := of_conference Ridge153.conference (by decide) (by decide)
theorem value_47 : IsRamsey 47 186 := of_conference Ridge185.conference (by decide) (by decide)

end KTwo
end Book

/-! ## SquareGraph -/

/-! The standard square construction for conference graphs is useful
at order 225. A skew conference core of order 15 suffices. -/
namespace Book.SquareGraph
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → ℤ}

def mat (D : V → V → ℤ) (x y : V × V) :=
  D x.1 y.1 * D x.2 y.2 + (if x.1=y.1 then 1 else 0) -
    (if x.2=y.2 then 1 else 0)

private theorem product (d : BipSkew.Core D) (x z : V) :
    dot D x z = (if x=z then (Fintype.card V:ℤ) else 0) - 1 := by
  by_cases e : x=z
  · subst z
    have sq (y : V) : D x y * D x y = 1 - (if x=y then 1 else 0) := by
      by_cases h : x=y
      · simp [h,d.diag]
      simpa only [ite_eq_right h,sub_zero] using Amicable.square_sign (d.sign x y h)
    simp [dot,sq,sum_sub_distrib]
  · simpa [e] using d.corr _ _ e

private theorem rows (d : BipSkew.Core D) (x : V × V) :
    row (mat D) x = 0 := by
  have a := d.rows x.2
  unfold row at a
  rw [row,Fintype.sum_prod_type]
  simp only [mat,sum_add_distrib,sum_sub_distrib,← mul_sum,a,mul_zero,
    zero_add,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq,mem_univ,
    ↓reduceIte]
  rw [sum_comm]
  simp

private theorem mixed (d : BipSkew.Core D) (u v : V × V) :
    (∑ w : V × V, D u.1 w.1 * D u.2 w.2 *
      ((if v.1=w.1 then 1 else 0) - (if v.2=w.2 then 1 else 0))) = 0 := by
  rw [Fintype.sum_prod_type]
  have r := d.rows
  unfold row at r
  simp [mul_sub,sum_sub_distrib,mul_ite,← mul_sum,← sum_mul,r]

private theorem dots (d : BipSkew.Core D) (u v : V × V) (h : u ≠ v) :
    dot (mat D) u v = -1 := by
  let p (i j : V × V) := D i.1 j.1 * D i.2 j.2
  let s (i j : V × V) : ℤ := (if i.1=j.1 then 1 else 0) - (if i.2=j.2 then 1 else 0)
  have split (w : V × V) : mat D u w * mat D v w =
      p u w * p v w + p u w * s v w + p v w * s u w + s u w * s v w := by
    unfold p s mat
    ring
  have pp : (∑ w, p u w * p v w) = dot D u.1 v.1 * dot D u.2 v.2 := by
    rw [dot,dot,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  have ss : (∑ w, s u w * s v w) =
      (if u.1=v.1 then (Fintype.card V:ℤ) else 0) +
      (if u.2=v.2 then (Fintype.card V:ℤ) else 0) - 2 := by
    let f (x y : V) : ℤ := if x=y then 1 else 0
    have l (g : V → ℤ) : (∑ w : V × V, g w.1) = (Fintype.card V:ℤ) * ∑ x, g x := by
      rw [Fintype.sum_prod_type,mul_sum]
      simp
    have r (g : V → ℤ) : (∑ w : V × V, g w.2) = (Fintype.card V:ℤ) * ∑ x, g x := by
      rw [Fintype.sum_prod_type]
      simp
    have lr (x y : V) : (∑ w : V × V, f x w.1*f y w.2) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,← sum_mul]
      simp [f]
    have rl (x y : V) : (∑ w : V × V, f x w.2*f y w.1) = 1 := by
      simp_rw [mul_comm (f x _)]
      exact lr y x
    have self (x y : V) : (∑ t, f x t*f y t) = f x y := by simp [f]
    change (∑ w : V × V, (f u.1 w.1-f u.2 w.2)*(f v.1 w.1-f v.2 w.2)) = _
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    rw [l (fun t => f u.1 t*f v.1 t),r (fun t => f u.2 t*f v.2 t),lr,rl,self,self]
    simp [f,mul_ite]
    ring
  have uv : (∑ w, p u w * s v w) = 0 := mixed d u v
  have vu : (∑ w, p v w * s u w) = 0 := mixed d v u
  rw [dot]
  simp only [split,sum_add_distrib,pp,ss,uv,vu,product d]
  by_cases a : u.1=v.1
  · have b : u.2 ≠ v.2 := fun e => h (Prod.ext a e)
    simp [a,b]
  simp [a]

theorem checked (d : BipSkew.Core D) : Conference (mat D) := by
  refine ⟨⟨?_,?_⟩,?_,rows d,dots d⟩
  · intro x y
    rw [mat,mat,d.skew x.1 y.1,d.skew x.2 y.2,neg_mul_neg]
    simp only [eq_comm]
  · intro x y h
    by_cases a : x.1=y.1
    · have b : x.2 ≠ y.2 := fun g => h (Prod.ext a g)
      simp [Sign,mat,a,b,d.diag]
    by_cases b : x.2=y.2
    · simp [Sign,mat,a,b,d.diag]
    simpa [mat,a,b] using Amicable.prod_sign (d.sign _ _ a) (d.sign _ _ b)
  · intro x
    simp [mat,d.diag]

end Book.SquareGraph
namespace Book.KTwo

theorem from_skew_square {s n : ℕ} (a : Amicable.Available (s+1)) (hn : 2 ≤ n)
    (size : s*s=4*n-3) : IsRamsey n (4*n-2) := by
  classical
  obtain ⟨I,iI,H,S,c,h⟩ := a
  have d : BipSkew.Conference S := ⟨h.diag,h.sign,h.skew,h.orth⟩
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  apply of_conference (SquareGraph.checked (BipSkew.core b d)) hn
  rwa [Fintype.card_prod,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ,c,Nat.add_sub_cancel]

theorem value_57 : IsRamsey 57 226 :=
  from_skew_square (s := 15) (Amicable.available_dyadic 4) (by decide) (by decide)

end Book.KTwo

/-! ## Classified81 -/

/-!
# Ordinary Ramsey numbers of K₂,ₙ for n ≤ 81

The lower bound 4n−3 holds in all 80 cases. Apart from seven indices
we can decide between the two endpoints using only the sum of two
squares test. No nonexistence assertion is made for the seven graphs.
-/

namespace Book.KTwo

def undecided81 : List ℕ := [37, 52, 56, 62, 66, 67, 77]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem upper_cases81 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 81)
    (provided : n ∉ undecided81) (pair : ∃ x y : ℕ, 4*n-3=x^2+y^2) :
    IsRamsey n (4*n-2) := by
  interval_cases n
  · exact upper_prime_power 5 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 3 2 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 13 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 17 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 5 2 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 29 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 37 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 41 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_12
  · exact upper_prime_power 7 2 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 53 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 61 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_17
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 73 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 3 4 (by decide) (by decide) (by decide) (by decide)
  · exact value_22
  · exact upper_prime_power 89 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 97 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 101 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 109 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 113 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_30
  · exact upper_prime_power 11 2 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 5 3 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 137 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (provided (by decide))
  · exact upper_prime_power 149 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_39
  · exact upper_prime_power 157 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 13 2 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 173 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 181 1 (by decide) (by decide) (by decide) (by decide)
  · exact value_47
  · exact False.elim (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 193 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 197 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (provided (by decide))
  · exact False.elim (not_two_squares (p := 11) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (provided (by decide))
  · exact value_57
  · exact upper_prime_power 229 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 233 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 241 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (provided (by decide))
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (not_two_squares (p := 11) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 257 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (provided (by decide))
  · exact False.elim (provided (by decide))
  · exact upper_prime_power 269 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 277 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 281 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 17 2 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 293 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 11) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide) pair)
  · exact False.elim (provided (by decide))
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)
  · exact upper_prime_power 313 1 (by decide) (by decide) (by decide) (by decide)
  · exact upper_prime_power 317 1 (by decide) (by decide) (by decide) (by decide)
  · exact False.elim (not_two_squares (p := 3) (by decide) (by decide) (by decide) (by decide) pair)

theorem classified81 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 81) (h : n ∉ undecided81) :
    ((∃ x y : ℕ, 4*n-3=x^2+y^2) ∧ IsRamsey n (4*n-2)) ∨
    ((¬∃ x y : ℕ, 4*n-3=x^2+y^2) ∧ IsRamsey n (4*n-3)) := by
  by_cases a : ∃ x y : ℕ, 4*n-3=x^2+y^2
  · exact Or.inl ⟨a, upper_cases81 n lo hi h a⟩
  have big : 4 ≤ n := by
    by_contra! bad
    interval_cases n
    · exact a ⟨1,2,rfl⟩
    · exact a ⟨0,3,rfl⟩
  exact Or.inr ⟨a,nonsquare_upper n big a,lower_through_81 n lo hi⟩

/-- The first uninterrupted interval has no exceptions. -/
theorem classified36 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 36) :
    ((∃ x y : ℕ, 4*n-3=x^2+y^2) ∧ IsRamsey n (4*n-2)) ∨
    ((¬∃ x y : ℕ, 4*n-3=x^2+y^2) ∧ IsRamsey n (4*n-3)) :=
  classified81 n lo (by omega) (by simp [undecided81]; omega)

theorem unresolved81 (n : ℕ) (mem : n ∈ undecided81) :
    (IsRamsey n (4*n-3) ∨ IsRamsey n (4*n-2)) ∧
    (IsRamsey n (4*n-2) ↔ ∃ S : Fin (4*n-3) → Fin (4*n-3) → ℤ, Conference S) := by
  simp [undecided81] at mem
  exact ⟨endpoints_through_81 n (by omega) (by omega),conference_iff n (by omega)⟩

end Book.KTwo
