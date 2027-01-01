import BookRamsey
import BookPlaneSigns
import BookPropagation
import BookEightResults

/-! ## Plane5Lines -/

/-!
# Centred line sums after a dilation
The forward block has kernel f(x−sy), the transposed one f(y−sx).
A nonsquare multiplier changes the sign of their Paley terms.
-/

namespace Book.Plane5
open Finset
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def response (f : Plane K → ℤ) (m : Dir K) (t : K) :=
  ∑ y, f y * ((Fintype.card K:ℤ) * (if proj m y = t then 1 else 0) - 1)

def signal (k d : ℤ) (x y : K) :=
  k * (Fintype.card K:ℤ) * paley x y +
    d * ((Fintype.card K:ℤ) * (if x=y then 1 else 0) - 1)

def Mode (f : Plane K → ℤ) (m : Dir K) (k d : ℤ) : Prop :=
  ∀ t, response f m t = signal k d t 0

theorem cone_mode (h : Fintype.card K % 4 = 1) (a w : Dir K → ℤ) (m : Dir K) :
    Mode (cone a w) m (transform a m) (w m * Fintype.card K) := by
  intro t
  have r (f : Plane K → ℤ) :
      response f m t = (Fintype.card K:ℤ) * along f m t - ∑ x, f x := by
    simp only [response,along,mul_sub,sum_sub_distrib,mul_one,mul_sum]
    exact congrArg (· - ∑ y, f y) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  rw [r,cone_along h,cone_total h,signal,paley,sub_zero]
  ring

omit [DecidableEq K] in
theorem total_forward (f : Plane K → ℤ) (s : K) (hs : s ≠ 0) (x : Plane K) :
    ∑ y : Plane K, f (x - dilation s y) = ∑ y, f y := by
  obtain ⟨e,h⟩ := dilate s hs
  simp_rw [←h]
  exact (e.trans (Equiv.subLeft x)).sum_comp f

omit [DecidableEq K] in
theorem total_reverse (f : Plane K → ℤ) (s : K) (x : Plane K) :
    ∑ y : Plane K, f (y - dilation s x) = ∑ y, f y :=
  (Equiv.subRight _).sum_comp f

theorem response_neg (f : Plane K → ℤ) (m : Dir K) (t : K) :
    response (fun y => -f y) m t = -response f m t := by
  simp [response,sum_neg_distrib]

theorem forward {f : Plane K → ℤ} {m : Dir K} {k d : ℤ} (hf : Mode f m k d)
    (s : K) (hs : s ≠ 0) (x : Plane K) (t : K) :
    response (fun y => f (x - dilation s y)) m t = signal k d (proj m x) (s*t) := by
  obtain ⟨e,h⟩ := dilate s hs
  have a : response (fun y => f (x - dilation s y)) m t =
      response f m (proj m x - s*t) := by
    rw [response,response,←(e.trans (Equiv.subLeft x)).sum_comp
      (fun y => f y * ((Fintype.card K:ℤ) * (if proj m y = proj m x - s*t then 1 else 0) - 1))]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.trans_apply,Equiv.subLeft_apply,h,proj_sub,proj_mul,sub_right_inj,
      mul_right_inj' hs]
  rw [a,hf]
  simp [signal,paley,sub_eq_zero]

theorem direct {f : Plane K → ℤ} {m : Dir K} {k d : ℤ} (hf : Mode f m k d)
    (x : Plane K) (t : K) :
    response (fun y => f (x-y)) m t = signal k d (proj m x) t := by
  simpa [dilation] using forward hf 1 one_ne_zero x t

theorem backward {f : Plane K → ℤ} {m : Dir K} {k d : ℤ} (hf : Mode f m k d)
    (s : K) (hs : s ≠ 0) (hn : quadraticChar K s = -1)
    (hc : Fintype.card K % 4 = 1) (x : Plane K) (t : K) :
    response (fun y => f (y - dilation s x)) m t = signal (-k) d (proj m x) (s⁻¹*t) := by
  have a : response (fun y => f (y - dilation s x)) m t =
      response f m (t - s*proj m x) := by
    rw [response,response,←(Equiv.subRight (dilation s x)).sum_comp
      (fun y => f y * ((Fintype.card K:ℤ) * (if proj m y = t - s*proj m x then 1 else 0) - 1))]
    refine sum_congr rfl fun y _ => ?_
    simp [proj_sub,proj_mul]
  have b : paley (t - s*proj m x) 0 = -paley (proj m x) (s⁻¹*t) := by
    rw [show paley (t - s*proj m x) 0 = paley t (s*proj m x) by simp [paley],
      (paley_conference hc).valid.1]
    unfold paley
    rw [show s*proj m x - t = s * (proj m x - s⁻¹*t) by
      rw [mul_sub,←mul_assoc,mul_inv_cancel₀ hs,one_mul],map_mul,hn]
    ring
  have z : t - s*proj m x = 0 ↔ proj m x = s⁻¹*t := by
    rw [sub_eq_zero,inv_mul_eq_div,eq_div_iff hs,mul_comm s,eq_comm]
  rw [a,hf,signal,signal,b]
  simp only [z]
  ring

theorem reverse_sign (s : K) (hs : s ≠ 0) (hn : quadraticChar K s = -1) (i j : K) :
    paley i j = -1 * paley (Equiv.mulLeft₀ s hs i) (Equiv.mulLeft₀ s hs j) := by
  change quadraticChar K (i-j) = -1 * quadraticChar K (s*i-s*j)
  rw [←mul_sub,map_mul,hn]
  ring

end
end Book.Plane5

/-! ## Plane5Assembly -/

/-!
# Assembling the five layers

The offsets ±1 carry the first auxiliary kernel, and ±2 carry the
negative of the second. In each parallel class exactly one of the
two auxiliary kernels has nonzero response.
-/

namespace Book.Plane5
open Finset
noncomputable section

private theorem steps : ∀ i : Layer, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = -1 ∨ i = -2 := by
  decide +kernel

private theorem pent_value : ∀ a b : Layer, pent a b =
    if b-a = 0 then 0 else if b-a = 1 then 1 else if b-a = -1 then 1 else -1 := by
  decide +kernel

variable {K : Type} [Field K] (H F G : Plane K → ℤ) (s : K)

def box (i : Layer) (x y : Plane K) : ℤ :=
  if i=0 then H (x-y)
  else if i=1 then F (x - dilation s y)
  else if i=2 then -G (x - dilation s y)
  else if i= -1 then F (y - dilation s x)
  else -G (y - dilation s x)

def assembled (x y : Layer × Plane K) := box H F G s (y.1-x.1) x.2 y.2

private theorem valid (he : ∀ z, H (-z) = H z) (hh : ∀ z, z ≠ 0 → Sign (H z))
    (hf : ∀ z, Sign (F z)) (hg : ∀ z, Sign (G z)) : Valid (assembled H F G s) := by
  constructor
  · intro x y
    unfold assembled
    rw [←neg_sub y.1 x.1]
    rcases steps (y.1-x.1) with z|z|z|z|z <;> rw [z] <;> simp +decide [box]
    rw [←neg_sub x.2 y.2,he]
  · intro x y ne
    have hgn (z : Plane K) : Sign (-G z) := by
      rcases hg z with h|h <;> simp [Sign,h]
    unfold assembled
    rcases steps (y.1-x.1) with z|z|z|z|z <;> rw [z] <;> simp +decide [box,hf,hgn]
    exact hh _ (sub_ne_zero.mpr (fun h => ne (Prod.ext (sub_eq_zero.mp z).symm h)))

variable [Fintype K]

private theorem rows (hs : s ≠ 0) (hh : ∑ y, H y = 0)
    (hf : ∑ y, F y = Fintype.card K) (hg : ∑ y, G y = Fintype.card K) :
    Rows (assembled H F G s) (Fintype.card K) := by
  intro x b
  have d : ∑ y, H (x.2-y) = 0 := ((Equiv.subLeft x.2).sum_comp H).trans hh
  rw [pent_value]
  unfold assembled
  rcases steps (b-x.1) with z|z|z|z|z <;>
    simp +decide [z,box,d,sum_neg_distrib,total_forward _ s hs,total_reverse,hf,hg]

variable [DecidableEq K]

private theorem result (m : Dir K) (b : Layer) (t : K) (x : Layer × Plane K) :
    lin (assembled H F G s x) (center (proj m) b t) =
      response (box H F G s (b-x.1) x.2) m t := by
  rw [lin,Fintype.sum_prod_type,sum_eq_single b]
  · simp [response,center,point,blk,assembled]
  · intro c _ h
    simp [center,point,blk,h]
  · simp

private theorem from_result (m : Dir K) (hs : s ≠ 0) (i : Layer) (hi : i=1 ∨ i=2)
    (c k d : ℤ) (hr : ∀ j x t,
      response (box H F G s j x) m t =
        (if j = 0 then signal c 0 (proj m x) t else 0) +
        (if j = i then signal k d (proj m x) (s*t) else 0) +
        (if j = -i then signal (-k) d (proj m x) (s⁻¹*t) else 0)) :
    Action (proj m) paley (assembled H F G s) (Equiv.mulLeft₀ s hs) i c k d := by
  intro b t x
  have z : x.1 = b ↔ b-x.1 = 0 := by rw [sub_eq_zero,eq_comm]
  have w : x.1 = b-i ↔ b-x.1 = i := by
    rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add,add_comm,eq_comm]
  have v : x.1 = b+i ↔ b-x.1 = -i := by
    rw [sub_eq_iff_eq_add,neg_add_eq_sub,eq_sub_iff_add_eq,eq_comm]
  rw [result,hr]
  simp only [center,point,blk,wave,z,w,v,signal]
  change _ = _ + _ + _ + d * ((Fintype.card K:ℤ) *
    ((if b-x.1 = -i then 1 else 0) * (if proj m x.2 = s⁻¹*t then 1 else 0)) -
      (if b-x.1 = -i then 1 else 0)) +
        (-k*Fintype.card K)*((if b-x.1 = -i then 1 else 0)*paley (proj m x.2) (s⁻¹*t))
  rcases hi with rfl|rfl <;> rcases steps (b-x.1) with h|h|h|h|h <;>
    simp +decide [h] <;> ring

private theorem first (m : Dir K) (hs : s ≠ 0) (hn : quadraticChar K s = -1)
    (hc : Fintype.card K % 4 = 1) (c k d : ℤ) (A : Mode H m c 0)
    (B : Mode F m k d) (C : Mode G m 0 0) :
    Action (proj m) paley (assembled H F G s) (Equiv.mulLeft₀ s hs) 1 c k d := by
  apply from_result H F G s m hs 1 (Or.inl rfl)
  intro j x t
  delta box
  rcases steps j with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [direct A,forward B s hs,forward C s hs,response_neg,
      backward B s hs hn hc,backward C s hs hn hc,signal]

private theorem second (m : Dir K) (hs : s ≠ 0) (hn : quadraticChar K s = -1)
    (hc : Fintype.card K % 4 = 1) (c k d : ℤ) (A : Mode H m c 0)
    (B : Mode F m 0 0) (C : Mode G m k d) :
    Action (proj m) paley (assembled H F G s) (Equiv.mulLeft₀ s hs) 2 c (-k) (-d) := by
  apply from_result H F G s m hs 2 (Or.inr rfl)
  intro j x t
  delta box
  rcases steps j with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [direct A,forward B s hs,forward C s hs,response_neg,
      backward B s hs hn hc,backward C s hs hn hc,signal] <;> ring

theorem assemble (hs : s ≠ 0) (hn : quadraticChar K s = -1)
    (hc : Fintype.card K % 4 = 1)
    (he : ∀ z, H (-z) = H z) (hh : ∀ z, z ≠ 0 → Sign (H z)) (hz : H 0 = 0)
    (hf : ∀ z, Sign (F z)) (hg : ∀ z, Sign (G z))
    (th : ∑ y, H y = 0) (tf : ∑ y, F y = Fintype.card K) (tg : ∑ y, G y = Fintype.card K)
    (hp : ∀ m, ∃ c k d : ℤ, c^2 = (Fintype.card K:ℤ) ∧ k^2 = (Fintype.card K:ℤ) ∧
      d^2 = (Fintype.card K:ℤ)^2 ∧ Mode H m c 0 ∧
      ((Mode F m k d ∧ Mode G m 0 0) ∨ (Mode F m 0 0 ∧ Mode G m k d))) :
    Conference (assembled H F G s) := by
  refine checked _ proj classes (Fintype.card_option) (valid H F G s he hh hf hg)
    (fun x => by simp [assembled,box,hz]) (rows H F G s hs th tf tg)
    paley (paley_conference hc) (Equiv.mulLeft₀ s hs) (reverse_sign s hs hn) ?_
  intro m
  obtain ⟨c,k,d,hc',hk,hd,u,v⟩ := hp m
  rcases v with ⟨b,g⟩ | ⟨b,g⟩
  · exact ⟨1,c,k,d,hc',hk,hd,first H F G s m hs hn hc c k d u b g⟩
  · exact ⟨2,c,-k,-d,hc',by simpa using hk,by simpa using hd,
      second H F G s m hs hn hc c k d u b g⟩

end
end Book.Plane5

/-! ## Plane5Order -/

/-!
# Conference graphs with 5 q⁴ vertices for every odd prime power q

The direct 405-vertex certificate suggested using five fibres with
two pairs of complementary frequency supports. The type-Q partitions
in Momihara and Xiang, Finite Fields Appl. 61 (2020) 101601, Cor. 3.8,
suggested the two coordinate masks over a quadratic extension.
The proof here obtains the necessary line sums directly via Plane5Field.
It uses no type-Q existence theorem as an assumption.
-/

namespace Book.Plane5
open Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {q e : ℤ}

namespace Pair.Weight
variable {r : Pair K q} (w : r.Weight e)

def kernel := cone (r.mask e) w.w

theorem sign_all (x : Plane K) : Sign (w.kernel x) := by
  by_cases h : x=0
  · rw [h,kernel,cone_zero,w.total]
    exact Or.inr rfl
  apply cone_sign _ _ _ x h
  intro l
  by_cases z : r.b l = e*r.a l
  · exact Or.inl ⟨by simpa [mask,z] using r.sa l,w.zero l z⟩
  · exact Or.inr ⟨by simp [mask,z],w.sign l z⟩

theorem sum_all (hc : Fintype.card K % 4 = 1) : ∑ x, w.kernel x = Fintype.card K := by
  rw [kernel,cone_total hc,w.total,mul_one]

theorem silent (he : Sign e) (hc : Fintype.card K % 4 = 1) (m : Dir K)
    (z : r.b m = e*r.a m) : Mode w.kernel m 0 0 := by
  have h := cone_mode hc (r.mask e) w.w m
  rwa [r.transform_mask he,ite_eq_left z,w.zero m z,zero_mul] at h

theorem active (he : Sign e) (hc : Fintype.card K % 4 = 1) (m : Dir K)
    (z : r.b m ≠ e*r.a m) :
    Mode w.kernel m (q*r.a m) (w.w m * Fintype.card K) := by
  have h := cone_mode hc (r.mask e) w.w m
  rwa [r.transform_mask he,ite_eq_right z] at h

end Pair.Weight

theorem from_pair (r : Pair K q) (hq : 0 < q) (hc : Fintype.card K % 4 = 1)
    (hsq : q^2 = Fintype.card K) : MarkedHadamard.ConferenceOrder (5 * (Fintype.card K)^2) := by
  have ch : ringChar K ≠ 2 := by
    rw [Ne,FiniteField.even_card_iff_char_two]
    omega
  obtain ⟨s,hn⟩ := quadraticChar_exists_neg_one ch
  have hs : s ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨B⟩ := r.weight (e:=1) (Or.inr rfl) hc hq
  obtain ⟨C⟩ := r.weight (e:= -1) (Or.inl rfl) hc hq
  let H := cone r.a (fun _ => 0)
  refine ⟨Layer × Plane K,inferInstance,assembled H B.kernel C.kernel s,?_,?_⟩
  · simp [Layer,Plane,ZMod.card,pow_two]
  apply assemble _ _ _ _ hs hn hc (cone_even hc _ _)
      (cone_sign _ _ (fun l => Or.inl ⟨r.sa l,rfl⟩)) (by simp [cone_zero])
      B.sign_all C.sign_all (by rw [cone_total hc]; simp) (B.sum_all hc) (C.sum_all hc)
  intro m
  have mode : Mode H m (q*r.a m) 0 := by
    have z := cone_mode hc r.a (fun _ => 0) m
    rwa [r.ta,zero_mul] at z
  have val : (q*r.a m)^2 = Fintype.card K := by rw [mul_pow,sign_sq (r.sa m),mul_one,hsq]
  by_cases h : r.b m = 1*r.a m
  · have z : r.b m ≠ -1*r.a m := by
      rcases r.sa m with ha|ha <;> rw [ha] at h ⊢ <;> omega
    refine ⟨_,_,_,val,val,?_,mode,Or.inr ⟨B.silent (Or.inr rfl) hc m h,
      C.active (Or.inl rfl) hc m z⟩⟩
    rw [mul_pow,sign_sq (C.sign m z),one_mul]
  · have z : r.b m = -1*r.a m := by
      rcases r.sa m with ha|ha <;> rcases r.sb m with hb|hb <;> omega
    refine ⟨_,_,_,val,val,?_,mode,Or.inl ⟨B.active (Or.inr rfl) hc m h,
      C.silent (Or.inl rfl) hc m z⟩⟩
    rw [mul_pow,sign_sq (B.sign m h),one_mul]

end
end Book.Plane5

namespace Book

theorem conference_five_fourth (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd p) :
    MarkedHadamard.ConferenceOrder (5*(p^e)^4) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  let K := GaloisField p (e*2)
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  have h2 : e*2 ≠ 0 := by omega
  have hf : Fintype.card F = p^e := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card p e he]
  have hk : Fintype.card K = (Fintype.card F)^2 := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card p _ h2,hf,pow_mul]
  have odd : Odd (Fintype.card F) := by rw [hf]; exact ho.pow
  obtain ⟨f⟩ : Nonempty (F →ₐ[ZMod p] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank p he,GaloisField.finrank p h2]
      exact dvd_mul_right _ _)
  obtain ⟨r⟩ := Plane5.pair_exists f.toRingHom odd hk
  have h := Plane5.from_pair r (by positivity) (by rw [hk]; exact Plane5.odd_square odd)
    (by exact_mod_cast hk.symm)
  rw [hk,hf,←pow_mul] at h
  exact h

end Book

/-! ## Plane5Values -/

/-!
# Families of exact values from the construction on five layers

Any of the conference graphs may be iterated by the symmetric-square
construction. When q = 3^(21j+1), the ordinary K₂,ₙ value, the balanced
bipartite K₂,ₙ value and the two-page gap books share a threshold, with
n = 10 q⁴ + 1. The prime 7 supplies the obstruction to a larger value.
-/

namespace Book

theorem five_fourth_values (p e j : ℕ) (hp : p.Prime) (he : e ≠ 0) (ho : Odd p) :
    ConferenceValues ((5*(p^e)^4)^(2^j)) := by
  apply ((conference_five_fourth p e hp he ho).iterate j).all_eight
  · have a : 0 < p^e := pow_pos hp.pos _
    have b : 0 < (p^e)^4 := pow_pos a _
    have c := Nat.pow_le_pow_right (show 0 < 5*(p^e)^4 by omega)
      (show 1 ≤ 2^j by have := Nat.two_pow_pos j; omega)
    rw [pow_one] at c
    omega
  · have z : 5*(p^e)^4%4 = 1 := by
      rw [Nat.mul_mod,show (p^e)^4=((p^e)^2)^2 by ring,Plane5.odd_square (ho.pow.pow)]
    rw [Nat.pow_mod,z,one_pow]
    decide

theorem joint_five_fourth (j : ℕ) :
    let q := 3^(21*j+1)
    let n := 10*q^4+1
    j < n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
      Bip.IsRamsey n (4*n-3) := by
  let q := 3^(21*j+1)
  let n := 10*q^4+1
  have odd : Odd (3:ℕ) := by decide
  have h : MarkedHadamard.ConferenceOrder (5*q^4) :=
    conference_five_fourth 3 (21*j+1) (by decide) (by omega) odd
  have small : j < q := by
    have z : 21*j+1 < 2^(21*j+1) := Nat.lt_two_pow_self
    have a := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (21*j+1)
    unfold q
    omega
  have big : q ≤ q^4 := by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ 4 by decide)
  have v : 5*q^4%4 = 1 := by
    rw [Nat.mul_mod,show q^4=(q^2)^2 by ring,Plane5.odd_square
      (show Odd (q^2) from odd.pow.pow)]
  have md : q^4%49 = 32 := by
    unfold q
    rw [←pow_mul,show (21*j+1)*4=84*j+4 by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show (3:ℕ)^84%49=1 by decide,one_pow]
    decide
  have bad : ¬∃ x y : ℕ, 8*(5*q^4)+1 = x^2+y^2 :=
    KTwo.not_two_squares (p:=7) (by decide) (by decide) (by omega) (by norm_num; omega)
  change j < n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
      Bip.IsRamsey n (4*n-3)
  unfold n
  refine ⟨by omega,?_⟩
  have z := h.joint (by omega) v bad
  rw [show 2*(5*q^4)-1=10*q^4+1-2 by omega,
    show 2*(5*q^4)+1=10*q^4+1 by omega,show 8*(5*q^4)+1=4*(10*q^4+1)-3 by omega] at z
  exact z

end Book
