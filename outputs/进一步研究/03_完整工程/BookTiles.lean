import BookRamsey

/-! ## Nine -/

/-!
# Weight nine beyond multiples of five

An additional cyclic seed decomposes the complete graph on 199 vertices.
Gluing this to the plane on 91 vertices gives every order 18m + 1 with
m a positive combination 5a + 11b, allowing either coefficient to vanish.
In particular, all Hadamard orders 4u with u ≥ 21 give the joint lift.
-/

namespace Book.Tile

/-- An inverse table for directed differences makes both checks linear
in the size of the difference table and the number of possible edges. -/
theorem cyclic_inverse {U G : Type} [Fintype U] [AddCommGroup G] [Fintype G]
    {r : ℕ} (hr : 0 < r) {A : U → U → ℤ} (g : Good r A) (e : U ↪ G) (src : G → U)
    (cover : ∀ d : G, d ≠ 0 → A (src d) (src (-d)) ≠ 0 ∧ e (src (-d)) - e (src d) = d)
    (recover : ∀ i j, A i j ≠ 0 → src (e j - e i) = i) :
    Tiling r (fun t : G => push (e.trans (Equiv.addRight t).toEmbedding) A) := by
  apply cyclic_at hr g e
  · exact fun d hd => ⟨_, _, cover d hd⟩
  · intro i j a b hi ha h
    exact (recover i j hi).symm.trans ((congrArg src h).trans (recover a b ha))

namespace Nine

open Plane

/-- Symmetric two-circulant matrix on two copies of ℤ/11ℤ. -/
def signed (i j : Fin 22) : ℤ :=
  if i.val/11 = j.val/11 then
    let d := (j.val+22-i.val)%11
    let s : ℤ := if i.val < 11 then 1 else -1
    if d = 2 ∨ d = 9 then s else if d = 5 ∨ d = 6 then -s else 0
  else
    let d := (if i.val < 11 then j.val-i.val else i.val-j.val)%11
    if d = 1 then -1 else if d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 6 then 1 else 0

set_option maxHeartbeats 2000000 in
theorem good : Good 9 signed := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The two lists are powers of 18 modulo 199 and their multiples by 54. -/
def label (i : Fin 22) : ZMod 199 :=
  ([1,18,125,61,103,63,139,114,62,121,188,
    54,176,183,110,189,19,143,186,164,166,3] : List (ZMod 199)).getD i.val 0

/-- Starting vertex of the directed edge having difference d. -/
def src (d : ZMod 199) : Fin 22 :=
  ([0,3,3,13,6,13,13,7,11,11,12,7,12,15,10,14,21,13,4,
    19,20,17,4,20,12,6,12,6,15,10,10,18,18,17,13,16,4,6,
    19,2,4,12,16,1,16,9,17,6,8,3,7,5,7,0,14,9,14,
    17,2,21,3,6,0,8,2,10,14,11,9,7,13,15,7,10,10,2,
    18,8,6,9,5,9,3,4,16,4,4,20,7,11,14,16,1,2,20,
    20,1,19,19,4,21,5,8,7,8,3,16,14,14,0,17,21,11,15,
    10,4,18,17,21,17,0,1,6,5,0,5,8,18,3,11,13,15,9,
    12,11,15,2,5,0,9,8,13,0,20,12,19,11,20,7,19,14,14,
    18,15,20,5,3,3,1,17,19,21,12,6,11,1,12,16,1,16,1,
    1,20,21,19,0,15,2,19,18,13,9,0,16,2,21,21,10,2,18,
    5,8,9,15,10,17,18,5,8] : List (Fin 22)).getD d.val 0

theorem seed91 : Many 9 5 := seed 3 2 (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seed199 : Many 9 11 := by
  let e : Fin 22 ↪ ZMod 199 := ⟨label, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 199, ZMod 199, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good e src ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

theorem linear (a b : ℕ) (hp : 0 < 5*a + 11*b) : Many 9 (5*a + 11*b) := by
  rcases a with _ | a
  · rcases b with _ | b
    · omega
    · rw [show 5*0 + 11*(b+1) = 11 + 11*b by omega]
      exact seed199.plus_mul seed199 bridge9 b
  · rw [show 5*(a+1) + 11*b = 5 + 5*a + 11*b by omega]
    exact (seed91.plus_mul seed91 bridge9 a).plus_mul seed199 bridge9 b

/-- Take the smallest possible b in the residue class of m modulo 5. -/
theorem many (m : ℕ) (hp : 0 < m) (hm : 11*(m%5) ≤ m) : Many 9 m := by
  let a := (m - 11*(m%5))/5
  let b := m%5
  have e : 5*a + 11*b = m := by unfold a b; omega
  exact e ▸ linear a b (by omega)

theorem shape (u : ℕ) (hu : 0 < u) (hm : 11*((2*u-1)%5) ≤ 2*u-1) :
    Possible 9 (36*u-17) := by
  rw [show 36*u-17 = (2*u-1)*(2*9)+1 by omega]
  exact many _ (by omega) hm

end Nine
end Book.Tile

namespace Book

theorem nine_exact_of_residue {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 0 < u) (hc : Fintype.card X = 4*u)
    (hm : 11*((2*u-1)%5) ≤ 2*u-1) :
    let n := u*(36*u-17)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) :=
  (Tile.Nine.shape u hu hm).lift h hu hc (by omega) (by omega)

theorem nine_exact {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hu : 21 ≤ u) (hc : Fintype.card X = 4*u) :
    let n := u*(36*u-17)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) :=
  nine_exact_of_residue h (by omega) hc (by omega)

theorem nine_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (hm : 11*(((p^e-1)/2)%5) ≤ (p^e-1)/2) :
    let q := p^e
    let n := (q+1)/4 * (9*q-8) + 1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have s := Tile.Nine.shape ((p^e+1)/4) (by omega) (by
    rw [show 2*((p^e+1)/4)-1 = (p^e-1)/2 by omega]
    exact hm)
  rw [show 36*((p^e+1)/4)-17 = (p^e-1)*9+1 by omega] at s
  dsimp only
  rw [show 9*p^e-8 = (p^e-1)*9+1 by omega]
  exact Tile.Plane.field_lift p e hp he hq (by decide) s

/-- The powers in this sequence are all 7 modulo 10, outside the
residue class of the construction using only copies of the plane. -/
theorem nine_joint_powers (j : ℕ) :
    let q := 67^(12*j+1)
    let n := (q+1)/4 * (9*q-8) + 1
    j < n ∧ Even n ∧ q%10 = 7 ∧
      IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := 67^(12*j+1)
  let n := (q+1)/4 * (9*q-8) + 1
  have eq : q % 360 = 67 := by
    unfold q
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod (67^12),
      show 67^12 % 360 = 1 by decide, one_pow]
    decide
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 12*j+1)
    (Nat.lt_pow_self (by decide : 1 < 67))
  have lo : 9*q-8 ≤ (q+1)/4 * (9*q-8) := by
    simpa using Nat.mul_le_mul_right (9*q-8) (show 1 ≤ (q+1)/4 by omega)
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show (q+1)/4%2 = 1 by omega,
      show (9*q-8)%2 = 1 by omega]
  have mod9 : (4*n-3)%9 = 6 := by
    have shape : 4*n-3 = (q+1)*(9*q-8)+1 := by
      unfold n
      rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
      omega
    rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 5 by omega,
      show (9*q-8)%9 = 1 by omega]
  obtain ⟨hb,hk⟩ := nine_prime_power 67 (12*j+1) (by decide) (by omega)
    (by change q%4 = 3; omega) (by change 11*(((q-1)/2)%5) ≤ (q-1)/2; omega)
  exact ⟨show j < n by unfold n; omega, ev, show q%10 = 7 by omega, hb, hk (Or.inr mod9)⟩

theorem value_1193_1195 : IsBookRamsey 1193 1195 4777 :=
  (nine_prime_power 23 1 (by decide) (by decide) (by decide) (by decide)).1

theorem value_10114_10116 : IsBookRamsey 10114 10116 40461 :=
  (nine_joint_powers 0).2.2.2.1

theorem KTwo.value_10116 : KTwo.IsRamsey 10116 40461 :=
  (nine_joint_powers 0).2.2.2.2

end Book

/-! ## TileSeeds -/

/-!
# Cyclic decompositions at weights eight, nine and thirteen

At weight eight the graphs have 129, 241 and 337 vertices. At weight
nine we add a decomposition on 163 vertices to the two in Book.Nine.
At weight thirteen the new graph has 443 vertices. Each table for
directed differences is verified against every edge of its signed graph.
-/

namespace Book.Tile.Seeds

open Plane

section Certificates
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- In a symmetric two-circulant array it suffices to check one product
for each shift. The off-diagonal blocks cancel under reflection. -/
theorem cyclic_good {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r : ℕ) (a b : G → ℤ) (h₀ : a 0 = 0) (hs : ∀ x, a (-x) = a x)
    (ha : ∀ x, a x ≠ 0 → Sign (a x)) (hb : ∀ x, b x ≠ 0 → Sign (b x))
    (hc : ∀ d, (∑ z, (a z * a (z+d) + b z * b (z+d))) =
      if d = 0 then (r : ℤ) else 0) : Good r (weigh a b) := by
  have top (x y : G) :
      dot (weigh a b) (false,x) (false,y) = if x = y then (r : ℤ) else 0 := by
    have eq := hc (x-y)
    rw [← (Equiv.subRight x).sum_comp
      (fun z => a z * a (z+(x-y)) + b z * b (z+(x-y)))] at eq
    rw [dot, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simpa only [weigh, Equiv.subRight_apply, show ∀ z, z-x+(x-y) = z-y by intro z; abel,
      Finset.sum_add_distrib, sub_eq_zero] using eq
  have bot (x y : G) :
      dot (weigh a b) (true,x) (true,y) = if y = x then (r : ℤ) else 0 := by
    have eq := hc (y-x)
    rw [← (Equiv.subLeft x).sum_comp
      (fun z => a z * a (z+(y-x)) + b z * b (z+(y-x)))] at eq
    rw [dot, Fintype.sum_prod_type, Fintype.sum_bool]
    simpa only [weigh, Equiv.subLeft_apply, neg_mul_neg,
      show ∀ z, x-z+(y-x) = y-z by intro z; abel,
      Finset.sum_add_distrib, sub_eq_zero] using eq
  have mix (x y : G) : dot (weigh a b) (false,x) (true,y) = 0 := by
    unfold dot
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [weigh, mul_neg, Finset.sum_neg_distrib]
    rw [← (Equiv.subLeft (x+y)).sum_comp (fun z => a (z-x) * b (y-z))]
    simp only [Equiv.subLeft_apply, show ∀ z, x+y-z-x = y-z by intro z; abel,
      show ∀ z, y-(x+y-z) = z-x by intro z; abel]
    rw [show (∑ z, a (y-z) * b (z-x)) = ∑ z, b (z-x) * a (y-z) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, neg_add_cancel]
  constructor
  · have t (x y : G) : a (x-y) = a (y-x) := by rw [← neg_sub y x, hs]
    rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ <;> simp only [weigh, t x y]
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ h
    · exact ha _ h
    · exact hb _ h
    · exact hb _ h
    · simp only [weigh, neg_ne_zero] at h
      have e := ha _ h
      unfold Sign at e ⊢
      simp only [weigh]
      omega
  · rintro ⟨(_|_),x⟩ <;> simp [weigh, h₀]
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ ne
    · exact (top x y).trans (ite_eq_right (by simpa using ne))
    · exact mix x y
    · rw [show dot (weigh a b) (true,x) (false,y) = dot (weigh a b) (false,y) (true,x)
        from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      exact mix y x
    · exact (bot x y).trans (ite_eq_right (by simpa using ne.symm))
  · rintro ⟨(_|_),x⟩
    · exact Or.inr ((top x x).trans (ite_eq_left rfl))
    · exact Or.inr ((bot x x).trans (ite_eq_left rfl))

/-- Positive and negative entries are encoded separately, in row order. -/
def signed129 (i j : Fin 16) : ℤ :=
  let z := 16*i.val+j.val
  if Nat.testBit 0x6900c300a5000f00990033005500ff6900c300a5000f00990033005500ff00 z then 1 else if Nat.testBit 0x96003c005a00f0006600cc00aa000096003c005a00f0006600cc00aa000000 z then -1 else 0

theorem good129 : Good 8 signed129 := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def label129 (i : Fin 16) : ZMod 129 :=
  ([0,1,2,3,4,5,6,7,
    8,16,24,32,40,48,56,64] : List (ZMod 129)).getD i.val 0

/-- Starting vertices of the ordered differences, in 4-bit fields. -/
def src129 (d : ZMod 129) : Fin 16 :=
  let w : ℕ := 0x8888888899999999aaaaaaaabbbbbbbbccccccccddddddddeeeeeeeeffffffff01234567012345670123456701234567012345670123456701234567012345670
  let z := (w >>> (4*d.val))%16
  ⟨z%16, by omega⟩

theorem seed129 : Many 8 8 := by
  let e : Fin 16 ↪ ZMod 129 := ⟨label129, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 129, ZMod 129, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good129 e src129 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

/-- Positive and negative entries are encoded separately, in row order. -/
def signed163 (i j : Fin 18) : ℤ :=
  let z := 18*i.val+j.val
  if Nat.testBit 0xe11c042705444080980692821290125810c04268a4280887208014840c928113e072480c4883c878 z then 1 else if Nat.testBit 0x10020390002a0a07c04190100e0600c0603038011401434008700e070100d02801000360203400000 z then -1 else 0

theorem good163 : Good 9 signed163 := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def label163 (i : Fin 18) : ZMod 163 :=
  ([1,38,140,104,40,53,58,85,133,
    8,141,142,17,157,98,138,28,86] : List (ZMod 163)).getD i.val 0

/-- Starting vertices of the ordered differences, in 5-bit fields. -/
def src163 (d : ZMod 163) : Fin 18 :=
  let w : ℕ := 0x288a5bc6253030739256b46330404694108a029226082a9647198a59c678c2102bc4259a0501081310093c48d6a4a529c06418455c52252dc78a18c1b9ed7a9636a0113c4e0129610988e73d8600c6c735e91246603e0862d813c44a0b4f1641284390f78440
  let z := (w >>> (5*d.val))%32
  ⟨z%18, by omega⟩

theorem seed163 : Many 9 9 := by
  let e : Fin 18 ↪ ZMod 163 := ⟨label163, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 163, ZMod 163, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good163 e src163 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

/-- A symmetric two-circulant array. The labels are powers of 119
modulo 241 and their multiples by 227. -/
def rowA241 (x : ZMod 15) : ℤ :=
  ([0,0,0,0,0,0,0,1,1,0,0,0,0,0,0] : List ℤ).getD x.val 0

def rowB241 (x : ZMod 15) : ℤ :=
  ([1,1,-1,1,0,0,-1,0,0,0,1,0,0,0,0] : List ℤ).getD x.val 0

theorem good241 : Good 8 (weigh rowA241 rowB241) := by
  apply cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label241 (i : Bool × ZMod 15) : ZMod 241 :=
  ([1,119,183,87,231,15,98,94,100,91,225,24,205,54,160,
    227,21,89,228,140,31,74,130,46,172,224,146,22,208,170] : List (ZMod 241)).getD (i.2.val + if i.1 then 15 else 0) 0

/-- Starting vertices of the ordered differences, in 5-bit fields. -/
def src241 (d : ZMod 241) : Bool × ZMod 15 :=
  let w : ℕ := 0xa5f247d11b4edb030028a006137c8d7268250decd5b2d0db7b4508d2d50f3a94d34686bdd6e470e9173da9ebb15c30c6c2b78962b89b6348104712faf0a06480ee98d53229e88e5ba89ac7cd6f2d29e4ece839e65e253ad2042d5ec4099e040e34648e922d1e1bb18088a36f71d7c59baf2b3944dc7762d375204d988962a947e92062c5e90b21563020467857caae0bb77cce3966f20
  let z := (w >>> (5*d.val))%32
  (decide (15 ≤ z), (z : ZMod 15))

theorem seed241 : Many 8 15 := by
  let e : Bool × ZMod 15 ↪ ZMod 241 := ⟨label241, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 241, ZMod 241, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good241 e src241 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

/-- A symmetric two-circulant array. The labels are powers of 209
modulo 443 and their multiples by 246. -/
def rowA443 (x : ZMod 17) : ℤ :=
  ([0,0,0,0,0,0,-1,1,1,1,1,-1,0,0,0,0,0] : List ℤ).getD x.val 0

def rowB443 (x : ZMod 17) : ℤ :=
  ([1,1,-1,1,0,1,0,0,0,0,0,0,-1,0,1,0,0] : List ℤ).getD x.val 0

theorem good443 : Good 13 (weigh rowA443 rowB443) := by
  apply cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label443 (i : Bool × ZMod 17) : ZMod 443 :=
  ([1,209,267,428,409,425,225,67,270,169,324,380,123,13,59,370,248,
    246,26,118,297,53,2,418,91,413,375,407,7,134,97,338,205,317] : List (ZMod 443)).getD (i.2.val + if i.1 then 17 else 0) 0

/-- Starting vertices of the ordered differences, in 6-bit fields. -/
def src443 (d : ZMod 443) : Bool × ZMod 17 :=
  let w : ℕ := 0x1640805c7851d70dd1521c375615259321061231434450d31910959b5c405f2cd78554d0cd85338f1c548a69348848b0181dd56171f50f39928e6905dd81b7840555156c110e49e6470923d71870da0167586d304b80a25334a0167913d870e59a40375d1874db30d1cc05908f8004c269081c4d104c55d79b25438f19925f68b5c80160855857100c124e4d164d28c81725061d00650f72070969d65760819709f79818081240319c84a31580d38a0603c96d159025e4912df55718d69d08639a8434911c844241820879106024044e81f75c44b5df11561b5157864d950e18c20714f84320569801651346168a11131728a81f01505809e7141527df20a6cc8483c966159a1214e16c110c28d28c55f2541507c350608b4031c048b85b0443a10993cd85c1c26cb11c2d565f5093cb3c475a2d81422c321e00719078571b0d365535931710e5d85a0091000
  let z := (w >>> (6*d.val))%64
  (decide (17 ≤ z), (z : ZMod 17))

theorem seed443 : Many 13 17 := by
  let e : Bool × ZMod 17 ↪ ZMod 443 := ⟨label443, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 443, ZMod 443, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good443 e src443 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

/-- A symmetric two-circulant array. The labels are powers of 2
modulo 337 and their multiples by 14. -/
def rowA337 (x : ZMod 21) : ℤ :=
  ([0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List ℤ).getD x.val 0

def rowB337 (x : ZMod 21) : ℤ :=
  ([-1,1,1,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,1,0,0] : List ℤ).getD x.val 0

theorem good337 : Good 8 (weigh rowA337 rowB337) := by
  apply cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label337 (i : Bool × ZMod 21) : ZMod 337 :=
  ([1,2,4,8,16,32,64,128,256,175,13,26,52,104,208,79,158,316,295,253,169,
    14,28,56,112,224,111,222,107,214,91,182,27,54,108,216,95,190,43,86,172,7] : List (ZMod 337)).getD (i.2.val + if i.1 then 21 else 0) 0

/-- Starting vertices of the ordered differences, in 6-bit fields. -/
def src337 (d : ZMod 337) : Bool × ZMod 21 :=
  let w : ℕ := 0x2086989855f8cd65459580492238b6870205cf5968661649588d53c731e6e121c05d85b6294065cf5d78949de18d9539a264992458941221c3687da71389a2677520897a98a871a64455c4471da61842761a6258ce010a027c21c339298d5159c48c468c2a19649445d42894484c524b750385a548016e875450f8c86c129fa1778c4e90e12867ce5658d7a467606dc6a814e59374c4a12232116e7652666448a276436c665799990d3c104244ca430cb8230d320710a3c44c09d338701e58ba2014d91615f6e73522e089099194798215660c0012c22a248624351219d29f3157a645f3d018154b00184509171ea6578f00a00441d90e24370d08c2c0
  let z := (w >>> (6*d.val))%64
  (decide (21 ≤ z), (z : ZMod 21))

theorem seed337 : Many 8 21 := by
  let e : Bool × ZMod 21 ↪ ZMod 337 := ⟨label337, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 337, ZMod 337, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good337 e src337 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

end Certificates
/-- Two pairs on a three-dimensional binary group. Each sequence is
supported on one affine plane and has zero products at nonzero shifts. -/
def piece (e : Bool) (z : ZMod 2 × ZMod 2 × ZMod 2) : ℤ :=
  if e = decide (z.1 = 1) then
    if z.2.1 = 1 ∧ z.2.2 = 1 then -1 else 1
  else 0

theorem bridge8 : Bridge2 8 := by
  refine Bridge2.of_pairs (A := piece) (B := piece) (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

theorem seed183 : Many 13 7 := seed 13 1 (by decide) (by decide) (by decide)

/-- Start from any positive representative of a residue class and
increase the parameter by the size of the common seed. -/
theorem extend_by {r m a b : ℕ} (g : Bridge2 r) (s : Many r a) (t : Many r b)
    (k : ℕ) (eq : m = b+a*k) : Many r m := by
  rw [eq]
  exact t.plus_mul s g k

theorem many8 (m : ℕ) (hm : 50 ≤ m) : Many 8 m := by
  have both := seed241.add seed337 bridge8
  have cases : m%8 = 0 ∨ m%8 = 1 ∨ m%8 = 2 ∨ m%8 = 3 ∨ m%8 = 4 ∨
      m%8 = 5 ∨ m%8 = 6 ∨ m%8 = 7 := by omega
  rcases cases with e|e|e|e|e|e|e|e
  · exact extend_by bridge8 seed129 seed129 ((m-8)/8) (by omega)
  · exact extend_by bridge8 seed129 (both.add seed337 bridge8) ((m-57)/8) (by omega)
  · exact extend_by bridge8 seed129 (seed337.add seed337 bridge8) ((m-42)/8) (by omega)
  · exact extend_by bridge8 seed129 (both.add seed241 bridge8) ((m-51)/8) (by omega)
  · exact extend_by bridge8 seed129 both ((m-36)/8) (by omega)
  · exact extend_by bridge8 seed129 seed337 ((m-21)/8) (by omega)
  · exact extend_by bridge8 seed129 (seed241.add seed241 bridge8) ((m-30)/8) (by omega)
  · exact extend_by bridge8 seed129 seed241 ((m-15)/8) (by omega)

theorem many9 (m : ℕ) (hm : 18 ≤ m) : Many 9 m := by
  have cases : m%5 = 0 ∨ m%5 = 1 ∨ m%5 = 2 ∨ m%5 = 3 ∨ m%5 = 4 := by omega
  rcases cases with e|e|e|e|e
  · exact extend_by bridge9 Nine.seed91 Nine.seed91 ((m-5)/5) (by omega)
  · exact extend_by bridge9 Nine.seed91 Nine.seed199 ((m-11)/5) (by omega)
  · exact extend_by bridge9 Nine.seed91 (Nine.seed199.add Nine.seed199 bridge9)
      ((m-22)/5) (by omega)
  · exact extend_by bridge9 Nine.seed91 (seed163.add seed163 bridge9) ((m-18)/5) (by omega)
  · exact extend_by bridge9 Nine.seed91 seed163 ((m-9)/5) (by omega)

theorem many13 (m : ℕ) (hm : 96 ≤ m) : Many 13 m := by
  have cases : m%7 = 0 ∨ m%7 = 1 ∨ m%7 = 2 ∨ m%7 = 3 ∨ m%7 = 4 ∨
      m%7 = 5 ∨ m%7 = 6 := by omega
  rcases cases with e|e|e|e|e|e|e
  · exact extend_by bridge13 seed183 seed183 ((m-7)/7) (by omega)
  · exact extend_by bridge13 seed183 (seed443.plus_mul seed443 bridge13 4) ((m-85)/7) (by omega)
  · exact extend_by bridge13 seed183 (seed443.plus_mul seed443 bridge13 2) ((m-51)/7) (by omega)
  · exact extend_by bridge13 seed183 seed443 ((m-17)/7) (by omega)
  · exact extend_by bridge13 seed183 (seed443.plus_mul seed443 bridge13 5) ((m-102)/7) (by omega)
  · exact extend_by bridge13 seed183 (seed443.plus_mul seed443 bridge13 3) ((m-68)/7) (by omega)
  · exact extend_by bridge13 seed183 (seed443.plus_mul seed443 bridge13 1) ((m-34)/7) (by omega)

/-- The three thresholds are sufficient. Individual smaller values
also follow from particular linear combinations of the seeds. -/
def Range (r u : ℕ) : Prop :=
  (r = 8 ∧ 26 ≤ u) ∨ (r = 9 ∧ 10 ≤ u) ∨ (r = 13 ∧ 49 ≤ u)

theorem shape {r u : ℕ} (h : Range r u) : Possible r ((4*u-2)*r+1) := by
  rw [show (4*u-2)*r+1 = (2*u-1)*(2*r)+1 by
    rw [← mul_assoc, show (2*u-1)*2 = 4*u-2 by omega]]
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact many8 _ (by omega)
  · exact many9 _ (by omega)
  · exact many13 _ (by omega)

end Book.Tile.Seeds

namespace Book

theorem tile_seeds_exact {X : Type} [Fintype X] {H : X → X → ℤ} {u r : ℕ}
    (h : Design.Hadamard H) (hc : Fintype.card X = 4*u) (hr : Tile.Seeds.Range r u) :
    let n := u*((4*u-2)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have ge : 6 ≤ (4*u-2)*r+1 := by
    rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
  exact (Tile.Seeds.shape hr).lift h (by unfold Tile.Seeds.Range at hr; omega) hc rfl ge

theorem tile_seeds_prime_power (r p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (hr : Tile.Seeds.Range r ((p^e+1)/4)) :
    let q := p^e
    let n := (q+1)/4*((q-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have s := Tile.Seeds.shape hr
  rw [show 4*((p^e+1)/4)-2 = p^e-1 by omega] at s
  exact Tile.Plane.field_lift p e hp he hq (by unfold Tile.Seeds.Range at hr; omega) s

/-- All three weights work at each power in this sequence. The
congruences modulo ten and fourteen avoid the old plane-only cases. -/
theorem tile_seeds_joint_powers (r j : ℕ) (hr : r = 8 ∨ r = 9 ∨ r = 13) :
    let q := 307^(2*j+1)
    let n := (q+1)/4*((q-1)*r+1)+1
    j < n ∧ Even n ∧ q%10 ≠ 1 ∧ q%14 = 13 ∧
      IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) := by
  let q := 307^(2*j+1)
  let n := (q+1)/4*((q-1)*r+1)+1
  have eq : q % 5040 = 307 ∨ q % 5040 = 4843 := by
    have step : ∀ k : ℕ, 307^(2*k+1)%5040 = 307 ∨ 307^(2*k+1)%5040 = 4843 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 2*k.succ+1 = 2*k+1+2 by omega, pow_add, Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    exact step j
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+1)
    (Nat.lt_pow_self (by decide : 1 < 307))
  have lo : q-1 ≤ (q-1)*r := by
    simpa using Nat.mul_le_mul_left (q-1) (show 1 ≤ r by omega)
  have ge : (q-1)*r+1 ≤ (q+1)/4*((q-1)*r+1) := by
    simpa using Nat.mul_le_mul_right ((q-1)*r+1) (show 1 ≤ (q+1)/4 by omega)
  have odd : ((q-1)*r+1)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show (q-1)%2 = 0 by omega, zero_mul]
    decide
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show ((q+1)/4)%2 = 1 by omega, odd]
  have mod9 : (4*n-3)%9 = 3 := by
    have shape : 4*n-3 = (q+1)*((q-1)*r+1)+1 := by
      unfold n
      rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
      omega
    have l : ((q-1)*r+1)%9 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, show (q-1)%9 = 0 by omega, zero_mul]
      decide
    rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 2 by omega, l]
  obtain ⟨hb,hk⟩ := tile_seeds_prime_power r 307 (2*j+1) (by decide +kernel) (by omega)
    (by change q%4 = 3; omega) (by
      change Tile.Seeds.Range r ((q+1)/4)
      unfold Tile.Seeds.Range
      omega)
  exact ⟨show j < n by unfold n; omega, ev, show q%10 ≠ 1 by omega,
    show q%14 = 13 by omega, hb, hk (Or.inl mod9)⟩

namespace Tile.Seeds

theorem joint816 :
    IsBookRamsey 814 816 3261 ∧ KTwo.IsRamsey 816 3261 := by
  have s : Plane.Possible 9 ((19^1-1)*9+1) := seed163
  have t := Plane.field_lift 19 1 (by decide) (by decide) (by decide) (by decide) s
  exact ⟨t.1,t.2 (by decide)⟩

theorem joint3708 :
    IsBookRamsey 3706 3708 14829 ∧ KTwo.IsRamsey 3708 14829 := by
  have s : Plane.Possible 8 ((43^1-1)*8+1) := seed337
  have t := Plane.field_lift 43 1 (by decide) (by decide) (by decide) (by decide) s
  exact ⟨t.1,t.2 (by decide)⟩

theorem joint34503 :
    IsBookRamsey 34501 34503 138009 ∧ KTwo.IsRamsey 34503 138009 := by
  have s : Plane.Possible 13 ((103^1-1)*13+1) := seed443.plus_mul seed443 Plane.bridge13 2
  have t := Plane.field_lift 103 1 (by decide) (by decide) (by decide) (by decide) s
  exact ⟨t.1,t.2 (by decide)⟩

end Tile.Seeds

theorem value_814_816 : IsBookRamsey 814 816 3261 := Tile.Seeds.joint816.1
theorem KTwo.value_816 : KTwo.IsRamsey 816 3261 := Tile.Seeds.joint816.2
theorem value_3706_3708 : IsBookRamsey 3706 3708 14829 := Tile.Seeds.joint3708.1
theorem KTwo.value_3708 : KTwo.IsRamsey 3708 14829 := Tile.Seeds.joint3708.2
theorem value_34501_34503 : IsBookRamsey 34501 34503 138009 := Tile.Seeds.joint34503.1
theorem KTwo.value_34503 : KTwo.IsRamsey 34503 138009 := Tile.Seeds.joint34503.2

end Book

/-! ## BipTile -/

/-!
# A common lift for three Ramsey numbers

The balanced signed matrix arising from a tiling is also a witness on
a complete bipartite host. The argument uses the upper bound for that
host independently of the two ordinary Ramsey bounds. We combine the
six weights 1, 4, 5, 8, 9 and 13 at a common Hadamard order.
-/

namespace Book.Tile

open Finset

/-- For the bipartite host, any tiling with the right number of
active labels suffices. There is no residue condition on n. -/
theorem bip_of_hadamard {T C X : Type} [Fintype T] [Fintype C] [Fintype X]
    {r : ℕ} {W : C → T → T → ℤ} (h : Tiling r W)
    {H : X → X → ℤ} (g : Design.Hadamard H) (hx : 2 ≤ Fintype.card X)
    (hs : Fintype.card T = (Fintype.card X - 2) * r + 1)
    {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card T * Fintype.card X + 4 = 4*n) :
    Bip.IsRamsey n (4*n-3) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have frame := Design.frame g p
  obtain ⟨v, hv⟩ := labels_exist h frame (by
    intro x
    have eq := active_card h x
    rw [hs, Nat.add_right_cancel_iff, Nat.mul_left_inj h.pos.ne'] at eq
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ p), card_univ]
    omega)
  exact Bip.regular (valid h hv) (diag h hv) (rows hv) (nonpos h hv) hn
    (by rw [Fintype.card_prod, hc])

namespace Plane

theorem Possible.bip_lift {r t : ℕ} (s : Possible r t) {X : Type} [Fintype X]
    {H : X → X → ℤ} (h : Design.Hadamard H) {u : ℕ} (hu : 0 < u)
    (hc : Fintype.card X = 4*u) (ht : t = (4*u-2)*r+1) :
    let n := u*t+1
    Bip.IsRamsey n (4*n-3) := by
  obtain ⟨T,C,_,_,W,hw,g⟩ := s
  have ge := Nat.mul_pos hu (show 0 < t by omega)
  exact bip_of_hadamard g h (by omega) (by rw [hw, hc, ht]) (n := u*t+1)
    (by omega) (by rw [hw, hc]; ring)

theorem Possible.bip_field {r : ℕ} (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (s : Possible r ((p^e-1)*r+1)) :
    let n := (p^e+1)/4*((p^e-1)*r+1)+1
    Bip.IsRamsey n (4*n-3) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have h := Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq)
  exact s.bip_lift h (u := (p^e+1)/4) (by omega) (by rw [Fintype.card_option, card]; omega)
    (by rw [show 4*((p^e+1)/4)-2 = p^e-1 by omega])

/-- A single edge is a weight-one tile. -/
def edge (i j : Bool) : ℤ := if i = j then 0 else 1

theorem good_edge : Good 1 edge := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- One tile for each unordered pair recovers the basic Hadamard family. -/
theorem one (t : ℕ) : Possible 1 t := by
  let C := {p : Fin t × Fin t // p.1 < p.2}
  let f : C → (Bool ↪ Fin t) := fun c =>
    ⟨fun b => if b then c.val.2 else c.val.1, by
      rintro (_|_) (_|_) <;> simp [c.property.ne, c.property.ne']⟩
  have hit {x y : Fin t} (h : x < y) : ∃! c : C, push (f c) edge x y ≠ 0 := by
    let c : C := ⟨(x,y),h⟩
    refine ⟨c, ?_, ?_⟩
    · change push (f c) edge (f c false) (f c true) ≠ 0
      rw [push_apply]
      decide
    · intro d hd
      obtain ⟨a,b,ha,hb,ne⟩ := push_ne hd
      have lt := d.property
      cases a <;> cases b
      · exact (ne rfl).elim
      · exact Subtype.ext (Prod.ext ha hb)
      · change d.val.2 = x at ha
        change d.val.1 = y at hb
        rw [ha,hb] at lt
        exact (not_lt_of_ge h.le lt).elim
      · exact (ne rfl).elim
  refine ⟨Fin t, C, inferInstance, inferInstance, _, Fintype.card_fin t, by decide,
    fun c => good_edge.push (f c), ?_⟩
  intro x y xy
  rcases lt_or_gt_of_ne xy with h|h
  · exact hit h
  · obtain ⟨c,hc,hu⟩ := hit h
    refine ⟨c, ?_, ?_⟩
    · change push (f c) edge x y ≠ 0
      rwa [(good_edge.push (f c)).symm]
    · intro d hd
      apply hu d
      rwa [(good_edge.push (f d)).symm]

/-- Sufficient ranges for six families indexed by the same weight r. -/
def Range (r u : ℕ) : Prop :=
  (r = 1 ∧ 2 ≤ u) ∨ (r = 4 ∧ 4 ≤ u) ∨ (r = 5 ∧ 2 ≤ u) ∨ Seeds.Range r u

theorem Range.shape {r u : ℕ} (hr : Range r u) : Possible r ((4*u-2)*r+1) := by
  rcases hr with ⟨rfl,_⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | h
  · exact one _
  · obtain ⟨Y,C,_,_,W,hy,g⟩ := shape_large u hu
    refine ⟨Join.Points (Fin 4) Y, C, inferInstance, inferInstance, W, ?_, g⟩
    simp only [Join.Points, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hy]
  · rw [show (4*u-2)*5+1 = 20*u-9 by omega]
    exact Five.all u hu
  · exact Seeds.shape h

theorem Range.lower {r u : ℕ} (hr : Range r u) :
    0 < u ∧ 1 ≤ r ∧ 6 ≤ (4*u-2)*r+1 := by
  unfold Range Seeds.Range at hr
  have x := Nat.mul_le_mul (show 6 ≤ 4*u-2 by omega) (show 1 ≤ r by omega)
  omega

end Plane
end Book.Tile

namespace Book

/-- Uniform statement for all six weights. The ordinary K₂,ₙ upper
bound has a residue condition. The bipartite host has none. -/
theorem tile_six_exact {X : Type} [Fintype X] {H : X → X → ℤ} {u r : ℕ}
    (h : Design.Hadamard H) (hc : Fintype.card X = 4*u) (hr : Tile.Plane.Range r u) :
    let n := u*((4*u-2)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  obtain ⟨hu,_,hl⟩ := hr.lower
  obtain ⟨b,k⟩ := hr.shape.lift h hu hc rfl hl
  exact ⟨b,hr.shape.bip_lift h hu hc rfl,k⟩

theorem tile_six_prime_power (r p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (hr : Tile.Plane.Range r ((p^e+1)/4)) :
    let q := p^e
    let n := (q+1)/4*((q-1)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have card : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have h := Design.paley_hadamard (F := GaloisField p e) (by rw [card]; exact hq)
  have t := tile_six_exact h (by rw [Fintype.card_option, card]; omega) hr
  dsimp only at t ⊢
  rwa [show 4*((p^e+1)/4)-2 = p^e-1 by omega] at t

/-- Simultaneous unbounded sequences of even n for all three hosts. -/
theorem tile_six_joint_powers (r j : ℕ)
    (hr : r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 8 ∨ r = 9 ∨ r = 13) :
    let q := 307^(2*j+1)
    let n := (q+1)/4*((q-1)*r+1)+1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
      Bip.IsRamsey n (4*n-3) := by
  let q := 307^(2*j+1)
  let n := (q+1)/4*((q-1)*r+1)+1
  have eq : q % 72 = 19 := by
    unfold q
    rw [pow_add,pow_mul,pow_one,Nat.mul_mod,Nat.pow_mod (307^2),
      show 307^2%72 = 1 by decide, one_pow]
    decide
  have geq : 307 ≤ q := by
    unfold q
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right 307 (show 1 ≤ 307^(2*j) from Nat.succ_le_of_lt (pow_pos (by decide) _))
  have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+1)
    (Nat.lt_pow_self (by decide : 1 < 307))
  have lo : q-1 ≤ (q-1)*r := by
    simpa using Nat.mul_le_mul_left (q-1) (show 1 ≤ r by omega)
  have ge : (q-1)*r+1 ≤ (q+1)/4*((q-1)*r+1) := by
    simpa using Nat.mul_le_mul_right ((q-1)*r+1) (show 1 ≤ (q+1)/4 by omega)
  have odd : ((q-1)*r+1)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show (q-1)%2 = 0 by omega, zero_mul]
    decide
  have ev : Even n := by
    unfold n
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show ((q+1)/4)%2 = 1 by omega, odd]
  have mod9 : (4*n-3)%9 = 3 := by
    have shape : 4*n-3 = (q+1)*((q-1)*r+1)+1 := by
      unfold n
      rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
      omega
    have l : ((q-1)*r+1)%9 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, show (q-1)%9 = 0 by omega, zero_mul]
      decide
    rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 2 by omega, l]
  obtain ⟨hb,ht,hk⟩ := tile_six_prime_power r 307 (2*j+1) (by decide +kernel) (by omega)
    (by change q%4 = 3; omega) (by
      change Tile.Plane.Range r ((q+1)/4)
      unfold Tile.Plane.Range Tile.Seeds.Range
      omega)
  exact ⟨show j < n by unfold n; omega, ev, hb, hk (Or.inl mod9), ht⟩

namespace Bip
open Tile

theorem value_154 : IsRamsey 154 613 :=
  (tile_six_prime_power 5 11 1 (by decide) (by decide) (by decide)
    (by unfold Plane.Range Tile.Seeds.Range; decide)).2.1

theorem value_274 : IsRamsey 274 1093 :=
  Plane.Possible.bip_field (r := 9) 11 1 (by decide) (by decide) (by decide) Nine.seed91

theorem value_456 : IsRamsey 456 1821 :=
  (tile_six_prime_power 5 19 1 (by decide) (by decide) (by decide)
    (by unfold Plane.Range Tile.Seeds.Range; decide)).2.1

theorem value_816 : IsRamsey 816 3261 :=
  Plane.Possible.bip_field (r := 9) 19 1 (by decide) (by decide) (by decide) Seeds.seed163

theorem value_918 : IsRamsey 918 3669 :=
  (tile_six_prime_power 5 3 3 (by decide) (by decide) (by decide)
    (by unfold Plane.Range Tile.Seeds.Range; decide)).2.1

theorem value_1195 : IsRamsey 1195 4777 :=
  Plane.Possible.bip_field (r := 9) 23 1 (by decide) (by decide) (by decide) Nine.seed199

theorem value_3708 : IsRamsey 3708 14829 :=
  Plane.Possible.bip_field (r := 8) 43 1 (by decide) (by decide) (by decide) Seeds.seed337

theorem value_6018 : IsRamsey 6018 24069 :=
  Plane.Possible.bip_field (r := 13) 43 1 (by decide) (by decide) (by decide)
    (Seeds.seed183.plus_mul Seeds.seed183 Plane.bridge13 2)

theorem value_10116 : IsRamsey 10116 40461 :=
  (tile_six_prime_power 9 67 1 (by decide) (by decide) (by decide)
    (by unfold Plane.Range Tile.Seeds.Range; decide)).2.1

theorem value_34503 : IsRamsey 34503 138009 :=
  Plane.Possible.bip_field (r := 13) 103 1 (by decide) (by decide) (by decide)
    (Seeds.seed443.plus_mul Seeds.seed443 Plane.bridge13 2)

end Bip

theorem triple_816 :
    IsBookRamsey 814 816 3261 ∧ KTwo.IsRamsey 816 3261 ∧ Bip.IsRamsey 816 3261 :=
  ⟨value_814_816,KTwo.value_816,Bip.value_816⟩

theorem triple_3708 :
    IsBookRamsey 3706 3708 14829 ∧ KTwo.IsRamsey 3708 14829 ∧ Bip.IsRamsey 3708 14829 :=
  ⟨value_3706_3708,KTwo.value_3708,Bip.value_3708⟩

theorem triple_10116 :
    IsBookRamsey 10114 10116 40461 ∧ KTwo.IsRamsey 10116 40461 ∧ Bip.IsRamsey 10116 40461 :=
  ⟨value_10114_10116,KTwo.value_10116,Bip.value_10116⟩

theorem triple_34503 :
    IsBookRamsey 34501 34503 138009 ∧ KTwo.IsRamsey 34503 138009 ∧ Bip.IsRamsey 34503 138009 :=
  ⟨value_34501_34503,KTwo.value_34503,Bip.value_34503⟩

end Book
