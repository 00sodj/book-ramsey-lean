import BookRamsey
import BookExtendedTiles

/-! ## TileW16Seeds -/

/-!
# Two cyclic decompositions of weight sixteen

For the 513-point seed, one copy of a Sylvester matrix of order 16
gives the bipartite graph between the vertices 0,...,15 and the
positive multiples of 16 up to 256. The second graph has 78 vertices,
with two orbits of 39 labels each, modulo 1249. In both cases the
directed differences are certified using their starting vertices.
-/

namespace Book.Tile.W16

open Plane

set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

def signed513 (i j : Fin 32) : ℤ :=
  let t := 32*i.val+j.val
  if Nat.testBit 0x966900003cc300005aa50000f00f000066990000cc330000aa55000000ff000069690000c3c30000a5a500000f0f0000999900003333000055550000ffff966900003cc300005aa50000f00f000066990000cc330000aa55000000ff000069690000c3c30000a5a500000f0f0000999900003333000055550000ffff0000 t then 1 else if Nat.testBit 0x69960000c33c0000a55a00000ff000009966000033cc000055aa0000ff000000969600003c3c00005a5a0000f0f0000066660000cccc0000aaaa0000000069960000c33c0000a55a00000ff000009966000033cc000055aa0000ff000000969600003c3c00005a5a0000f0f0000066660000cccc0000aaaa000000000000 t then -1 else 0

theorem good513 : Good 16 signed513 := by
  constructor
  · decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def label513 (i : Fin 32) : ZMod 513 :=
  ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
    16,32,48,64,80,96,112,128,144,160,176,192,208,224,240,256] : List (ZMod 513)).getD i.val 0

/-- Initial vertices of all directed differences, packed in 5-bit fields. -/
def src513 (d : ZMod 513) : Fin 32 :=
  let w : ℕ := 0x10842108421084210842118c6318c6318c6318c63294a5294a5294a5294a539ce739ce739ce739ce74a5294a5294a5294a5295ad6b5ad6b5ad6b5ad6b6b5ad6b5ad6b5ad6b5ad7bdef7bdef7bdef7bdef8c6318c6318c6318c6319ce739ce739ce739ce73ad6b5ad6b5ad6b5ad6b5bdef7bdef7bdef7bdef7ce739ce739ce739ce739def7bdef7bdef7bdef7bef7bdef7bdef7bdef7bdfffffffffffffffffffe008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e008864298e84a96c6b9e0
  let z := (w >>> (5*d.val))%32
  ⟨z%32, by omega⟩

theorem seed513 : Many 16 16 := by
  let e : Fin 32 ↪ ZMod 513 := ⟨label513, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 513, ZMod 513, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good513 e src513 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

-- The labels are powers of 15 and their multiples by 2 modulo 1249.
def rowA1249 (x : ZMod 39) : ℤ :=
  ([0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1] : List ℤ).getD x.val 0

def rowB1249 (x : ZMod 39) : ℤ :=
  ([1,0,0,0,-1,1,0,0,0,1,1,0,0,0,0,-1,0,0,1,0,-1,0,0,-1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1] : List ℤ).getD x.val 0

theorem good1249 : Good 16 (weigh rowA1249 rowB1249) := by
  apply Seeds.cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label1249 (i : Bool × ZMod 39) : ZMod 1249 :=
  ([1,15,225,877,665,1232,994,1171,79,1185,289,588,77,1155,1088,83,1245,1189,349,239,1087,68,1020,312,933,256,93,146,941,376,644,917,16,240,1102,293,648,977,916,
    2,30,450,505,81,1215,739,1093,158,1121,578,1176,154,1061,927,166,1241,1129,698,478,925,136,791,624,617,512,186,292,633,752,39,585,32,480,955,586,47,705,583] : List (ZMod 1249)).getD (i.2.val + if i.1 then 39 else 0) 0

/-- Initial vertices of all directed differences, packed in 7-bit fields. -/
def src1249 (d : ZMod 1249) : Bool × ZMod 39 :=
  let w : ℕ := 0x27162c8324ef998c16d578102a2385669cb95920502a1a39415192c23050012c5180a0a20ef078c3420201152db9b34a88123cf08a548904802a35e106e0a62e20ccab30ebd58f08d9a0c423c0a050b63c11ab63bc566d8a92a5a43f85062382415bac36ad7458311a3c98284a67a696004f20f0e683503f5221e4b5e202ab8489ba718b571a2f0d508268420e286623634f64446c301bb6c65707040d81864d9a3a4a1183a83214470e09e0c48211c562490307b3508204981b867097193a6dcac5f010a932cd5962a5d98c9a20e130aea43f0cac7c282dd99a14c9783461a04312a0cc76a8dbaa5420f2b693529f14fa13b5e94b9658d61a85f01631208d34a8a00b95042cc2324d63858214e184725f365e58c1c4f2c8436229b80808db25947cfa6005073b1e7e3c367361820c0503944aa10a5c9212938a90bf502c6bc47250c985141843aae2067f2c3825238cbe728572b1cf0ac386e9a48223e513166510f723de123a98412570430a53014b616c154d540cc405ee038952593224d191c17b2602e5aee40c1afc598366180d72e5e1c66e874c987cb9228392975f256303cf42b848b48b16625b2a1abe34a48c62406c526944928a0e8c11e4a522d2445a5a046828a0421aa510166954c05e359137e322923b2931774c243e8c4d88232d404687190cb833101342c4e9c7a144c61b28cad9050f312b24ccd9a282030e8d946812df2d78c458264161247e44d9e009c2941c2908a3c8dfa348e651844f913a0120bac10a1d806aa1d836ae9d3e3c7a2bd940659c86c41b70af4dc7981c80b931a12b92013bb3ab40158035b18031903f0808eb402d5acc360d69850223b93b25da839144096224b1d9651a447a3e49e7c0c287520d6b1650cb379a7ca9054089bc18446035e226cd1e6e50f167c0991eccd1a4c11035727cd4c32d92442ed8f2d906072a7efdc2e524d0be027243b2685c84747243c6d301c7748d215804832236e82488c8222d72947aa52217ab72d8328351d8312c984a654b08a57709ab94504a4130f47841e4d0bb0ce4e4c445c9b0985573d3e4df9d929e12a3e1e53016c8b3d047ccb83734d0946b4491671091f3e91c0a42d211c62185c4889a6c694652145905d9f5864bbb4a61f3f98b91173c15f4376e1aa57d2dbc314c8b2092191be4f2453504c03123c616c772e12202404f4c2ef5a1d684d0a55010b102cd4e995b15f0d771570d0c4658e2910ea126193cc5c497075651ea264a0120142433a64be283184530498050473b193343674a1a70a5c115094714144051874f51830a1a21c732c31f56de24c1a426977cc800b34edaaa56ac39274bc89c16c912e926c48e1280690225e4382cd64c024c18145811eb46d3409c86543a5591d138604cb1e110601d3eb093a96162893cd0d11484593220cdba51f3538010b8637101cb43661d9151c9c4b08d29338192a1115314d11204d63f8f2e3c534e1a1b831539c5840743412e2a768e24376e625c20af1620020139b4cc4a9b7e403b78d28000
  let z := (w >>> (7*d.val))%128
  (decide (39 ≤ z), (z : ZMod 39))

theorem seed1249 : Many 16 39 := by
  let e : Bool × ZMod 39 ↪ ZMod 1249 := ⟨label1249, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 1249, ZMod 1249, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good1249 e src1249 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

/-- A product of two binary sequences of length four. -/
def star (e : Bool) (z : (ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2) : ℤ :=
  if e then 0 else
  (if z.1.1 = 1 ∧ z.1.2 = 1 then -1 else 1) *
  (if z.2.1 = 1 ∧ z.2.2 = 1 then -1 else 1)

theorem bridge16 : Bridge2 16 := by
  refine Bridge2.of_pairs (A := star) (B := fun e => star (!e)) (by simp) ?_ ?_ ?_
  · unfold Split Sign
    decide +kernel
  · unfold Split Sign
    decide +kernel
  · unfold Complementary
    decide +kernel

end Book.Tile.W16

/-! ## TileW16 -/

/-!
# Weight sixteen and a tenth simultaneous sequence

The two seeds of sizes 513 and 1249 have parameters 16 and 39.
Since 39 has inverse 7 modulo 16, taking b = (7m) mod 16 makes
m−39b a multiple of 16. The resulting criterion works at every
m ≥ 570 and also at some smaller parameters.
-/

namespace Book.Tile.Plane

theorem Many.linear2 {r a b : ℕ} (x : Many r a) (y : Many r b)
    (g : Bridge2 r) (j k : ℕ) (hp : 0 < a*j+b*k) : Many r (a*j+b*k) := by
  rcases j with _ | j
  · rcases k with _ | k
    · simp at hp
    · rw [show a*0+b*(k+1) = b+b*k by ring]
      exact y.plus_mul y g k
  · rw [show a*(j+1)+b*k = a+a*j+b*k by ring]
    exact (x.plus_mul x g j).plus_mul y g k

end Book.Tile.Plane

namespace Book.Tile.W16
open Plane

theorem fits (m : ℕ) (hm : 570 ≤ m) : 39*((7*m)%16) ≤ m := by omega

theorem many (m : ℕ) (hp : 0 < m) (hm : 39*((7*m)%16) ≤ m) : Many 16 m := by
  let a := (m-39*((7*m)%16))/16
  let b := (7*m)%16
  have h : 16*a+39*b = m := by unfold a b; omega
  exact h ▸ seed513.linear2 seed1249 bridge16 a b (by omega)

theorem shape (u : ℕ) (hu : 0 < u) (h : 39*((7*(2*u-1))%16) ≤ 2*u-1) :
    Possible 16 (64*u-31) := by
  rw [show 64*u-31 = (2*u-1)*(2*16)+1 by omega]
  exact many _ (by omega) h

end Book.Tile.W16

namespace Book

theorem tile_weight16_residue {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hc : Fintype.card X = 4*u) (hu : 0 < u)
    (hm : 39*((7*(2*u-1))%16) ≤ 2*u-1) :
    let n := u*(64*u-31)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have g := Tile.W16.shape u hu hm
  have ht : 64*u-31 = (4*u-2)*16+1 := by omega
  obtain ⟨b,k⟩ := g.lift h hu hc ht (by omega)
  exact ⟨b,g.bip_lift h hu hc ht,k⟩

theorem tile_weight16_exact {X : Type} [Fintype X] {H : X → X → ℤ} {u : ℕ}
    (h : Design.Hadamard H) (hc : Fintype.card X = 4*u) (hu : 286 ≤ u) :
    let n := u*(64*u-31)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) :=
  tile_weight16_residue h hc (by omega) (Tile.W16.fits _ (by omega))

theorem tile_weight16_prime_power (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e%4 = 3) (hm : 39*((7*((p^e-1)/2))%16) ≤ (p^e-1)/2) :
    let q := p^e
    let n := (q+1)/4*((q-1)*16+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      ((4*n-3)%9 = 3 ∨ (4*n-3)%9 = 6 → KTwo.IsRamsey n (4*n-3)) := by
  have s : Tile.Plane.Possible 16 ((p^e-1)*16+1) := by
    rw [show (p^e-1)*16+1 = (p^e-1)/2*(2*16)+1 by omega]
    exact Tile.W16.many _ (by omega) hm
  obtain ⟨b,k⟩ := Tile.Plane.field_lift p e hp he hq (by decide) s
  exact ⟨b,Tile.Plane.Possible.bip_field p e hp he hq s,k⟩

/-- Ten unbounded sequences of even parameters at one common prime. -/
theorem tile_ten_joint_powers (r j : ℕ)
    (hr : r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 8 ∨ r = 9 ∨ r = 13 ∨ r = 16 ∨
      r = 17 ∨ r = 25 ∨ r = 29) :
    let q := 1171^(2*j+1)
    let n := (q+1)/4*((q-1)*r+1)+1
    j < n ∧ Even n ∧ IsBookRamsey (n-2) n (4*n-3) ∧ KTwo.IsRamsey n (4*n-3) ∧
      Bip.IsRamsey n (4*n-3) := by
  by_cases sixteen : r = 16
  · subst r
    let q := 1171^(2*j+1)
    let n := (q+1)/4*((q-1)*16+1)+1
    have eq : q%72 = 19 := by
      unfold q
      rw [pow_add,pow_mul,pow_one,Nat.mul_mod,Nat.pow_mod (1171^2),
        show 1171^2%72 = 1 by decide, one_pow]
      decide
    have geq : 1171 ≤ q := by
      unfold q
      rw [pow_succ]
      simpa using Nat.mul_le_mul_right 1171 (show 1 ≤ 1171^(2*j) from Nat.succ_le_of_lt (pow_pos (by decide) _))
    have big : j < q := lt_of_le_of_lt (by omega : j ≤ 2*j+1)
      (Nat.lt_pow_self (by decide : 1 < 1171))
    have ge : (q-1)*16+1 ≤ (q+1)/4*((q-1)*16+1) := by
      simpa using Nat.mul_le_mul_right ((q-1)*16+1) (show 1 ≤ (q+1)/4 by omega)
    have ev : Even n := by
      unfold n
      rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, show ((q+1)/4)%2 = 1 by omega,
        show ((q-1)*16+1)%2 = 1 by omega]
    have mod9 : (4*n-3)%9 = 3 := by
      have shape : 4*n-3 = (q+1)*((q-1)*16+1)+1 := by
        unfold n
        rw [Nat.mul_add, ← mul_assoc, show 4*((q+1)/4) = q+1 by omega]
        omega
      rw [shape, Nat.add_mod, Nat.mul_mod, show (q+1)%9 = 2 by omega,
        show ((q-1)*16+1)%9 = 1 by omega]
    obtain ⟨b,t,k⟩ := tile_weight16_prime_power 1171 (2*j+1) (by decide +kernel)
      (by omega) (by change q%4=3; omega)
      (Tile.W16.fits _ (by change 570 ≤ (q-1)/2; omega))
    exact ⟨show j < n by unfold n; omega,ev,b,k (Or.inl mod9),t⟩
  · exact tile_nine_joint_powers r j (by omega)

theorem triple_438324 : IsBookRamsey 438322 438324 1753293 ∧
    KTwo.IsRamsey 438324 1753293 ∧ Bip.IsRamsey 438324 1753293 := by
  obtain ⟨b,t,k⟩ := tile_weight16_prime_power 331 1 (by decide +kernel)
    (by decide) (by decide) (by decide)
  exact ⟨b,k (by decide),t⟩

theorem value_438322_438324 : IsBookRamsey 438322 438324 1753293 := triple_438324.1

end Book
