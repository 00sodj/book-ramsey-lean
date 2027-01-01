import BookRamsey
import BookTiles

/-! ## TileAdditionalSeeds -/

/-!
# Three additional signed decompositions

The two seeds at weight eight have 433 and 529 vertices. The second
uses directed differences on the additive group of the field of order
529. A third seed gives weight thirteen on 859 vertices.
-/

namespace Book.Tile.Additional
open Plane
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

-- The labels are powers of 3 and their multiples by 2 modulo 433.
def rowA433 (x : ZMod 27) : ℤ :=
  ([0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD x.val 0

def rowB433 (x : ZMod 27) : ℤ :=
  ([1,0,0,0,0,0,1,0,0,-1,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,1,0,0] : List ℤ).getD x.val 0

theorem good433 : Good 8 (weigh rowA433 rowB433) := by
  apply Seeds.cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label433 (i : Bool × ZMod 27) : ZMod 433 :=
  ([1,3,9,27,81,243,296,22,66,198,161,50,150,17,51,153,26,78,234,269,374,256,335,139,417,385,289,
    2,6,18,54,162,53,159,44,132,396,322,100,300,34,102,306,52,156,35,105,315,79,237,278,401,337,145] : List (ZMod 433)).getD (i.2.val + if i.1 then 27 else 0) 0

/-- Initial vertices of all directed differences, packed in 6-bit fields. -/
def src433 (d : ZMod 433) : Bool × ZMod 27 :=
  let w : ℕ := 0x1b81c9f3857a1da9aa0837462889e418890a43adea04ae82c0b72a570091a23b59f5ac46669a9c258c429f55446e1990cd8f5d1178ca973c4c5db3585f8eea655c5b97b268a9d70315581af3bac733b13a8a7d880d04cc0a1c91d74238483c235ba14a1a01bd46b327c588569fca764c9cf3ea0cac5a8660e59094c53332ce720b565a1bd5c9b49e32f20f1cc4da15e1312ce260912c9b56ed4b39274a7f1b4d26cad3518c554196450f2c9459e491b4969b69a8a51a0984913cef8f3a9e566c1760a7c6bd3bef49846eb522a75008c472a3c06cc0313e3375996a475dd8429e7b16174aa5bc352d0b4756c348a4b65d14aabac97cb1968019d9d3185e60e0990882cdb20c5d1cb13021150a730212c1809344866495289dbc9bae4114c338b3b4a1c995a42055864a48140cdd047adc0d06d104791cb50373941807c860908cf90604e000
  let z := (w >>> (6*d.val))%64
  (decide (27 ≤ z), (z : ZMod 27))

theorem seed433 : Many 8 27 := by
  let e : Bool × ZMod 27 ↪ ZMod 433 := ⟨label433, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 433, ZMod 433, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good433 e src433 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

-- The labels are elements of the additive group of the field of order 529.
def rowA529 (x : ZMod 33) : ℤ :=
  ([0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] : List ℤ).getD x.val 0

def rowB529 (x : ZMod 33) : ℤ :=
  ([0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,1,0,0,-1] : List ℤ).getD x.val 0

theorem good529 : Good 8 (weigh rowA529 rowB529) := by
  apply Seeds.cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label529 (i : Bool × ZMod 33) : ZMod 23 × ZMod 23 :=
  ([(0,1),(4,19),(21,19),(0,3),(12,11),(17,11),(0,9),(13,10),(5,10),(0,4),(16,7),(15,7),(0,12),(2,21),(22,21),(0,13),(6,17),(20,17),(0,16),(18,5),(14,5),(0,2),(8,15),(19,15),(0,6),(1,22),(11,22),(0,18),(3,20),(10,20),(0,8),(9,14),(7,14),
    (1,0),(15,18),(21,14),(3,0),(22,8),(17,19),(9,0),(20,1),(5,11),(4,0),(14,3),(15,10),(12,0),(19,9),(22,7),(13,0),(11,4),(20,21),(16,0),(10,12),(14,17),(2,0),(7,13),(19,5),(6,0),(21,16),(11,15),(18,0),(17,2),(10,22),(8,0),(5,6),(7,20)] : List (ZMod 23 × ZMod 23)).getD (i.2.val + if i.1 then 33 else 0) 0

def src529 (d : ZMod 23 × ZMod 23) : Bool × ZMod 33 :=
  let w : ℕ := 0x3634a858e1ec48920e6d8223ec5d80040c48d0ec122a6e389bf4a817822a0cba53014f060270e0f4851f392a0ce8a0ab4f061ccc6114a4090114d1a3330e45bf74ac602341c93336e8b14208c8170625cb968a53935ca54a92ee0bbc3e594a83e392a2529c1084ec802d0a25d18084431f2c68fa1504941b4efe08e82f580a82ce03a56947162d060c15e342bf4e307ad5c8053310b824070002171638c1c3c19688505d8138200abc1210c111a19b37403db8d28d85ad60a09be14f1f077a889be04f9d3e6e2df2c78b5dbb8081dbb109438420eda295441cba76dc4390a5cd9d26f05261c549a16c69e9e0cb9e8c1e65e290020889346189e2d010241e59c927e74e0d80fe03374d410214d45316a91a9f6ad51a702d0d2e66b163c58adb9a02b1d9154694167e9588158b0caa68f16002a0cca11689014047c627207492236650a65698a133901b244c51ca616998904cd4e25449061d0af408b369150756d4a1506255b0027841954e1c221a99b3454f5c04709db8570742816235c366e803a16490bbd641d732647d5b040c991c82c58233285b2346891917a8d1ae6501410664440d32842215ebd42f7cd1f9408bd6af5c757ba5670e995a3c192301831e1854d983678909000c4951e00600
  let z := (w >>> (7*(23*d.1.val+d.2.val)))%128
  (decide (33 ≤ z), (z : ZMod 33))

theorem seed529 : Many 8 33 := by
  let e : Bool × ZMod 33 ↪ ZMod 23 × ZMod 23 :=
    ⟨label529, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 23 × ZMod 23, ZMod 23 × ZMod 23, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good529 e src529 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

-- The labels are powers of 20 and their multiples by 8 modulo 859.
def rowA859 (x : ZMod 33) : ℤ :=
  ([0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] : List ℤ).getD x.val 0

def rowB859 (x : ZMod 33) : ℤ :=
  ([0,-1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,0,1,-1,0,0,0,0,-1,0,1,1,0,-1,0] : List ℤ).getD x.val 0

theorem good859 : Good 13 (weigh rowA859 rowB859) := by
  apply Seeds.cyclic_good
  · decide +kernel
  · decide +kernel
  · unfold Sign
    decide +kernel
  · unfold Sign
    decide +kernel
  · decide +kernel

def label859 (i : Bool × ZMod 33) : ZMod 859 :=
  ([1,20,400,269,226,225,205,664,395,169,803,598,793,398,229,285,546,612,214,844,559,13,260,46,61,361,348,88,42,840,479,131,43,
    8,160,623,434,90,82,781,158,583,493,411,489,331,607,114,562,73,601,853,739,177,104,362,368,488,311,207,704,336,707,396,189,344] : List (ZMod 859)).getD (i.2.val + if i.1 then 33 else 0) 0

/-- Initial vertices of all directed differences, packed in 7-bit fields. -/
def src859 (d : ZMod 859) : Bool × ZMod 33 :=
  let w : ℕ := 0x11db00445c384ab96093465b98567c2810a9852152497b10c94cb104212200a48124781d0034a18d865c108bd2e409321e41b086271b1304148853c3940e62d50c17695609061d5166ce9d093ed54ac62e57aa1ea153824bd6b6742de3d700c59e20bd9866a8a0b6721591f2e515b45cbe0822455a9e3a7d3417249d1e08a9da24c9082b4400cc11cdd6224cf982060ecbbf3c35f8702a12016ae4b035e615a732a4603808cd0d6adce0c06510385a448215829dbf80906021f04b102214239144d4ba502443f724838508a8d08500069d36cd59335017167a55d1f66005a10265bae3441cbb54e8b0b741d6953cedbac5c98099704499f1a4cf8b5a54f0824f59a00ed54b632dd8050821e3342f813e7c5450a6404e18582572b8219c020e99d3164c093d829519c40c9bbc481569d3cdd6a53afdfb878e56410c75da336ad79978298be6ac59b27ee949504dc6271c6d3ad480c6b404b918c448c8940c51ea56c2410a382e0af387123f2e5d1a84e0df1170a4d2f5875598209d40a803df191619cac3a05cac603202a7ecd194203140744482231a389213485a17142183c1aace8154186010878a077ac123d66b8ba92cf0f3c267cf9a2a710391674a9f544da253204b30603c8a100d070364748bd6271a01363df0964a580f72b0a087e9469420352a74e58c180e3da385c510276d014a074f0a2f7cc169b4cc83ad246c63b64604205accb8e141079b34d9b232305732686119b2a6453664248be64891a744bcb336690996122450c36651a906850bf5a5cfb180a429d800058f0f0559f12f1bb116f849376a12004cb86b51639a0c4a99d0078589be541073a1cd0e0d680882700b433180edf212cfc78c2a60d267a2589a0c299bc8281a26064899e223d2274279b3826110184ad002470e51161c2d53b0038aaf0620c401a0441d1aa8da04c142016aad4c04aaca9f0631b00506d12b504113d4e70e957a5d60e20895331ec1a945071117080118710ddac04209bb838b4c352e6e014269cc0600ed7882e68d3d50785a632dd73f2818280
  let z := (w >>> (7*d.val))%128
  (decide (33 ≤ z), (z : ZMod 33))

theorem seed859 : Many 13 33 := by
  let e : Bool × ZMod 33 ↪ ZMod 859 := ⟨label859, by unfold Function.Injective; decide +kernel⟩
  refine ⟨ZMod 859, ZMod 859, inferInstance, inferInstance, _, by simp,
    cyclic_inverse (by decide) good859 e src859 ?_ ?_⟩
  · unfold e
    decide +kernel
  · unfold e
    decide +kernel

end Book.Tile.Additional

/-! ## TileImproved -/

/-!
# Smaller thresholds for weights eight and thirteen

Use the new cyclic seeds in residue classes modulo 8 and modulo 7.
Only odd m = 2u−1 are required. The seeds cover them for u ≥ 14
at weight 8, and for u ≥ 28 at weight 13. Four examples use
Hadamard orders 68, 84, 100, 116. The last one is a Williamson
array built from four symmetric sign sequences of length 29.
-/

namespace Book.Tile.Additional
open Plane Seeds

theorem eight (m : ℕ) (hm : 27 ≤ m) (ho : m%2 = 1) : Many 8 m := by
  rcases (show m%8 = 1 ∨ m%8 = 3 ∨ m%8 = 5 ∨ m%8 = 7 by omega) with h|h|h|h
  · exact extend_by bridge8 seed129 seed529 ((m-33)/8) (by omega)
  · exact extend_by bridge8 seed129 seed433 ((m-27)/8) (by omega)
  · exact extend_by bridge8 seed129 seed337 ((m-21)/8) (by omega)
  · exact extend_by bridge8 seed129 seed241 ((m-15)/8) (by omega)

theorem thirteen (m : ℕ) (hm : 55 ≤ m) (ho : m%2 = 1) : Many 13 m := by
  have both := seed443.add seed859 bridge13
  have twice := seed443.add seed443 bridge13
  rcases (show m%7 = 0 ∨ m%7 = 1 ∨ m%7 = 2 ∨ m%7 = 3 ∨ m%7 = 4 ∨ m%7 = 5 ∨ m%7 = 6
    by omega) with h|h|h|h|h|h|h
  · exact extend_by bridge13 seed183 seed183 ((m-7)/7) (by omega)
  · exact extend_by bridge13 seed183 both ((m-50)/7) (by omega)
  · exact extend_by bridge13 seed183 (twice.add seed443 bridge13) ((m-51)/7) (by omega)
  · exact extend_by bridge13 seed183 seed443 ((m-17)/7) (by omega)
  · exact extend_by bridge13 seed183 (both.add seed443 bridge13) ((m-67)/7) (by omega)
  · exact extend_by bridge13 seed183 seed859 ((m-33)/7) (by omega)
  · exact extend_by bridge13 seed183 twice ((m-34)/7) (by omega)

def Ready (r u : ℕ) : Prop := (r = 8 ∧ 14 ≤ u) ∨ (r = 13 ∧ (u = 17 ∨ 28 ≤ u))

theorem Ready.shape {r u : ℕ} (hr : Ready r u) : Possible r ((4*u-2)*r+1) := by
  rw [show (4*u-2)*r+1 = (2*u-1)*(2*r)+1 by
    rw [← mul_assoc, show (2*u-1)*2 = 4*u-2 by omega]]
  rcases hr with ⟨rfl,h⟩ | ⟨rfl,rfl|h⟩
  · exact eight _ (by omega) (by omega)
  · exact seed859
  · exact thirteen _ (by omega) (by omega)

def Available (u : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (H : X → X → ℤ), Design.Hadamard H ∧ Fintype.card X = 4*u

theorem h68 : Available 17 := by
  let _ : Fact (Nat.Prime 67) := ⟨by decide⟩
  exact ⟨_,_,_,Design.paley_hadamard (F := ZMod 67) (by simp),by simp⟩

theorem h84 : Available 21 := by
  let _ : Fact (Nat.Prime 83) := ⟨by decide⟩
  exact ⟨_,_,_,Design.paley_hadamard (F := ZMod 83) (by simp),by simp⟩

theorem h100 : Available 25 := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ := Fintype.ofFinite (GaloisField 7 2)
  have card : Fintype.card (GaloisField 7 2) = 49 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 7 2 (by decide)]
    decide
  have c := paley_conference (F := GaloisField 7 2) (by rw [card])
  have g := KCross.twice_had (Board.border_ok c Fintype.card_pos)
  exact ⟨_,_,_,⟨g.sign,g.orth⟩,by rw [Fintype.card_prod,Fintype.card_option,Fintype.card_bool,card]⟩

open Wide

private def rows116 (i : Fin 116) : ℕ :=
  let a := 0x100000100010101000000000000010101000100000100000000
  let b := 0x1010001010001000000010000000001000000010001010001010000
  let c := 0x100010101000001010001000000000000010001010000010101000100
  let d := 0x10101000001010001000101010100010001010000010101000000
  let m := ((1 <<< 232)-1)/255
  let M := #[a,b,c,d,m-b,a,m-d,c,m-c,d,a,m-b,m-d,m-c,b,a]
  let turn := fun z : ℕ => ((z + (z <<< 232)) >>> (8*(29-i.val%29))) % (1 <<< 232)
  let w := fun j => turn (M[4*(i.val/29)+j]?.getD 0)
  w 0 + (w 1 <<< 232) + (w 2 <<< 464) + (w 3 <<< 696)

private theorem packed {n : ℕ} (w : Fin n → ℕ) (small : n < 255)
    (size : ∀ i, w i >>> (8*n) = 0)
    (bin : ∀ i j : Fin n, digit (w i) j.val ≤ 1)
    (dist : ∀ i j, i ≠ j → 2*((w i ^^^ w j)%255) = n) :
    Design.Hadamard (fun i j : Fin n => bitSign (w i) j) := by
  constructor
  · intro i j
    have := bin i j
    unfold bitSign Sign
    omega
  · intro i j e
    have a := bitSign_gram small (size i) (size j) (bin i) (bin j)
    have b := dist i j e
    change (∑ z : Fin n, bitSign (w i) z * bitSign (w j) z) = 0
    rw [a]
    omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
theorem h116 : Available 29 := by
  refine ⟨Fin 116,_,_,packed rows116 ?_ ?_ ?_ ?_,Fintype.card_fin _⟩ <;> decide +kernel

end Book.Tile.Additional

namespace Book
open Tile.Additional

/-- Sharpened ranges at the two weights, including the additional u=17 case. -/
theorem tile_improved_exact {u r : ℕ} (ha : Available u) (hr : Ready r u) :
    let n := u*((4*u-2)*r+1)+1
    IsBookRamsey (n-2) n (4*n-3) ∧ Bip.IsRamsey n (4*n-3) ∧
      (∀ m, m < 4*n-3 → ¬ KTwo.Forces m n) := by
  obtain ⟨X,_,H,h,hc⟩ := ha
  have s := hr.shape
  have hu : 0 < u := by unfold Ready at hr; omega
  have big : 6 ≤ (4*u-2)*r+1 := by
    rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
  have b := (s.lift h hu hc rfl big).1
  have t := s.bip_lift h hu hc rfl
  obtain ⟨T,C,_,_,W,hw,g⟩ := s
  exact ⟨b,t,(Tile.of_hadamard g h (by omega) (by rw [hw,hc])
    (n := u*((4*u-2)*r+1)+1) (by rw [hw,hc]; ring)).2⟩

theorem value_8992_8994 : IsBookRamsey 8992 8994 35973 :=
  (tile_improved_exact (r := 8) h68 (by unfold Ready; decide)).1

theorem value_13796_13798 : IsBookRamsey 13796 13798 55189 :=
  (tile_improved_exact (r := 8) h84 (by unfold Ready; decide)).1

theorem value_19624_19626 : IsBookRamsey 19624 19626 78501 :=
  (tile_improved_exact (r := 8) h100 (by unfold Ready; decide)).1

theorem value_14602_14604 : IsBookRamsey 14602 14604 58413 :=
  (tile_improved_exact (r := 13) h68 (by unfold Ready; decide)).1

theorem value_43006_43008 : IsBookRamsey 43006 43008 172029 :=
  (tile_improved_exact (r := 13) h116 (by unfold Ready; decide)).1

theorem triple_8994 : IsBookRamsey 8992 8994 35973 ∧ KTwo.IsRamsey 8994 35973 ∧
    Bip.IsRamsey 8994 35973 := by
  obtain ⟨b,t,k⟩ := tile_improved_exact (r := 8) h68 (by unfold Ready; decide)
  exact ⟨b,⟨KTwo.nonsquare_upper 8994 (by decide)
    (KTwo.not_two_squares (p := 7) (by decide) (by decide) (by decide) (by decide)),k⟩,t⟩

theorem triple_19626 : IsBookRamsey 19624 19626 78501 ∧ KTwo.IsRamsey 19626 78501 ∧
    Bip.IsRamsey 19626 78501 := by
  obtain ⟨b,t,k⟩ := tile_improved_exact (r := 8) h100 (by unfold Ready; decide)
  exact ⟨b,⟨KTwo.mod_three_upper 19626 (by decide) (by decide),k⟩,t⟩

theorem triple_14604 : IsBookRamsey 14602 14604 58413 ∧ KTwo.IsRamsey 14604 58413 ∧
    Bip.IsRamsey 14604 58413 := by
  obtain ⟨b,t,k⟩ := tile_improved_exact (r := 13) h68 (by unfold Ready; decide)
  exact ⟨b,⟨KTwo.mod_three_upper 14604 (by decide) (by decide),k⟩,t⟩

theorem triple_43008 : IsBookRamsey 43006 43008 172029 ∧ KTwo.IsRamsey 43008 172029 ∧
    Bip.IsRamsey 43008 172029 := by
  obtain ⟨b,t,k⟩ := tile_improved_exact (r := 13) h116 (by unfold Ready; decide)
  exact ⟨b,⟨KTwo.mod_three_upper 43008 (by decide) (by decide),k⟩,t⟩

end Book
