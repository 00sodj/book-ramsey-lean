import BookRamsey
import BookBipartite
import BookBipOdd

/-! ## BipPackets -/

/-!
# Signed arrays on groups, with independent copies and no distinguished cell

At every group element there is one signed edge from a source label to a
target label. Edges sharing a target pair off with opposite products at the
same displacement and with the same two sources. We impose the dual condition
for the opposite direction. Every label occurs the same number of times.

Taking copies indexed by another finite group gives one label for each of
the nonconstant rows of a normalized Hadamard matrix.
-/

namespace Book.BipPackets
open Finset WalshShift

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I]

def Paired (i j : G → I) (s : G → ℤ) (m : G → G → G) : Prop :=
  ∀ d e, d ≠ e → j d = j e →
    let t := m d e
    let u := t - d + e
    i t = i d ∧ i u = i e ∧ j t = j u ∧ s t * s u = -(s d * s e) ∧ m t u = d

def Regular [DecidableEq I] (i : G → I) (w : ℕ) : Prop :=
  ∀ k : I, (∑ x, if i x = k then (1 : ℤ) else 0) = (w : ℤ)

omit [AddCommGroup G] in
theorem count [DecidableEq I] {i : G → I} {w : ℕ} (h : Regular i w) (f : I → ℤ) :
    ∑ x, f (i x) = (w : ℤ) * ∑ k, f k := by
  unfold Regular at h
  have e (x : G) : f (i x) = ∑ k, (if i x = k then (1 : ℤ) else 0) * f k := by
    simp [ite_mul]
  calc
    _ = ∑ x, ∑ k, (if i x = k then (1 : ℤ) else 0) * f k := sum_congr rfl fun x _ => e x
    _ = _ := by rw [sum_comm]; simp only [← sum_mul, h, mul_sum]

variable {X J : Type} [Fintype X] [Fintype J] [AddCommGroup J]

private def label (i : G → I) (x : J × G) : J × I := (x.1, i x.2)
private def pair (m : G → G → G) (x y : J × G) := (x.1, m x.2 y.2)

private theorem one_side [DecidableEq I] {i j : G → I} {s : G → ℤ} {m : G → G → G}
    {v : J × I → X → ℤ} {w : ℕ} (h : Design.Frame v) (hs : ∀ x, Sign (s x))
    (r : Regular i w) (p : Paired i j s m) :
    Rect (label i) (label j) (fun x => s x.2) (pair m) v := by
  refine ⟨fun x => hs _, h.sign, h.balanced, h.ortho, ?_, ?_⟩
  · intro x y ne
    have e (z : J) :
        (∑ d : G, v (z,i d) x * v (z,i d) y) =
        (w : ℤ) * ∑ k, v (z,k) x * v (z,k) y :=
      count r (fun k => v (z,k) x * v (z,k) y)
    have eq : (∑ d : J × G, v (label i d) x * v (label i d) y) =
        (w : ℤ) * ∑ k, v k x * v k y := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
      exact sum_congr rfl fun z _ => e z
    rw [eq, h.dual x y ne]
    simp
  · rintro ⟨a,d⟩ ⟨b,e⟩ ne eq
    obtain ⟨rfl,t⟩ := Prod.mk.inj eq
    obtain ⟨f,g,c,u,l⟩ := p d e (fun z => ne (by rw [z])) t
    simp only [pair,label,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,sub_self,
      zero_add,f,g,c,u,l,and_self]

theorem lift [DecidableEq I] {i j : G → I} {s : G → ℤ} {m k : G → G → G}
    {w : ℕ} (hs : ∀ x, Sign (s x)) (ri : Regular i w) (rj : Regular j w)
    (left : Paired i j s m) (right : Paired j i s k)
    {H : X → X → ℤ} (had : Design.Hadamard H)
    (d : ℕ) [NeZero d] (hc : d * Fintype.card I + 1 = Fintype.card X)
    {n : ℕ} (hn : 2 ≤ n) (size : d * Fintype.card G * Fintype.card X + 4 = 4*n) :
    Bip.IsRamsey n (4*n-3) := by
  classical
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let e : Fin d × I ≃ ↥((univ : Finset X).erase p) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ]
    omega)
  have b := Design.frame had p
  have v : Design.Frame (fun i => Design.normalize H p (e i)) := by
    refine ⟨fun i => b.sign (e i),fun i => b.balanced (e i),
      fun i j ne => b.ortho (e i) (e j) (fun t => ne (e.injective t)),?_⟩
    intro x y ne
    rw [Equiv.sum_comp e (fun t => Design.normalize H p t x * Design.normalize H p t y)]
    exact b.dual x y ne
  apply Rect.both (one_side v hs ri left) (one_side v hs rj right) hn
  rw [Fintype.card_prod,Fintype.card_fin,size]

end Book.BipPackets

/-! ## BipEleven -/

/-!
# An array with eleven labels and weight nine

The 99 positions form C11 × C3 × C3. The two four-bit tables contain the
source and target labels, with one additional bit per position for the sign.
The partner of a pair is encoded by its first position. The second position
is then forced by the displacement. For each first position the table has
nine slots, accessed by the local index of the second edge at the shared end.

Only these small finite identities are checked computationally. The passage
to the two Gram bounds works for arbitrary copies of the array.
-/

namespace Book.BipPackets.Eleven
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

abbrev Pos := Fin 11 × Fin 3 × Fin 3

def idx (x : Pos) : ℕ := 9*x.1.val + 3*x.2.1.val + x.2.2.val
def pos (z : ℕ) : Pos := (Fin.ofNat 11 (z/9), Fin.ofNat 3 (z/3), Fin.ofNat 3 z)
private def nibble (n : ℕ) (x : Pos) : ℕ := (n >>> (4*idx x)) % 16

def src (x : Pos) : Fin 11 := Fin.ofNat 11 (nibble 0xaa2aa2222765565755477477272181288288536656636144446146111081081833853353990990000a7aa7a0a0499399934 x)
def dst (x : Pos) : Fin 11 := Fin.ofNat 11 (nibble 0x992992222685585655377377070282188188356636656044447047111261261733743343aa0aa0000a8aa8a1a1599499945 x)
def sg (x : Pos) : ℤ := if Nat.testBit 0x5591e40040817198e0b9bd0d8 (idx x) then -1 else 1

private def readMate (r t : ℕ) (x y : Pos) : Pos :=
  pos ((t >>> (8*(9*idx x + nibble r y))) % 256)

def fwd := readMate 0x878657654888776754887765847362854732636554322687653542654113002143032120874653210413201100143121000 0xf110e615f615e5e11000c0f5e625f625f005d5b5c5a484a5d5a0e11000c5e615e62610f0c0e00625f615f6241005b5c6044444a605d60005b5b5a4448485d605c005c415a4a4a4460484a005b5c6048004f534e534e53104b003c55553b5530383b00565456515154521f57005157543a3a1c523c0058583b582d30301c52005657573e1f3e4f00590d591059104e3e3a5100541f1c56571f525756003a571c3e00313132084d4d3433004c5349594c494c494b004b4c4b5959530d34003432082e5031504b49004f4e494f494f4e4c4e004e0d10590d005a4160445b415d5b104f0d4c004f4c4f4c5a004160445c5a415c2f2b452a45002c273543400042433f4043402f2c2447472b002735005a5d5d41415c484a40462500402846404625283f3f003f4628235d004a485b44444a48464323204600434643232342424642002820515400523a1f543a1c372137011e001e221b3639003958365539362d58380038393855581c1f52003e563e51563c363836003c3b363c2d583b393b003b2d303d1b1d013d21002221393c303c2d39003c392c2b00272f2f47452c0032332e4d084d005031002e34320808325031330034004d502e332e323300505000004d2d552d552d0036583845472a00352b242435343308310000004d323038303b30360055384535002a4724272a3547352a004524272f2a27472c2b002f242b2c2614151526090b0018423f25422520250043242a2b2c350024454729291212131413180023202842282028430045272b2c272a002f2f20422025203f3f00403d371e1d001b1e1d213705053d1d0037221b233f2325232528400057543a1c1c00513e5205053d22013d00221b01012237051b2200211f513a561f54003e52013d05371d1e212200000707031719161916060004061a161a1717090b121500291314260406000419161a161907030300171a17191a2929180b12001314120b29260915180013132609260b1518140014262609181515090b000e0f0a0f0061620a5f534b0d0d590d530049110c110a62000a615e0a0c110c5f0a005e62534b10104b104e49000e0a0e0f0a5e5f00611814091509291300120f110c0e110f0e0c001813120b0b291412000034330033504d002e06040602001a1a02160307020719000219171e01011e21211b001d03020307170200171902040604021616001a0706040307060403001d1b051d053d371e0031082e082e34313200
def rev := readMate 0x878657654888776754865743322887176054386524372665431520432831720165014302876655432413201100143121000 0x707035f615e615e06000406625e625f5f005d5b5c5a45475d5a04060004615e625e61070303005f625f616226005b5c60292947605d60005b5b5a2945455d605c005c265a474729604547005b5c6045003c533b533b532838004655425510553f4200565456513d52545157005157545237080846005842580d5810103d52005657373708573c005925592859283b000851005457563d3737525756003d3d570000211e1b3a4d4d223e494c004c4e494b4c49302d4b004b4f4b30231e0050213a1d50223e4f492d49004f30494f23234e4f4e004e30202f13481548001418354c4f234f204c004f4c2f14124a4a13001835005a2660265d5b295b0058435540434043405a0026605a265c295c412c242441090b002a3f00404246404640463f3f003f435558580d44442a2a2b2c2b2700100d4600434643464342424342000d10580d213a4d3a500022211b0054085751510000523936003953365939365325380038393859593e1b1d3e1d22004d50363c3836003c3b363c59253b393b003b25285100080054545600523c39283c2539003c39141300184a48142f2f052e00323331311f1f010131002e34321f321c1f3133003405332e2e0134323300341c1c4b4e2d4e2d202d004c484a1800151535351334311f33011c00321c2023304e3020304c000b444109002b2b24274109410b2c002c242741410b27090b004424005a265c5d5d264547252559255300365338090b2a242b2c4100245d00292947455b4745282838283b36005338444427092b2c272a0020204e202d4b4b0049504d001b3e3a211e1d3e1e1d0050221b3e4d23234b232d2d30490034343301050532002e211b1d4d001d1b50223a3a1e1b1e0021224d313105012e05322e001e3a1d1e2122003e50000f110e191719161611000c0f161a171a171512002f131435484a0e11000c1619161a190f0c0e001a1719171a4a1812001314122f2f4835151800124a12354a3515181200482f121848151514130013140e0f0a0f00191a0a173f580d550d550d0040110c110a1a000a19160a0c110c170a00161a3f55103f10421040000e0a0e0f0a16170019272c442b092a09002a0f110c0e110f0e0c00272b442c240b0b2a003d375654005600005206040602006262025e03070207610002615f1c1f011f34011c0032030203075f02005f6102040604025e5e00620706040307060403001f1c05330531332e00373d3d080837515200

theorem signs (x : Pos) : Sign (sg x) := by unfold sg Sign; split <;> simp

theorem count_src : Regular src 9 := by unfold Regular; decide +kernel
theorem count_dst : Regular dst 9 := by unfold Regular; decide +kernel
theorem forward : Paired src dst sg fwd := by unfold Paired; decide +kernel
theorem reverse : Paired dst src sg rev := by unfold Paired; decide +kernel

theorem hadamard {X : Type} [Fintype X] {H : X → X → ℤ} (h : Design.Hadamard H)
    (d : ℕ) [NeZero d] (hc : Fintype.card X = 11*d+1)
    {n : ℕ} (hn : 2 ≤ n) (size : 99*d*(11*d+1)+4 = 4*n) :
    Bip.IsRamsey n (4*n-3) := by
  refine lift signs count_src count_dst forward reverse h d ?_ hn ?_
  · rw [Fintype.card_fin,hc,mul_comm d]
  · have e : Fintype.card Pos = 99 := by simp [Pos]
    rw [e,hc,mul_comm d,size]

end Book.BipPackets.Eleven

/-! ## Bip298 -/

/-!
# A family from the eleven-label array

For q = 11^(2k+1), take d = q/11 copies and a Paley matrix of order q+1.
This supplies n = 9q(q+1)/4+1, beginning with n = 298.
-/
namespace Book.Bip

theorem eleven_power (k : ℕ) :
    let q := 11^(2*k+1)
    let n := 9*q*((q+1)/4)+1
    k < n ∧ Even n ∧ IsRamsey n (4*n-3) := by
  classical
  let q := 11^(2*k+1)
  let d := 11^(2*k)
  let u := (q+1)/4
  have he : 2*k+1 ≠ 0 := by omega
  have e : q = 11*d := by unfold q d; rw [pow_succ,mul_comm]
  have hp : 0 < d := by unfold d; positivity
  have hq : q%8 = 3 := by
    unfold q
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (11^2),show 11^2%8=1 by decide,one_pow]
    decide
  have hu : q+1 = 4*u := by unfold u; omega
  have gt : k < q := lt_of_le_of_lt (by omega : k ≤ 2*k+1)
    (Nat.lt_pow_self (by decide : 1 < (11 : ℕ)))
  have bound : q ≤ 9*q*u := by
    exact le_trans (by omega : q ≤ 9*q) (Nat.le_mul_of_pos_right _ (by omega : 0 < u))
  change k < 9*q*u+1 ∧ Even (9*q*u+1) ∧ IsRamsey (9*q*u+1) _
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.even_iff,Nat.add_mod,Nat.mul_mod (9*q),Nat.mul_mod 9 q,
      show q%2=1 by omega,show u%2=1 by omega]
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ := Fintype.ofFinite (GaloisField 11 (2*k+1))
  let _ : NeZero d := ⟨hp.ne'⟩
  have card : Fintype.card (GaloisField 11 (2*k+1)) = q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 11 (2*k+1) he]
  have h := Design.paley_hadamard (F := GaloisField 11 (2*k+1)) (by omega)
  apply BipPackets.Eleven.hadamard h d (by rw [Fintype.card_option,card,e]) (by omega)
  rw [← e,hu,show 99*d = 9*q by omega]
  ring

theorem value_298 : IsRamsey 298 1189 := (eleven_power 0).2.2

set_option maxRecDepth 9000 in
theorem through_301_except_238 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 301) (ex : n ≠ 238) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 297
  · exact through_297_except_238 n lo small ex
  have hh : 298 ≤ n := by omega
  interval_cases n
  · exact value_298
  · exact odd_through_593 299 (by decide) (by decide) (by decide)
  · exact half_prime_power 599 1 (by decide) (by decide) (by decide) (by decide)
  · exact odd_through_593 301 (by decide) (by decide) (by decide)

theorem odd_through_603 (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 603) (odd : n % 2 = 1) :
    IsRamsey n (4*n-3) := by
  by_cases small : n ≤ 593
  · exact odd_through_593 n lo small odd
  by_cases last : n = 603
  · subst n
    exact doubled_paley 3 3 7 43 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [Nat.odd_iff]; decide)
  have t := through_301_except_238 (n/2+1) (by omega) (by omega) (by omega)
  rw [show 4*(n/2+1)-3 = 4*(n/2)+1 by omega] at t
  have a := pow_two_mul (q := n/2) t (by omega) 1
  rwa [show 2^1 * (n/2) + 1 = n by omega, show 4*(2^1 * (n/2))+1 = 4*n-3 by omega] at a

end Book.Bip
