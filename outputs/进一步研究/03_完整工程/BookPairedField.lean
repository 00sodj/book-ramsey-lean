import BookRamsey
import BookPaired
import BookOrdinary
import BookBipartite

/-! ## PairedInverse -/

/-!
# Relabelling paired coordinates

All fixed-point-free involutions on finite sets of the same size are
conjugate. We label the earlier element of each orbit by false.
-/

namespace Book.Paired

variable {X Y : Type} [Fintype X] [Fintype Y] {σ : X → X} {τ : Y → Y}

def flip {T : Type} (i : T × Bool) : T × Bool := (i.1,!i.2)

theorem pairs (p : Function.Involutive σ) (free : ∀ x, σ x ≠ x) :
    ∃ (T : Type) (_ : Fintype T) (e : T × Bool ≃ X), ∀ i, e (flip i) = σ (e i) := by
  classical
  let o := Fintype.equivFin X
  let T := {i : X // o i < o (σ i)}
  let f (a : T × Bool) : X := if a.2 then σ a.1.val else a.1.val
  have e : ∀ i, f (flip i) = σ (f i) := by
    rintro ⟨i,b⟩
    cases b <;> simp [f,flip,p i.val]
  have dis (i j : T) : σ i.val ≠ j.val := by
    intro h
    have a := i.property
    have b := j.property
    rw [← h,p] at b
    exact lt_asymm a b
  refine ⟨T,inferInstance,Equiv.ofBijective f ⟨?_,?_⟩,e⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    cases b <;> cases c <;> simp only [f,Bool.false_eq_true,↓reduceIte] at eq
    · rw [Subtype.ext eq]
    · exact (dis j i eq.symm).elim
    · exact (dis i j eq).elim
    · rw [Subtype.ext (p.injective eq)]
  · intro i
    rcases lt_or_gt_of_ne (o.injective.ne (free i)) with h|h
    · exact ⟨(⟨σ i,by rw [p]; exact h⟩,true),p i⟩
    · exact ⟨(⟨i,h⟩,false),rfl⟩

theorem conjugate (p : Function.Involutive σ) (s : ∀ x, σ x ≠ x)
    (q : Function.Involutive τ) (t : ∀ x, τ x ≠ x)
    (size : Fintype.card X = Fintype.card Y) :
    ∃ e : X ≃ Y, ∀ i, e (σ i) = τ (e i) := by
  obtain ⟨S,iS,a,ha⟩ := pairs p s
  obtain ⟨T,iT,b,hb⟩ := pairs q t
  have v := Fintype.card_congr a
  have w := Fintype.card_congr b
  simp only [Fintype.card_prod,Fintype.card_bool] at v w
  let d : S ≃ T := Fintype.equivOfCardEq (by omega)
  let h := Equiv.prodCongr d (Equiv.refl Bool)
  refine ⟨a.symm.trans (h.trans b),fun i => ?_⟩
  obtain ⟨z,rfl⟩ := a.surjective i
  rw [← ha]
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact hb (h z)

variable [DecidableEq X] [DecidableEq Y]

theorem outer_of_map {C : Y → Y → ℤ} {g : Extra X → Extra X} {v : Y → Y}
    (e : Extra X ≃ Y) (m : ∀ i, e (g i) = v (e i))
    (c : Weight ((Fintype.card Y:ℤ)-1) C)
    (z : ∀ i, C i (v i) = 0) (s : ∀ i j, v i ≠ j → Sign (C i j)) :
    Outer (fun i j => C (e i) (e j)) g := by
  have sz := Fintype.card_congr e
  simp [Extra] at sz
  have r : (Fintype.card Y:ℤ)-1 = (Fintype.card X:ℤ)+1 := by omega
  rw [r] at c
  refine ⟨c.relabel e,fun i => ?_,fun i j h => s _ _ ?_⟩
  · rw [m,z]
  · rw [← m]
    exact e.injective.ne h

end Book.Paired

/-! ## PairedField -/

/-!
# The two outer inputs over a field

Negation permutes the rows of the bordered Paley matrix, with precisely
two fixed points on the projective line. A signed inversion with
a nonsquare multiplier supplies the input with no fixed points.
-/

namespace Book.Paired

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F] [Fintype F]
  [DecidableEq F] {σ τ : X → X} {K : X → X → ℤ}

theorem moving (p : Function.Involutive τ) (f : ∀ x, τ x ≠ x)
    (hq : Fintype.card F % 4 = 1) (size : Fintype.card X + 1 = Fintype.card F) :
    ∃ V, Outer V (swapTwo τ) := by
  obtain ⟨r⟩ := Amicable.paley_mirror hq
  have free (i) : r.rev i ≠ i := by
    intro e
    have a := r.opposite i
    rw [e] at a
    rcases r.sign i with z | z <;> omega
  have d : Function.Involutive (swapTwo τ) := by
    rintro (b|x)
    · simp [swapTwo]
    · simp [swapTwo,p x]
  have a (i) : swapTwo τ i ≠ i := by
    rcases i with b | x
    · cases b <;> simp [swapTwo]
    · simpa only [swapTwo,ne_eq,Sum.inr.injEq] using f x
  obtain ⟨e,m⟩ := conjugate d a r.inv free (by simp [Extra]; omega)
  refine ⟨_,outer_of_map e m (show Weight _ r.D from ⟨r.D_symm,r.D_dot⟩) ?_ ?_⟩
  · intro i
    simp [Amicable.Mirror.D,r.border.diag]
  · intro i j ne
    rcases r.support i j with h|h
    · simp [Amicable.Mirror.J,ne,Sign] at h
    · exact h.2

def negMap : Option F → Option F := Option.map Neg.neg

omit [Fintype F] [DecidableEq F] in
theorem negInv : Function.Involutive (negMap (F := F)) := by
  rintro (_|i) <;> simp [negMap]

omit [DecidableEq X] [DecidableEq F] in
theorem two_points (p : Function.Involutive σ) (f : ∀ x, σ x ≠ x)
    (hq : Fintype.card F % 4 = 1) (size : Fintype.card X + 1 = Fintype.card F) :
    ∃ e : Extra X ≃ Option F, ∀ i, e (fixTwo σ i) = negMap (e i) := by
  classical
  have hc : ringChar F ≠ 2 := by rw [Ne, FiniteField.even_card_iff_char_two]; omega
  let Y := {x : F // x ≠ 0}
  let g (y : Y) : Y := ⟨-y.val,neg_ne_zero.mpr y.property⟩
  have b : Function.Involutive g := fun i => Subtype.ext (neg_neg _)
  have t (i) : g i ≠ i := by
    intro h
    have n : -i.val=i.val := congrArg Subtype.val h
    apply mul_ne_zero (PS.two_ne hc) i.property
    rw [two_mul]
    exact (congrArg (· + i.val) n.symm).trans (neg_add_cancel i.val)
  have sz : Fintype.card X = Fintype.card Y := by
    unfold Y
    rw [Fintype.card_subtype_compl (p := fun x : F => x = 0)]
    simp; omega
  obtain ⟨r,z⟩ := conjugate p f b t sz
  let k : Extra X → Option F
    | .inl false => none
    | .inl true => some 0
    | .inr x => some (r x).val
  refine ⟨Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩),?_⟩
  · have n (x) : (r x).val ≠ 0 := (r x).property
    rintro ((_|_)|i) ((_|_)|j) h <;> simp [k,n,Ne.symm (n _)] at h ⊢
    exact r.injective (Subtype.ext h)
  · simp [Extra]; omega
  · change ∀ i, k (fixTwo σ i) = negMap (k i)
    rintro ((_|_)|x) <;> simp [fixTwo,k,negMap,z,g]

theorem stationary (p : Function.Involutive σ) (f : ∀ x, σ x ≠ x)
    (hq : Fintype.card F % 4 = 1) (size : Fintype.card X + 1 = Fintype.card F) :
    ∃ C, Outer C (fixTwo σ) := by
  obtain ⟨r⟩ := Amicable.paley_mirror hq
  obtain ⟨e,m⟩ := two_points p f hq size
  let A (i j : Option F) := Board.border paley (negMap i) j
  have w : Weight ((Fintype.card (Option F):ℤ)-1) A := by
    constructor
    · rintro (_ | i) (_ | j) <;> simp [A,Board.border,negMap,paley]
      rw [show -i-j = -j-i by ring]
    · intro i j
      exact (r.border_dot (negMap i) (negMap j)).trans (by
        simp only [negInv.injective.eq_iff])
  exact ⟨_,outer_of_map e m w (fun i => r.border.diag _) (fun i j => r.border.valid.2 _ _)⟩

theorem over_field (c : Compatible K σ τ) (s : ∀ x, σ x ≠ x) (t : ∀ x, τ x ≠ x)
    (hq : Fintype.card F % 4 = 1) (size : Fintype.card X + 1 = Fintype.card F) :
    KTwo.Offset.Order (Fintype.card F) := by
  obtain ⟨C,u⟩ := stationary c.left s hq size
  obtain ⟨V,v⟩ := moving c.right t hq size
  exact order u v c size

theorem prime_power (c : Compatible K σ τ) (s : ∀ x, σ x ≠ x) (t : ∀ x, τ x ≠ x)
    (p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
    (hq : p^e % 4 = 1) (size : Fintype.card X + 1 = p^e) : KTwo.Offset.Order (p^e) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have sz : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he]
  rw [← sz] at hq size ⊢
  exact over_field c s t hq size

end Book.Paired

/-! ## PairedGolay -/

/-!
# The periodic Golay input

The two signs at every group element form the first pair of blocks
of a Hadamard matrix. Translating the group by any involution gives
the two fixed-point-free permutations needed in the construction.
-/

namespace Book.Paired.Golay
open Double Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {A B : G → ℤ}

structure Pair (A B : G → ℤ) : Prop where
  left : ∀ z, Sign (A z)
  right : ∀ z, Sign (B z)
  vanish : ∀ z, z ≠ 0 → corr A B z = 0

private theorem mixed (A B : G → ℤ) (x y : G) :
    dot (K A B) (false,x) (true,y) = 0 := by
  unfold dot
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ z, B (z-x) * -A (y-z)) + (∑ z, A (z-x) * B (y-z)) = 0
  rw [← Equiv.sum_comp (Equiv.subLeft (x+y)) (fun z => B (z-x) * -A (y-z)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro z _
  change B (x+y-z-x) * -A (y-(x+y-z)) + _ = 0
  rw [show x+y-z-x = y-z by abel, show y-(x+y-z) = z-x by abel]
  ring

theorem Pair.orth (u : Pair A B)
    (p q : Bool × G) (hpq : p ≠ q) :
    dot (K A B) p q = 0 := by
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  cases i <;> cases j
  · have hn : x ≠ y := by simpa using hpq
    suffices dot (K A B) (false,x) (false,y) = corr A B (x-y) by
      rw [this]
      exact u.vanish _ (sub_ne_zero.mpr hn)
    unfold dot corr
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
      ← Equiv.sum_comp (Equiv.subRight x) (fun z => A z * A (z+(x-y)) + B z * B (z+(x-y)))]
    apply Finset.sum_congr rfl
    intro z _
    change B (z-x) * B (z-y) + A (z-x) * A (z-y) =
      A (z-x) * A (z-x+(x-y)) + B (z-x) * B (z-x+(x-y))
    rw [show z-x+(x-y) = z-y by abel, add_comm]
  · exact (mixed A B x y)
  · have he : dot (K A B) (true,x) (false,y) = dot (K A B) (false,y) (true,x) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    exact (he.trans (mixed A B y x))
  · have hn : x ≠ y := by simpa using hpq
    suffices dot (K A B) (true,x) (true,y) = corr A B (y-x) by
      rw [this]
      exact u.vanish _ (sub_ne_zero.mpr hn.symm)
    unfold dot corr
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
      ← Equiv.sum_comp (Equiv.subLeft x) (fun z => A z * A (z+(y-x)) + B z * B (z+(y-x)))]
    apply Finset.sum_congr rfl
    intro z _
    change -A (x-z) * -A (y-z) + B (x-z) * B (y-z) =
      A (x-z) * A (x-z+(y-x)) + B (x-z) * B (x-z+(y-x))
    rw [show x-z+(y-x) = y-z by abel, neg_mul_neg]

def shift (d : G) (x : Bool × G) := (x.1,x.2+d)

omit [Fintype G] in
theorem free {d : G} (h : d ≠ 0) (x : Bool × G) : shift d x ≠ x := by
  rcases x with ⟨b,x⟩
  simp [shift,h]

omit [Fintype G] in
theorem involution {d : G} (h : d+d = 0) : Function.Involutive (shift d) := by
  intro i
  simp [shift,add_assoc,h]

theorem Pair.input (u : Pair A B) (d : G) (hd : d+d=0) :
    Compatible (K A B) (shift d) (shift d) := by
  have eq (x y : G) : x-(y+d) = x+d-y := by
    have t : -d = d := neg_eq_of_add_eq_zero_left hd
    rw [sub_add_eq_sub_sub,sub_eq_add_neg (x-y),t]
    abel
  refine ⟨⟨?_,u.orth⟩,involution hd,involution hd,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j
    · exact u.left _
    · exact u.right _
    · exact u.right _
    · rcases u.left (x-y) with h | h <;> simp [K,h,Sign]
  · rintro ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j <;> simp [K,shift,eq]

open PackedPair in
theorem cyclic {n x y a b : ℕ} [NeZero n] (small : n < 65535)
    (p : ValidWord x n a) (q : ValidWord y n b)
    (test : ∀ d : Fin n, d ≠ 0 → dist x n d.val + dist y n d.val = n) :
    Pair (G := Fin n) (symbol x) (symbol y) := by
  refine ⟨signs p,signs q,fun d hd => ?_⟩
  rw [Double.corr,sum_add_distrib,PackedPair.corr p small,PackedPair.corr q small]
  have := test d hd
  omega

end Book.Paired.Golay
