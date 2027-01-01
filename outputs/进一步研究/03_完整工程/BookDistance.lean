import BookRamsey
import BookDegree
import BookIncidences

/-! ## WeightDistance -/

/-!
# How many vertices distinguish two specified vertices?

Count vertices blue to p and red to q in the two possible orders.
The degree correction in the Gram matrix cancels one of the two
diagonal contributions, leaving a one-sided degree bound.
-/
namespace Book.Degree
open Finset BookPair
variable {X : Type} [Fintype X] [DecidableEq X] {c : X → X → Bool} {k : ℤ}

theorem directed (w : Window (offset c k) k) (p q : X) (e : p ≠ q) :
    let A := offset c k
    4*((sector c true p q).card:ℤ) =
      (Fintype.card X:ℤ)-2+A p p-A q q + A p q*(A p p+A q q)-dot A p q := by
  intro A
  let H := sector c true p q
  have each (i : X) : (1+A p i)*(1-A q i) =
      4*(if i ∈ H then (1:ℤ) else 0) + (if i=p then (1+A p p)*(1-A p q) else 0)
        + (if i=q then (1+A p q)*(1-A q q) else 0) := by
    by_cases t : i=p
    · subst i
      have g : A q p=A p q := w.valid.1 q p
      simp [H,mem_sector,e,g]
    by_cases u : i=q
    · subst i
      simp [H,mem_sector,e.symm]
    rw [ite_eq_right t,ite_eq_right u,show A p i=val (c p i) from tint _ _ _ _ (Ne.symm t),
      show A q i=val (c q i) from tint _ _ _ _ (Ne.symm u)]
    cases a : c p i <;> cases b : c q i <;> simp [H,mem_sector,t,u,a,b,val]
  have hi (i : X) : (1+A p i)*(1-A q i) =
      1+A p i-A q i-A p i*A q i := by ring
  have z := sum_congr (s₁ := univ) rfl (fun i _ => (hi i).symm.trans (each i))
  have su : ∑ i, A p i=2*A p p+k := w.total p
  have sv : ∑ i, A q i=2*A q q+k := w.total q
  have hd : ∑ i, A p i*A q i=dot A p q := rfl
  simp only [sum_sub_distrib,sum_add_distrib,su,sv,hd,← mul_sum,sum_ite_eq',mem_univ,ite_true,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
  change 4*(H.card:ℤ) = _
  linarith only [z]

theorem distinguish (w : Window (offset c k) k) {d : ℤ}
    (lim : ∀ i, -d ≤ offset c k i i ∧ offset c k i i ≤ d) (p q : X) (ne : p ≠ q) :
    (Fintype.card X:ℤ)-2-2*d ≤ 4*((sector c true p q).card:ℤ) := by
  rw [directed w p q ne]
  have x := lim p
  have y := lim q
  have h := w.step p q ne
  rcases w.valid.2 p q ne with z|z <;> rw [z] <;> omega

theorem moved (w : Window (offset c k) k) {d : ℤ}
    (lim : ∀ i, -d ≤ offset c k i i ∧ offset c k i i ≤ d) (f : Equiv.Perm X)
    (hc : ∀ i j, c (f i) (f j)=c i j) {p : X} (ne : p ≠ f p) :
    (Fintype.card X:ℤ)+2-2*d ≤ 2*((univ.filter fun i => f i ≠ i).card:ℤ) := by
  let T := univ.filter fun i => f i ≠ i
  let U := (T.erase p).erase (f p)
  have sub (i : X) (diff : c p i ≠ c (f p) i) (a : i ≠ p) (b : i ≠ f p) : i ∈ U := by
    have bad : f i ≠ i := by
      intro e
      have eq := hc p i
      rw [e] at eq
      exact diff eq.symm
    exact mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,bad⟩⟩⟩
  have pair : sector c true p (f p) ∪ sector c true (f p) p ⊆ U := by
    intro i hi
    rcases mem_union.mp hi with t|t
    · obtain ⟨a,b,x,y⟩ := mem_sector.mp t
      exact sub i (by simp [x,y]) a b
    obtain ⟨b,a,x,y⟩ := mem_sector.mp t
    exact sub i (by simp [x,y]) a b
  have sep : Disjoint (sector c true p (f p)) (sector c true (f p) p) := by
    apply disjoint_left.mpr
    intro i h g
    have a := (mem_sector.mp h).2.2.1
    have b := (mem_sector.mp g).2.2.2
    simp [a] at b
  have tp : p ∈ T := mem_filter.mpr ⟨mem_univ _,ne.symm⟩
  have tf : f p ∈ T.erase p := mem_erase.mpr
    ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,f.injective.ne ne.symm⟩⟩
  have card : U.card+2=T.card := by
    unfold U
    have := card_erase_add_one tp
    have h := card_erase_add_one tf
    omega
  have le := card_le_card pair
  rw [card_union_of_disjoint sep] at le
  have x := distinguish w lim p (f p) ne
  have y := distinguish w lim (f p) p ne.symm
  change _ ≤ 2*(T.card:ℤ)
  omega

end Book.Degree

/-! ## WeightMotion -/

/-!
# Endpoints at 254, 284 and 308 vertices
-/
namespace Book.Degree
open BookPair Finset
variable {X : Type} [Fintype X] [DecidableEq X] {c : X → X → Bool}

theorem sector_254 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=254)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) {p q : X} (ne : p ≠ q) :
    56 ≤ (sector c true p q).card := by
  have w : Window (offset c 1) 1 := of_avoid (a := 63) (b := 64) sym (by omega) r b
  have g := distinguish w (abs_254 sym sz r b) _ _ ne
  omega

theorem motion_254 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=254)
    (r : ¬ Contains c false 63) (b : ¬ Contains c true 64) (f : Equiv.Perm X)
    (hc : ∀ i j, c (f i) (f j)=c i j) (ne : f ≠ Equiv.refl _) :
    114 ≤ (univ.filter fun i => f i ≠ i).card := by
  have w : Window (offset c 1) 1 := of_avoid (a := 63) (b := 64) sym (by omega) r b
  have act : ∃ i, i ≠ f i := by
    by_contra! fixed
    exact ne (Equiv.ext (fun i => (fixed i).symm))
  obtain ⟨p,hp⟩ := act
  have g := moved w (abs_254 sym sz r b) f hc hp
  omega

theorem sector_284 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=284)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) {p q : X} (ne : p ≠ q) :
    63 ≤ (sector c true p q).card := by
  have w : Window (offset c 2) 2 := of_avoid (a := 70) (b := 72) sym (by omega) r b
  have g := distinguish w (abs_284 sym sz r b) _ _ ne
  omega

theorem motion_284 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=284)
    (r : ¬ Contains c false 70) (b : ¬ Contains c true 72) (f : Equiv.Perm X)
    (hc : ∀ i j, c (f i) (f j)=c i j) (ne : f ≠ Equiv.refl _) :
    128 ≤ (univ.filter fun i => f i ≠ i).card := by
  have w : Window (offset c 2) 2 := of_avoid (a := 70) (b := 72) sym (by omega) r b
  have act : ∃ i, i ≠ f i := by
    by_contra! fixed
    exact ne (Equiv.ext (fun i => (fixed i).symm))
  obtain ⟨p,hp⟩ := act
  have g := moved w (abs_284 sym sz r b) f hc hp
  omega

theorem sector_308 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=308)
    (r : ¬ Contains c false 76) (b : ¬ Contains c true 78) {p q : X} (ne : p ≠ q) :
    69 ≤ (sector c true p q).card := by
  have w : Window (offset c 2) 2 := of_avoid (a := 76) (b := 78) sym (by omega) r b
  have g := distinguish w (abs_308 sym sz r b) _ _ ne
  omega

theorem motion_308 (sym : ∀ i j, c i j=c j i) (sz : Fintype.card X=308)
    (r : ¬ Contains c false 76) (b : ¬ Contains c true 78) (f : Equiv.Perm X)
    (hc : ∀ i j, c (f i) (f j)=c i j) (ne : f ≠ Equiv.refl _) :
    140 ≤ (univ.filter fun i => f i ≠ i).card := by
  have w : Window (offset c 2) 2 := of_avoid (a := 76) (b := 78) sym (by omega) r b
  have act : ∃ i, i ≠ f i := by
    by_contra! fixed
    exact ne (Equiv.ext (fun i => (fixed i).symm))
  obtain ⟨p,hp⟩ := act
  have g := moved w (abs_308 sym sz r b) f hc hp
  omega

end Book.Degree
