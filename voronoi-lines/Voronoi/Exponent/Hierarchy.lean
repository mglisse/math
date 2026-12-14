import Voronoi.Exponent.Division

/-!
# An iterated partition and the common paths of its marks

The key of a mark is the object being partitioned. Several marks
may have the same key. All keys occur in the initial ground set.
Once a key is alone, the node stays a singleton.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

structure Hierarchy (ι α : Type*) (B L : ℕ) where
  S : Finset α
  key : ι → α
  mem : ∀ i, key i ∈ S
  split : Finset α → Finset (Finset α)
  div : ∀ U ⊆ S, Division U (split U) B L

namespace Hierarchy

variable {ι α : Type*} {B L : ℕ} (p : Hierarchy ι α B L)
variable {U V : Finset α} {i j : ι} {t d h : ℕ}

noncomputable def down (U : Finset α) (x : α) : Finset α :=
  if g : ∃ V ∈ p.split U, x ∈ V then g.choose else ∅

theorem child {x : α} (hu : U ⊆ p.S) (hx : x ∈ U) :
    p.down U x ∈ p.split U ∧ x ∈ p.down U x := by
  have g := (p.div U hu).cover x hx
  rw [down,dif_pos g]
  exact g.choose_spec

noncomputable def node : ℕ → ι → Finset α
  | 0, _ => p.S
  | t+1, i => p.down (node t i) (p.key i)

theorem inside (t : ℕ) (i : ι) : p.node t i ⊆ p.S ∧ p.key i ∈ p.node t i := by
  induction t with
  | zero => exact ⟨Subset.refl _,p.mem i⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := p.child ih.1 ih.2
    exact ⟨((p.div _ ih.1).inside _ a).trans ih.1,b⟩

theorem step (t : ℕ) (i : ι) : p.node (t+1) i ∈ p.split (p.node t i) :=
  (p.child (p.inside t i).1 (p.inside t i).2).1

theorem part (t : ℕ) (i : ι) : Division (p.node t i) (p.split (p.node t i)) B L :=
  p.div _ (p.inside t i).1

theorem smaller (t : ℕ) (i : ι) : p.node (t+1) i ⊆ p.node t i :=
  (p.part t i).inside _ (p.step t i)

theorem nested (td : t ≤ d) (i : ι) : p.node d i ⊆ p.node t i := by
  induction d,td using Nat.le_induction with
  | base => exact Subset.refl _
  | succ d _ ih => exact (p.smaller d i).trans ih

theorem same (hit : p.key i ∈ p.node t j) : p.node t i = p.node t j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have eq := ih (p.smaller t j hit)
    have taken : p.node (t+1) i ∈ p.split (p.node t j) := by
      rw [← eq]
      exact p.step t i
    exact (p.part t j).unique taken (p.step t j) (p.inside _ _).2 hit

theorem earlier (td : t ≤ d) (eq : p.node d i = p.node d j) :
    p.node t i = p.node t j := by
  apply p.same (p.nested td j ?_)
  rw [← eq]
  exact (p.inside _ _).2

noncomputable def traces : Count.Traces ι (Finset α) where
  node := p.node
  earlier := fun le eq => p.earlier le eq
  root := p.S
  start _ := rfl

theorem large_before (lt : 1 < (p.node d i).card) (td : t ≤ d) :
    1 < (p.node t i).card := lt.trans_le (card_le_card (p.nested td i))

theorem shrink (i : ι) (t : ℕ) (lt : 1 < (p.node t i).card) :
    (p.node t i).card * L^t ≤ p.S.card := by
  induction t with
  | zero => simp [node]
  | succ t ih =>
    have prev := ih (p.large_before lt (Nat.le_succ t))
    have step := ((p.part t i).shrink _ (p.step t i)).resolve_left (by omega)
    rw [pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ step).trans prev

theorem end_size (height : p.S.card ≤ L^h) (i : ι) : (p.node h i).card = 1 := by
  have pos := card_pos.mpr (show (p.node h i).Nonempty from ⟨_,(p.inside h i).2⟩)
  have pl := (card_pos.mpr (show p.S.Nonempty from ⟨_,p.mem i⟩)).trans_le height
  by_contra ne
  have e := (p.shrink i h (by omega)).trans height
  have := Nat.le_of_mul_le_mul_right (e.trans_eq (one_mul _).symm) pl
  omega

end Hierarchy
end Voronoi.Exponent
