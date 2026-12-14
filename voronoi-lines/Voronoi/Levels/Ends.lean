import Voronoi.Levels.Approach
import Voronoi.Arbitrary.Marks

/-!
# The smaller of two ends of a level section
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {P : Finset R3} {A : Finset (R3 × R3)} {E : Finset ((R3 × R3) × α)}
  {a : R3 × R3}

structure End (L : α → Site R3) (P : Finset R3) (a : R3 × R3) : Prop where
  center : a.1 ∈ P
  sub : winners L a.2 ⊆ winners L a.1
  two : ¬ Common L (winners L a.2) a.1
  three : 3 ≤ mult L a.2
  small : 8 * mult L a.2 ≤ 7 * mult L a.1
  drive : Allows L a.1 a.2 (patch P a.1)

structure Ends (L : α → Site R3) (P : Finset R3) (A : Finset (R3 × R3)) : Prop where
  point : ∀ a ∈ A, End L P a
  triple : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → ∀ U, Triple L U a.1 →
    U ⊆ winners L a.2 → U ⊆ winners L b.2 → a = b
  pair : ∀ (D : Finset (R3 × R3)), D ⊆ A → ∀ x i j,
    (∀ a ∈ D, a.1 = x ∧ Coincide L (winners L a.2) x i j) → D.card ≤ 4

theorem Ends.mono {D : Finset (R3 × R3)} (h : Ends L P A) (m : D ⊆ A) : Ends L P D :=
  ⟨fun _ a => h.point _ (m a),fun _ a _ b => h.triple _ (m a) _ (m b),
    fun _ e => h.pair _ (e.trans m)⟩

noncomputable def extras (L : α → Site R3) (a : R3 × R3) : Finset α :=
  let Z := winners L a.1 \ winners L a.2
  let k := (mult L a.2 + 6) / 7
  if e : k ≤ Z.card then (Finset.exists_subset_card_eq e).choose else ∅

theorem End.extra (h : End L P a) :
    extras L a ⊆ winners L a.1 \ winners L a.2 ∧
    (extras L a).card = (mult L a.2 + 6)/7 := by
  have g : (mult L a.2 + 6)/7 ≤ (winners L a.1 \ winners L a.2).card := by
    have e := card_sdiff_add_card_eq_card h.sub
    have q := h.small
    unfold mult at q ⊢
    omega
  unfold extras
  dsimp only
  rw [dif_pos g]
  exact (Finset.exists_subset_card_eq g).choose_spec

noncomputable def pool (L : α → Site R3) (a : R3 × R3) :=
  winners L a.2 ∪ extras L a

def Enough (L : α → Site R3) (a : R3 × R3) :=
  3 ≤ (singles L (winners L a.2) a.1).card ∧
    3 * mult L a.2 ≤ 4 * (singles L (winners L a.2) a.1).card

theorem End.pool_bound (h : End L P a) (e : Enough L a) :
    (pool L a).card ≤ 2 * (singles L (winners L a.2) a.1).card := by
  have q := (Finset.card_union_le (winners L a.2) (extras L a))
  rw [h.extra.2] at q
  exact q.trans (by
    have t := h.three
    have s := e.2
    unfold mult at *
    omega)

end Voronoi.Levels
