import Voronoi.Chase.Extend

/-!
# What the original colors say at distant ends of two arms
-/

namespace Voronoi.Chase

open Finset Fast Compression
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}

structure Along (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (p : Track α) (h M k : ℕ) : Prop where
  localRules : Rules V S P p h M
  align : ∀ ⦃n a e f⦄, Face V S P n a e f → n ≤ k →
    ∀ i, i ≤ h → p a i e < p a i f
  bend : ∀ ⦃n a e f g⦄, Face V S P n a e f → Move V S P (!a) f g → n ≤ k →
    ∀ i, i < h → p a (i+1) e < p (!a) i g

/-- After reversing the indices, positions, and local edge order, we
still use arms increasing in the original order. -/
structure Against (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (p : Track α) (h M k : ℕ) : Prop where
  localRules : Rules V S (rev P) p h M
  align : ∀ ⦃n a e f⦄, Face V S P n a e f → n ≤ k →
    ∀ i, i ≤ h → p a i f < p a i e
  bend : ∀ ⦃n a e f g⦄, Face V S P n a e f → Move V S P (!a) f g → n ≤ k →
    ∀ i, i < h → p (!a) (i+1) g < p a i e

theorem initial_rules (s : Paths V S T P Z (h+1))
    (clear : Clear V T P c (k+(h+1)) M) :
    Rules V S P (record c Z) h M :=
  Fast.rules s ⟨clear.cap,clear.strict,fun _ _ _ _ _ t =>
    clear.arms (t.trans (Nat.le_add_left ..))⟩

end
end Voronoi.Chase
