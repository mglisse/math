import Voronoi.RawArms.Order

/-!
# Agreement of endpoint rankings and the two sign tests
-/

namespace Voronoi.StarChecks

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {N : Finset (α × α)}

def Agree (Y : α × α → ι → Sketch α h) (z : α × α) (N : Finset (α × α)) (i : ι)
    (u v : α) := ∀ x ∈ N, (Y x i).r u < (Y x i).r v ↔ (Y z i).r u < (Y z i).r v

structure Good (Y : α × α → ι → Sketch α h) (z : α × α)
    (N T : Finset (α × α)) (i : ι) : Prop where
  agree : ∀ ⦃e f⦄, e ∈ T → f ∈ T → ∀ a b, Agree Y z N i (ends a e) (ends b f)
  test : ∀ ⦃e f⦄, e ∈ T → f ∈ T → (Y z i).check e.1 e.2 f.1 f.2
  diff : ∀ ⦃u⦄, u ∈ N → ∀ ⦃e f⦄, e ∈ T → f ∈ T → ∀ a, ends a e = ends a f → e ≠ f →
    (Y u i).r (ends (!a) e) ≠ (Y u i).r (ends (!a) f)

theorem usually [Fintype ι] {Q : ι → Prop} (d : AffinePieces.ExceptFor l Q) :
    Usually l Q := by
  obtain ⟨B,h,v⟩ := d
  exact (card_le_card (show univ.filter (fun i => ¬Q i) ⊆ B from
    fun i m => of_not_not fun z => (mem_filter.mp m).2 (v i z))).trans h

end
end Voronoi.StarChecks
