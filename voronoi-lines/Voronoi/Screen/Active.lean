import Voronoi.Pivots.Endpoints
import Voronoi.Terminals.Advance

/-!
# Excluding a few layers separately for each edge
-/

namespace Voronoi.Screen

open Finset Fast Homogeneous Cohesion Pivots
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

def active (F : Finset α) (H : α → Finset ι) (j : ι) := F.filter fun x => j ∉ H x

theorem member : x ∈ active F H j ↔ x ∈ F ∧ j ∉ H x := mem_filter

theorem inside (F : Finset α) (H : α → Finset ι) (j : ι) : active F H j ⊆ F :=
  filter_subset ..

def Enlarges (F : Finset α) (H K : α → Finset ι) := ∀ x ∈ F, H x ⊆ K x

theorem narrow (s : G ⊆ F) (z : Enlarges G H K) (j : ι) :
    active G K j ⊆ active F H j := by
  intro x m
  obtain ⟨a,b⟩ := member.mp m
  exact member.mpr ⟨s a,fun t => b (z _ a t)⟩

/-- All the specified choices extend in the original graph. The bounds
apply to the subgraph active on the individual layer. -/
structure Bounds (V : Bool → α → β) (E F : Finset α) (W : Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) (H : α → Finset ι)
    (n : ℕ) (lo hi : Bool → α → α) : Prop where
  lower : Paths V E F P n lo
  upper : Paths V E F P n hi
  covers : ∀ ⦃j⦄, j ∈ W → ∀ ⦃e a f⦄, Arm V (active F H j) P e a n f →
      D j (lo a e) ≤ D j f ∧ D j f ≤ D j (hi a e)

def Ready (V : Bool → α → β) (E F : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (P : α → α → Prop) (H : α → Finset ι) (n : ℕ) :=
  ∀ m ≤ n, ∃ lo hi, Bounds V E F W D P H m lo hi

end
end Voronoi.Screen
