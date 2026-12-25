import Voronoi.WalkFees.Reserve

/-!
# Each edge chooses a layer and a palette
-/

namespace Voronoi.WalkFees

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts WalkLabels
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

variable {ι : Type} [Fintype ι] {D : ι → α × α → α × α → ℕ}
variable {L : ι → α × α → Slopes.Form} {z₀ : ι → α × α → ℝ}

def Accept (E : Finset (α × α)) (k M : ℕ) (Z : Bool → ℕ → α × α → α × α)
    (c : α × α → α × α → ℕ) (A : Palette 4) (e : α × α) :=
  ∀ z ∈ near E e (reach k), paint 4 M (record (c z) Z) e = A

theorem choose_class {γ : Type} [Fintype γ] (Q : γ → α × α → Prop)
    (ok : ∀ e ∈ S, ∃ i, Q i e)
    (test : ∀ i F, F ⊆ S → (∀ e ∈ F, Q i e) → ThinAt V F k) :
    ThinAt V S (Fintype.card γ*k) := by
  rw [← card_univ]
  refine Thin.cover (L:=univ) (fun i => S.filter (Q i)) (fun _ _ => filter_subset ..) ?_ ?_
  · intro e m
    obtain ⟨i,p⟩ := ok e m
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨m,p⟩⟩
  exact fun i _ => test i _ (filter_subset ..) fun _ m => (mem_filter.mp m).2

def price (d r : ℕ) := factor^9 * ((d * Fintype.card (Palette 4)) * charge r)

end
end Voronoi.WalkFees
