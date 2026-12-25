import Voronoi.StarSelect.Sync
import Voronoi.Endpoint.Distance

/-!
# Forgetting and recovering names on a pair of tags
-/

namespace Voronoi.NamedGrid

open Finset Exponent Exponent.Count Endpoint LocalGrid
open scoped Classical
noncomputable section

variable {α β κ ι Z : Type}
variable {π₀ : κ → α} {v : α → α → κ}
variable {z y : Name κ ι} {a : Bool} {E : Finset (Name κ ι)}
variable {f : Z → Name κ ι} {V : Bool → Z → β} {L b : ℕ}
variable {Y : Type} [MetricSpace Y] {p : α → ι → Y} {A : α × α → Finset ι}
variable {A₀ : κ × κ → Finset ι} {K G : ℝ} {R : Annuli b G}

def down (π₀ : κ → α) (z : Name κ ι) : Name α ι :=
  ((π₀ z.1.1,z.1.2),(π₀ z.2.1,z.2.2))

def up (v : α → α → κ) (z : Name α ι) : Name κ ι :=
  ((v z.1.1 z.2.1,z.1.2),(v z.2.1 z.1.1,z.2.2))

def Valid (π₀ : κ → α) (v : α → α → κ) (e : κ × κ) :=
  v (π₀ e.1) (π₀ e.2) = e.1 ∧ v (π₀ e.2) (π₀ e.1) = e.2

theorem recover (g : Valid π₀ v (labels z)) : up v (down π₀ z) = z :=
  Prod.ext (Prod.ext g.1 rfl) (Prod.ext g.2 rfl)

theorem side_down (π₀ : κ → α) (z : Name κ ι) (a : Bool) :
    side a (down π₀ z) = Prod.map π₀ id (side a z) := by cases a <;> rfl

theorem side_up (v : α → α → κ) (z : Name α ι) (a : Bool) :
    side a (up v z) =
      (v (side a (labels z)) (side (!a) (labels z)),(side a z).2) := by cases a <;> rfl

theorem label_up (v : α → α → κ) (z : Name α ι) :
    labels (up v z) = (v z.1.1 z.2.1,v z.2.1 z.1.1) := rfl

end
end Voronoi.NamedGrid
