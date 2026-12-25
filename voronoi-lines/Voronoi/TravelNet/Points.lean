import Voronoi.Opposed.Origins

/-!
# Grouping origins and scales together
-/

namespace Voronoi.TravelNet

open Finset Exponent Exponent.Count Grouping Synchrony
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {F : α → α → Prop} {x : α}
variable {P : Edges F → R3} {w : Edges F → ℝ} {e f k : Edges F}
variable {B q n : ℕ} {S : Finset (Edges F)} {g : Edges F → Edges F}

structure Data {α : Type} {F : α → α → Prop} (P : Edges F → R3) (w : Edges F → ℝ) : Prop where
  pos : ∀ e, 0 < w e
  small : ∀ ⦃x e f⦄, touches x e → touches x f → w e ≤ 128*w f
  near : ∀ ⦃x e f⦄, touches x e → touches x f → dist (P e) (P f) ≤ 200*w f

def key {α : Type} {F : α → α → Prop} (P : Edges F → R3) (w : Edges F → ℝ)
    (e : Edges F) := (P e,w e)

theorem Data.spacing (p : Data P w) : Spacing univ (key P w) w w where
  pos := fun e _ => p.pos e
  above := fun _ _ => le_rfl
  lip := by
    intro e _ f _
    rw [key,key,Prod.dist_eq,Real.dist_eq]
    linarith only [le_abs_self (w e-w f),le_max_right (dist (P e) (P f)) |w e-w f|]
  overlap := by
    intro e _ f _ d h
    linarith only [d,h,p.pos f]

theorem Data.centers (p : Data P w) : ∃ S g, Net univ S (key P w) w w g :=
  p.spacing.centers (Subset.refl _)

end
end Voronoi.TravelNet
