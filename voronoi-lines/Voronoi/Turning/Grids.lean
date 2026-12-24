import Voronoi.Turning.Ready

/-!
# A fixed family of padded grids
-/

namespace Voronoi.Turning

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Nearby Guard
variable {D : ℕ}

theorem grids (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Bound (χ:=χ) (fun S => Patch A H S ∧ ∃ z, Sites K ρ S z) (Rate μ 2) := by
  obtain ⟨D,s⟩ := Spatial.packing (R3 × ℝ) 8
  refine (ready p pv pz).partition (D*2+1) ?_
  rintro S ⟨w,z,a⟩
  letI : DecidableEq (R3 × ℝ) := Classical.typeDecidableEq _
  obtain ⟨F,u,l,d⟩ := GuardGrid.pad s S.M (place S z) S.d S.positive_d
  refine ⟨ℕ,u,?_,?_⟩
  · have sub : S.M.image u ⊆ range (D*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (l i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece u i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨w.sub sub,z,a.sub sub,_,F (u i),fun _ h => mem_image_of_mem _ (sub h),
    d _ _ sub (fun _ m => (mem_fiber.mp m).2)⟩

end
end Voronoi.Turning
