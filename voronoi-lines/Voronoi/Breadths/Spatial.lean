import Voronoi.Breadths.Groups

/-!
# Spatial reduction with radius tests at the leaves
-/

namespace Voronoi.Breadths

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
open Ribbon
variable {D : ℕ}

theorem spatial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (pv : Current.Profile μ V) (s : Rate μ 0 x) (l : Rate μ 1 y)
    (outer : Rate μ 2 (fun h => u h h)) (inner : Rate μ 2 g)
    (plan : ∀ S, T S → ∃ a : R3 → E, ∃ w,
      RadiusPlan S a w (x (levels S.n)) (y (levels S.n)) m R (u (levels S.n)) g) :
    Guard.Bound (χ:=χ) T (Rate μ 2) := by
  obtain ⟨B,pack⟩ := Spatial.packing (E × ℝ) 4000
  refine (grouped E (m:=m) (R:=R) pv s l (u:=u) outer inner).partition (B*2+1) ?_
  intro S s
  obtain ⟨T,w,p⟩ := plan S s
  obtain ⟨u,h⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  obtain ⟨r,d,l,z⟩ := (spacing p.task.toGauge x).group pack
  refine ⟨ℕ,d,?_,?_⟩
  · have sub : S.M.image d ⊆ range (B*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (l i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece d i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨T,w,x,r,p.sub sub,p.task.toGauge.sub sub,z.restrict i,fun j hj => ⟨_,(h j (sub hj)).1,rfl⟩⟩

end
end Voronoi.Breadths
