import Voronoi.Platforms.Grouped

/-!
# Applying the three-way partition
-/

namespace Voronoi.Platforms

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Transverse
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Stations
variable {ε : ℝ} {D : ℕ}

theorem prepared (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (tiny : Falling.threshold P*c ≤ 1) :
    Guard.Bound (χ:=χ) (Prepared P c η J) (Tier.Rate .height 2) := by
  refine (grouped pv pz p₀ low).partition 3 ?_
  rintro S ⟨a,t,d,faces,u,h⟩
  have v := Paths.budget p₀.ph (by decide : 1 ≤ (1:ℕ))
  obtain ⟨r,m⟩ := Falling.Arranged.by_pressure (fun _ mi => Falling.strict_of_group d tiny mi)
    faces h
  refine ⟨Fin 3,r,(card_le_univ _).trans (by simp),?_⟩
  intro i mi
  obtain ⟨g,b,cross⟩ := m _ mi
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨a,t,g,unitCost η 1,⟨d.sub sub,p₀,l,v.1,v.2,fun _ x _ y => u _ (sub x) _ (sub y),?_⟩,b⟩
  intro j hj k hk eq
  unfold Stations.factor at cross
  exact cross _ hj _ hk eq

end
end Voronoi.Platforms
