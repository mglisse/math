import Voronoi.Platforms.Roots

/-!
# Controlling the reassigned marks at the leaves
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

theorem borrowers (pv : Current.Profile .height V) (p₀ : Setup c ε η J)
    (test : ∀ h, AngleTest (χ:=χ) c (x h+1) (u h)) (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Guard.Bound (χ:=χ) (Borrowers c ε η J) (Tier.Rate .height 2) := by
  obtain ⟨M,q⟩ := Paths.spacing 2 p₀.pe
  obtain ⟨l,cut⟩ := smaller_balls R3 (Scales.fine p₀)
  have s := a.add (.const 1)
  refine Dates.radius R3 pv (m:=l) (R:=M) (steps pv s) ((count a).add (.const 1))
    (u:=fun h => price (V h) (x h+1) (u h)) (cost pv s t) (loss a t).density ?_
  rintro S ⟨B,h,below,short⟩
  let d := test (levels S.n)
  refine ⟨id,B.size,h.tasks (V (levels S.n)) d q,?_⟩
  intro F sub Z band fit
  refine cut (S.within F sub) B.size id Z (ordinary _) (fun _ m => short _ (sub m)) band fit ?_
  intro I b O D _ l near
  exact ((h.sub sub).sub b).translated (O:=O) d (fun _ m => below _ (sub (b m))) l near

end
end Voronoi.Platforms
