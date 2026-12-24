import Voronoi.Launch.Count

/-!
# Access at coarse nodes
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

theorem launch (p : Plot.Parameters χ) (F : ℕ) (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Ramp.Launch p F) (Tier.Rate .height 2) := by
  obtain ⟨c,D,hc⟩ := setup p V pz
  obtain ⟨v,u,d⟩ := offer p F pv pz
  refine ⟨_,u.add (hc.expense pv),?_⟩
  rintro h n l S f s w w' rfl ord
  have a := d _ _ ((Nat.le_add_right ..).trans l) s rfl ord
  exact a.launch ⟨_,_,Depot.allowed (Nat.le_add_left _ _)
    ((Nat.le_add_left ..).trans l),Ramp.repeated (c _) s ord.left (hc.pack _)⟩

end
end Voronoi.Launch
