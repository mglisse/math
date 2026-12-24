import Voronoi.Launch.Tickets

/-!
# A uniform price for the initial paths
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

open Climb

theorem offer (p : Plot.Parameters χ) (F : ℕ) (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Offer p F) (Tier.Rate .height 2) := by
  obtain ⟨c,D,a⟩ := setup p V pz
  refine ⟨_,a.tickets pv F,?_⟩
  rintro h N low₀ S f s w w' rfl ord
  let v := c (levels S.n)
  have a₀ := (Nat.le_add_right ..).trans low₀
  have b₀ := (Nat.le_add_left ..).trans low₀
  constructor
  · intro l
    cases l with
    | none =>
      have t (i) (m : i ∈ S.M) : s.first i ≤ s.middle i := (s.chain m).2.2.2.1
      exact Double.start (v.short_part (high s) ord.left t) (v.short_part (high s) ord.right t) a₀
    | some e =>
      exact Double.start (v.long_part (s:=s) ord.left e)
        (v.long_part (s:=s) ord.right e) b₀
  exact Double.start (v.short_part (low s) ord.left (fun _ _ => le_rfl))
    (v.short_part (low s) ord.right (fun _ _ => le_rfl)) a₀

end
end Voronoi.Launch
