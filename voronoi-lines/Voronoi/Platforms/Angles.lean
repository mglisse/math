import Voronoi.Breadths.Spatial
import Voronoi.Stations.Intervals

/-!
# A positive number of steps for the local angle test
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

open Synchrony

theorem angles (P : Angles χ) (z : Tier.Rate .height 0 P.labels) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ) :
    ∃ (l : ℕ → ℕ) (u : ℕ → ℕ → ℕ), Tier.Rate .height 1 l ∧ Tier.Rate .height 2 (fun h => u h h) ∧
      ∀ h, Slow (u h) ∧ Stations.AngleTest (χ:=χ) c (l h+1) (u h) := by
  obtain ⟨K,g⟩ := wide_gap pc (P.atQ 0).K
  obtain ⟨D,pack⟩ := Spatial.packing ℝ K
  obtain ⟨m,⟨p⟩⟩ := net
  let n := amount D (P.atQ 0).b
  let k := Fintype.card (Reading.Key m)
  let u := fun h j => Agreement.fees k (Current.rounds h) (n*2+1) j * P.labels j
  have t := (Rate.const (μ:=.height) (d:=1) (n*2+1))
  refine ⟨fun h => Agreement.need (Current.rounds h) (n*2+1)-1,u,
    (Rates.need (Current.can_exp .height) t).mono (fun _ => Nat.sub_le ..),(Rates.sync (Current.can_exp .height) k t).mul z.rise.rise,fun h => ⟨?_,?_⟩⟩
  · exact (Agreement.Bound.sync k (Rates.turns h) (n*2+1)).slow.mul P.slow
  intro q S ε η J s w F l
  rw [Nat.sub_add_cancel (by
    unfold Agreement.need
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _) :
    1 ≤ Agreement.need (Current.rounds h) (n*2+1))] at l
  exact l.graph (j₀:=Rates.turns h) P q p g high pack le_rfl

end
end Voronoi.Platforms
