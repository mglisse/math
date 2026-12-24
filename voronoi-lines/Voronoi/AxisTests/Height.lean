import Voronoi.AxisTests.Large

/-!
# The height test from the nested flags
-/

namespace Voronoi.AxisTests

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
open Trials
variable {τ : ℝ}
open Nearby Guard
variable {p : Tuning P A H B K c M γ ρ}

theorem height (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    ∃ (b : ℕ → ℕ) (u : ℕ → ℕ → ℕ), Rate μ 0 b ∧ Rate μ 2 (fun h => u h h) ∧
      ∀ h, HeightTest (χ:=χ) (spanC B) H K γ (b h) (u h) := by
  obtain ⟨k,pk,step⟩ := Flags.length_exists (P.atQ 0) (by norm_num : (1:ℝ) < 9)
  let m := P.b*k
  refine ⟨_,fun h => fee P (V h) m,flag_length pv m,fee_bound pv pz m,?_⟩
  intro h q S sm small N t z close tiny D
  have data := ByAxis.data (P.atQ q) z p.big sm p.wide p.cap close tiny small p.cut p.gap p.enough
  exact (flags (V h) P D data (by norm_num) le_rfl pk le_rfl step).mono fun _ _ z => ⟨trivial,z⟩

end
end Voronoi.AxisTests
