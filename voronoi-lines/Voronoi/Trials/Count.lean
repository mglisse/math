import Voronoi.Trials.Standard

/-!
# Counting after an arbitrary translation
-/

namespace Voronoi.Trials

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

theorem count (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (keep : ∀ S, T S → ∀ O F (m : F ⊆ S.M), U ((S.inUnits O one_pos).within F m))
    (trial : Plain μ (fun S => Positioned S ∧ U S)) :
    Feasible 0 (fun _ => T) (Rate μ 2) :=
  standard pv pz (fun S h _ _ _ _ => keep S h _) trial

end
end Voronoi.Trials
