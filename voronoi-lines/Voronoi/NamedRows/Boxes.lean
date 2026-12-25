import Voronoi.NamedRows.Clock

/-!
# The ordinary equal-position estimate still applies
-/

namespace Voronoi.NamedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {w : Finset S.label → ℝ}
variable {p : Finset S.label → R3 × ℝ} {D₀ : DiameterRows.Scheme d} {J' : ℕ}
variable {x₀ y₀ : ℕ → ℕ}

open EqualBoxes

theorem boxes (key : Keys S w η B p) (v : Tall D₀ S) (law : Protected S w η)
    (test : NamedKeys.Check name S.M p h L n J G) :
    NamedKeys.Places name S.M (Guard.band S) EqualBoxes.Space h L (EqualBoxes.length D₀+n)
      (DiameterRows.cost D₀ L+J) (EqualBoxes.gap D₀ G) :=
  NamedKeys.Check.refine (test.gap (le_max_right ..)) (gap_large D₀ G).le
    (Nat.add_pos_right _ (by decide)) (fun I _ => inside key v law I h L G)

end
end Voronoi.NamedRows
