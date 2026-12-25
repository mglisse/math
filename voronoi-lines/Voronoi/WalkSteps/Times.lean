import Voronoi.WalkSteps.Basis

/-!
# The number of intermediate steps needed around one edge
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

open Exposure Sectors
variable {d : ℕ} {S : Sample R3 (some d)} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {Y : Layout S} {X : LocalSteps S c ε η J s w F n}
variable {E W T U : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

def span (h : ℕ) := (h+3)+(h+3)

theorem nearby {h : ℕ}
    (a : LocalFrames.Ready Y c m) (roles : RoleGraph S F r b)
    (sub : ∀ e ∈ E, F e.1 e.2)
    (within : U ⊆ OffsetWalks.near E e (h+3))
    (few : U.card ≤ 61) (root : e ∈ U) (p : Spaced t (span h))
    (data : LocalFrames.Measures S (views X t U) W (directed Y.1 o)) :
    AngleRules.Supplied (directed Y.1 o) W :=
  test a roles sub (around within) few ⟨e,root⟩ p data

end
end Voronoi.WalkSteps
