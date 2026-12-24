import Voronoi.Rim.Origin
import Voronoi.Medians.Bound

/-!
# A list of long-pair observations for each edge
-/

namespace Voronoi.Vista

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T W K R ρ κ η J : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}
open Rim Endpoint Timeline
variable {ι μ : Type} {E V : Finset (ι × ι)} {L : ι → S.label} {name : ι × ι → μ}
variable {r : Fin n → ι × ι → Finset S.label} {d₀ : Fin n → ι × ι → ℝ}
variable {M : ℕ} {a c l' g' : ι × ι}

/-- The same far copy implies a common spatial cell. At a near
copy only the stations of the two incidences are compared. -/
structure Rows (s : Scene f) (e : Bool) (b : Frame R3) (ε : ℝ)
    (a₁ a₂ : Fin n → ℝ) (E : Finset (ι × ι)) (L : ι → S.label)
    (name : ι × ι → μ) (M : ℕ)
    (r : Fin n → ι × ι → Finset S.label) (d₀ : Fin n → ι × ι → ℝ) : Prop where
  sign : |ε| = 1
  windows : Axial.Windows patternFormat a₁ a₂
  entry : ∀ u, ∀ a ∈ E,
    Entry s e b ε (a₁ u) (a₂ u) (d₀ u a) (r u a) (L a.1) (L a.2)
  copy : ∀ u v, ∀ a ∈ E, ∀ c ∈ E, a.2 = c.2 → s.coarse (r u a) = s.coarse (r v c)
  label : ∀ u v, ∀ a ∈ E, ∀ c ∈ E, L a.1 = L c.1 → L a.2 = L c.2 →
    s.coarse (r u a) = s.coarse (r v c) → name a = name c
  price : ∀ h x y, (E.filter fun a => Endpoint.side h a = x ∧ name a = y).card ≤ M
  close : ∀ u v, ∀ a ∈ E, ∀ c ∈ E, a.1 = c.1 →
    dist (S.Q (r u a) (L a.1)) (S.Q (r v c) (L a.1)) ≤
      90*max (Rim.size s (r u a)) (Rim.size s (r v c))
  shift : ∀ u v t₀ : Fin n, u < v → v < t₀ → ∀ a ∈ E, ∀ c ∈ E, a.1 = c.1 →
    Rim.size s (r u c) < Rim.size s (r v a) →
    -(ε*Rim.station S (L a.1) (r v a) (r u c)) ≤
      S.d (r v a)/1000+100*Rim.size s (r u c)

end
end Voronoi.Vista
