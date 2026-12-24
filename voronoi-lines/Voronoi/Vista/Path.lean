import Voronoi.Vista.Project

/-!
# Discarding three exceptional angular ranges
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

def steps (χ : Option ℕ) := Arena.count χ + 3 + 3
def need (χ : Option ℕ) := Medians.Steps (steps χ)

namespace Rows
variable (h : Rows s e b ε a₁ a₂ E L name M r d₀)
include h

theorem path (z : steps χ ≤ n) (g : Advice S b a₁ a₂ (origins S) G)
    (w : Medians.Fork E L false (signed ε G) a l' c g') : False := by
  obtain ⟨t,y⟩ := h.views (L c.1) (L c.2) (L g'.2) (m:=Arena.count χ+3) z
  exact (h.sub t).exclude (by omega) (by omega) y (g.sub t) (w.restrict t)

theorem weighted [Fintype ι] (z : need χ ≤ n) : Cheap E (M+(M+M)) := by
  obtain ⟨G,g⟩ := Arena.choice S b (origins S) h.windows
  have v : 6 ≤ n := by unfold need Medians.Steps steps at z; omega
  apply Medians.bound (s:=false) (g.sign h.sign) (h.multiplicity v) z
  intro t a d c w x
  exact (h.sub t).path le_rfl (g.sub t) x

end Rows

end
end Voronoi.Vista
