import Voronoi.Vista.Rows

/-!
# Restriction to a sublist of observations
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

namespace Rows
variable (h : Rows s e b ε a₁ a₂ E L name M r d₀)
include h

theorem sub (t : Fin m ↪o Fin n) : Rows s e b ε (a₁ ∘ t) (a₂ ∘ t) E L name M
    (r ∘ t) (d₀ ∘ t) :=
  ⟨h.sign,h.windows.sub t,fun _ => h.entry _,fun _ _ => h.copy _ _,
    fun _ _ => h.label _ _,h.price,fun _ _ => h.close _ _,
    fun _ _ _ a b => h.shift _ _ _ (t.strictMono a) (t.strictMono b)⟩

theorem cell (u v : Fin n) (p : a ∈ E) : s.coarse (r u a) = s.coarse (r v a) :=
  h.copy u v _ p _ p rfl

theorem at_left (p : c ∈ E) (q : a.1 = c.1) (u : Fin n) :
    Entry s e b ε (a₁ u) (a₂ u) (d₀ u c) (r u c) (L a.1) (L c.2) := by
  rw [q]
  exact h.entry u c p

theorem at_right (p : c ∈ E) (q : a.2 = c.2) (u : Fin n) :
    Entry s e b ε (a₁ u) (a₂ u) (d₀ u c) (r u c) (L c.1) (L a.2) := by
  rw [q]
  exact h.entry u c p

theorem views (x y z : S.label) (q : m+3 ≤ n) :
    ∃ t : Fin m ↪o Fin n, ∀ i, Rim.view b (a₁ (t i)) (a₂ (t i)) S x y ∧
      Rim.view b (a₁ (t i)) (a₂ (t i)) S x z ∧ Rim.view b (a₁ (t i)) (a₂ (t i)) S y z :=
  Exposure.suborder ((Bearing.usually h.windows b ((S.L y).u-(S.L x).u)).and
    ((Bearing.usually h.windows b ((S.L z).u-(S.L x).u)).and
      (Bearing.usually h.windows b ((S.L z).u-(S.L y).u)))) q

end Rows

end
end Voronoi.Vista
