import Voronoi.Iris.Fine

/-!
# Choosing an angular tree and a color
-/

namespace Voronoi.Iris

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}

open Exponent.Spatial

def cost (m : ℕ) :=
  ((m+100+1)*((packing (R3 × ℝ) (10^90)).choose*2+1))*((packing R3 8).choose*2+1)

theorem select (a : I ⊆ S.M) (f : Model S p) (q : Finset S.label → R3) (m : ℕ) :
    Sight.Select I (cost m) (fun J => ∃ g, Grid f J q g m) := by
  apply (Canopy.choose (lo:=low f) (w:=high f) (hi:=high f) (packing R3 8).choose_spec
    (pole f false) q (fun i _ => ⟨bounds f i,le_rfl⟩)).next
  rintro J j _ ⟨g,b⟩
  apply (Canopy.colors (w:=low f) (packing (R3 × ℝ) (10^90)).choose_spec b.mem
    (fun i w => b.span _ w _ le_rfl (bounds ..))).next
  intro L l _ h
  let code := fun i => Notches.shade (m+100) (level f i)
  apply Sight.select ((card_le_univ (L.image code)).trans (by simp))
  intro B v _ d
  exact ⟨g,(v.trans (l.trans j)).trans a,b.sub (v.trans l),h.sub v,d⟩

end
end Voronoi.Iris
