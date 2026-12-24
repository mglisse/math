import Voronoi.Merger.Stays

/-!
# One short graph test and one long graph test
-/

namespace Voronoi.Merger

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
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}
open Pupil
variable {U₀ : Finset S.label → g.Cell}
variable {key : Finset S.label → Inset.Key s} {t : Finset S.label → Tag g}
variable {b₁ C₁ : ℕ}

def ShortTest (p : Plot.Parameters χ) (m h b₁ C₁ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {b ε n L₀} {g : Canopy.Net R3} {q : Finset S.label → R3} {U₀ : Finset S.label → g.Cell}
    {rep : Finset S.label → Finset S.label} {a : Bool → Finset S.label → Tag g},
    levels S.n = h → Team s I b ε n m L₀ g q rep a → Chosen f I → Rows s I g U₀ rep →
      (Pupil.plan s I rep a).Test none b₁ C₁

theorem first (v : Pupil.LongTest p m h b₁ C₁) (u : ShortTest p m h b₁ C₁)
    (eq : levels S.n = h) (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (x : Chosen f I) (r : Grid f I q g m) (l : Iris.Rows s I g key t a K₀ L₀) :
    Tape.First s I (2*L₀) b₁ C₁ := by
  obtain ⟨U,rep,z,pay⟩ := merge l
  have d := z.team c y r l.long
  apply d.first x pay
  rintro (_|e)
  · exact u eq d x z
  exact v eq d e

def Ready (p : Plot.Parameters χ) (m : ℕ) (u : ℕ → ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)} {K₀ n},
    Listed s I .stable K₀ n → ∀ q,
      Sight.Select I (Iris.cost m) (fun J =>
        ∃ g key t a, Grid f J q g m ∧ Iris.Rows s J g key t a K₀ (K₀*u (levels S.n)))

theorem available (x : Agreement.Bound (depth₀+1) p.angles.labels) (m : ℕ) :
    ∃ u, Agreement.Bound depth₀ u ∧ Ready p m u := by
  obtain ⟨u,b,r⟩ := Iris.prepare x
  exact ⟨u,b,fun y q => r y q m⟩

end
end Voronoi.Merger
