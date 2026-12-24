import Voronoi.Iris.Names

/-!
# Short and long rows after sorting by angular accuracy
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
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}

variable {key : Finset S.label → Inset.Key s}
variable {t : Finset S.label → Tag g} {a : Bool → Finset S.label → Tag g}

theorem Rows.first (r : Rows s I g key t a K₀ L₀) :
    units I f.R.short (fun i => (key i,t i)) ≤ 2*L₀ :=
  Chains.bill (z:=f.R.short) (y:=key) r.short

theorem Rows.both (r : Rows s I g key t a K₀ L₀) (e : Bool) :
    units I (f.R.long e) (fun i => (s.coarse i,a e i)) ≤ 2*L₀ :=
  Chains.bill (z:=f.R.long e) (y:=s.coarse) (r.long e)

theorem prepare (b : Agreement.Bound (depth₀+1) p.angles.labels) :
    ∃ u, Agreement.Bound depth₀ u ∧
      ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f}
        {I : Finset (Finset S.label)} {K₀ n},
      Listed s I .stable K₀ n → ∀ (q : Finset S.label → R3) m,
        Sight.Select I (cost m) (fun J =>
          ∃ g key t a, Grid f J q g m ∧
            Rows s J g key t a K₀ (K₀*u (levels S.n))) := by
  obtain ⟨u,x,v⟩ := Inset.normals b
  refine ⟨_,x,?_⟩
  intro S f s I K₀ n y q m
  apply (select y.mem f q m).map
  rintro J j _ ⟨g,c⟩
  obtain ⟨key,w⟩ := v (y.sub j) (by decide)
  obtain ⟨t,a,h⟩ := rows c w
  exact ⟨g,key,t,a,c,h⟩

end
end Voronoi.Iris
