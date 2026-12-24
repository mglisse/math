import Voronoi.Peak.Join

/-!
# The price required after the last spatial step
-/

namespace Voronoi.Gate

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

/-- The earlier steps give the long rows and the same-band
estimate. For small H there is a band on the short pair. For
large H there is a fine spatial record instead. -/
structure Bundle (s : Scene f) (I : Finset (Finset S.label)) (K₀ n : ℕ) : Prop where
  sub : I ⊆ S.M
  band : f.R.Local I (Guard.band S) n
  long : ∀ c, units I (f.R.long c) s.coarse ≤ K₀
  supply :
    ((∀ i ∈ I, Bend.Small f i ∧ Peak.Extra f i) ∧ units I f.R.short (Guard.band S) ≤ K₀) ∨
    ((∀ i ∈ I, Bend.Big f i) ∧ ∃ q : Finset S.label → s.Cell,
      (∀ i ∈ I, s.fine i ≤ q i ∧ q i ≤ s.bottom i) ∧ units I f.R.short q ≤ K₀)

theorem Bundle.subset (b : Bundle s I K₀ n) (j : J₁ ⊆ I) : Bundle s J₁ K₀ n := by
  refine ⟨j.trans b.sub,b.band.sub j,fun c => (units_sub j _ _).trans (b.long c),?_⟩
  rcases b.supply with ⟨a,y⟩|⟨a,q,t,y⟩
  · exact .inl ⟨fun _ m => a _ (j m),(units_sub j _ _).trans y⟩
  exact .inr ⟨fun _ m => a _ (j m),q,fun _ m => t _ (j m),(units_sub j _ _).trans y⟩

def Task (p : Plot.Parameters χ) (h n m : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f),
    levels S.n = h → Shelter.Clean f →
    ∀ I K₀, Bundle s I K₀ n → I.card ≤ K₀*m

def Enough (p : Plot.Parameters χ) (r : ℕ) :=
  ∀ u, Agreement.Bound r u → ∃ v, Agreement.Bound r v ∧ ∀ h, Task p h (u h) (v h)

end
end Voronoi.Gate
