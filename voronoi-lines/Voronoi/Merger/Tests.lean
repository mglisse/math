import Voronoi.Merger.End
import Voronoi.Slabs.Listed
import Voronoi.Batch.Enough

/-!
# Four graph tests suffice for the triple bound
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

def ScalarTests (p : Plot.Parameters χ) (r : ℕ) :=
  ∃ (m H b : ℕ) (u : ℕ → ℕ), Agreement.Bound r u ∧
    (∀ h, Slabs.LongTest p h b (u h)) ∧ ∀ h, Slabs.ShortTest p m H h b (u h)

def AngularTests (p : Plot.Parameters χ) (r : ℕ) :=
  ∃ (m b : ℕ) (u : ℕ → ℕ), Agreement.Bound r u ∧
    (∀ h, Pupil.LongTest p m h b (u h)) ∧ ∀ h, ShortTest p m h b (u h)

theorem enough (x : Agreement.Bound (depth₀+1) p.angles.labels)
    (l : ScalarTests p depth₀) (a : AngularTests p depth₀) : Gate.Enough p depth₀ := by
  obtain ⟨_,_,_,_,b,t,y⟩ := l
  obtain ⟨_,_,_,d,u,v⟩ := a
  exact Batch.enough (Slabs.both b t y).1 (Slabs.both b t y).2 (angular x d u v)

theorem sufficient (χ : Option ℕ) (r : ℕ)
    (test : ∀ P : Angles χ, (∀ l, Agreement.Bound l P.labels) →
      ∃ p : Plot.Parameters χ, p.angles = P ∧ ScalarTests p r ∧ AngularTests p r) :
    Guard.Bound (χ:=χ) Needle.Three (Agreement.Bound r) := by
  obtain ⟨P,pz⟩ := Interleave.angles χ
  obtain ⟨V,pv⟩ := Interleave.motion χ r
  obtain ⟨p,rfl,l,a⟩ := test P pz
  exact Gate.result V pv (pz _) (enough (pz _) l a)

end
end Voronoi.Merger
