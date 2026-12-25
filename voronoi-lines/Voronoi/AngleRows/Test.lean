import Voronoi.AngleRows.Modes

/-!
# Short edges in angular order admit local tests with consistent observations
-/

namespace Voronoi.AngleRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Ledge
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

variable {z : Setup f} {t₀ : Fin l₀ ↪o Fin h} {v₂ v₃ : Fin h}
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {names : ι × ι → Tape.Row s ℕ Unit} {t₁₀ : Fin l₀ → Fin h}
variable {B₀ C₀ : ℕ}
variable {strong : Bool}


def steps (n : ℕ) := 3*(2*LedgeRows.steps n+4)
def cost (n : ℕ) := LedgeRows.cost n (Joint.copies*Clip.cost)

theorem test (g₀ : Brace.Tools p) (space : Brace.Space m) (y : Aperture.Excludes χ k₀)
    (l : steps k₀ ≤ h) (o : cost k₀ ≤ B₀)
    (t : Pupil.Team s I b ε n m L₀ g Q₁ rep a)
    (r : Pupil.Chosen f I) (d : Merger.Rows s I g U₀ rep) :
    TapeRows.Test (Pupil.plan s I rep a) none h B₀ := by
  apply LocalTrials.test l o
  intro ι _ E₀ names L₁ ref r₀ trial
  let k := Tripod.picks (LedgeRows.steps k₀) (2*LedgeRows.steps k₀+4) le_rfl
  have z : 0 < LedgeRows.steps k₀ := lt_of_lt_of_le (by decide : 0 < 4) (LedgeRows.enough _)
  let marked := Brace.marked f r₀ k
  apply LedgeRows.source (f:=f) (ε:=ε) (L₁:=L₁) (r₀:=marked)
    (w:=colors f b marked ⟨0,z⟩) y le_rfl
  intro F sub p₁
  have v := trial F sub p₁
  obtain ⟨x₀,cl⟩ := TripodRows.cluster t v p₁ k.cut
  obtain ⟨c,q⟩ := Tripod.focus f (t.mem x₀.property)
  let u : Brace.Base s I g U₀ rep b ε F L₁ r₀ Joint.copies k c :=
    ⟨n,m,L₀,Q₁,a,names,ref,x₀,x₀,g₀,space,t,r,d,v,cl,q⟩
  exact ⟨angular s b c ε rep,rfl,Ledge.second u (LedgeRows.enough k₀),rule u z⟩

end
end Voronoi.AngleRows
