import Voronoi.FocalRows.Force

/-!
# Two bits selected per pair of observations work in all local angular charts
-/

namespace Voronoi.FocalRows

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


variable {c' : Frame R3}

theorem choices (f : Model S p) (b : Frame R3) (i j : Finset S.label) :
    ∃ r : Bool × Bool, ∀ {c : Frame R3}, Valid f b c i j →
      ∀ (s : Scene f) (ε : ℝ) (rep : Finset S.label → Finset S.label),
        Aperture.Mode (angular s b c ε rep) i r.1 r.2 := by
  by_cases a : ∀ c, Valid f b c i j → Pitch.Large f i (slope f i (ang f c i))
  · by_cases d : ∃ c, Valid f b c i j
    · obtain ⟨c,x⟩ := d
      rcases Pointer.precise_ends x.fixed.mem x.fixed.here x.fixed.low x.fixed.top
          x.caps (Clasp.unit f b c i) with h|⟨e,u⟩
      · have g := a c x
        unfold Pitch.Large at g
        linarith only [g,f.pl x.fixed.mem,h]
      refine ⟨(!e,true),fun {c'} y _ _ _ => ⟨by simp,fun _ => ⟨a c' y,?_⟩⟩⟩
      simp only [Bool.not_not]
      exact x.transfer y u (a c' y)
    exact ⟨(false,false),fun {_} x => (d ⟨_,x⟩).elim⟩
  push Not at a
  obtain ⟨c,x,d⟩ := a
  refine ⟨(false,false),fun {c'} y _ _ _ => ⟨fun _ => ?_,by simp⟩⟩
  change Pointer.allowance f i (slope f i (ang f c' i)) ≤ _
  unfold Pitch.Large at d
  linarith only [d,y.compare x,f.pl x.fixed.mem]

def mode (f : Model S p) (b : Frame R3) (i j : Finset S.label) := (choices f b i j).choose

theorem Valid.mode (x : Valid f b c i j) :
    Aperture.Mode (angular s b c ε rep) i (mode f b i j).1 (mode f b i j).2 :=
  (choices f b i j).choose_spec x s ε rep

end
end Voronoi.FocalRows
