import Voronoi.Wing.Common
import Voronoi.Aperture.Tests

/-!
# Reduction to two ordered edges on either side of a fixed contact
-/

namespace Voronoi.Wing

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ T K R ρ κ η J : ℝ}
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
open Ledge Endpoint Departure Pitch Timeline
variable {ι : Type} {M : ℕ} {E V : Finset (ι × ι)} {L : ι → S.label}
variable {r : Fin h → ι × ι → I} {u v w : Fin h} {l a : Fin h → ℝ}
variable {z : Setup f} {A B C D : ι × ι} {G : Fin h → S.label → ℝ}
variable {strong : Bool}
open Aperture
variable {d : Bool}

def Last (χ : Option ℕ) :=
  ∀ {S : Sample R3 χ} {p : Plot.Parameters χ} {f : Model S p} {z : Setup f}
    {ι : Type} {E : Finset (ι × ι)} {L : ι → S.label} {I : Finset (Finset S.label)} {h : ℕ}
    {r : Fin h → ι × ι → I} {M : ℕ} {b : Frame R3} {l a : Fin h → ℝ}
    {e : Bool} {G : Fin h → S.label → ℝ} {A B C D : ι × ι},
    Pattern z E L r M b l a e true G A B C D → 6 ≤ h → ∀ v, Small z r C (r v D).val → False

def steps (χ : Option ℕ) := Arena.count χ + 6

theorem sufficient (x : Last χ) : Excludes χ (steps χ + 3) := by
  intro S p f z ι E L I r M b l a e strong G A B C D t
  obtain ⟨k,y⟩ := t.clean (n:=steps χ) le_rfl
  let j : Fin (Arena.count χ) ↪o Fin (steps χ) := OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val+1,by unfold steps; omega⟩) (by
      intro i j m
      change i.val+1 < j.val+1
      omega)
  obtain ⟨rfl,v,o⟩ := remain (t.sub k) y j le_rfl (u:=⟨0,by unfold steps; omega⟩)
    (w:=⟨Arena.count χ+1,by unfold steps; omega⟩)
    (fun i => by change 0 < i.val+1; omega)
    (fun i => by change i.val+1 < Arena.count χ+1; omega)
  exact x (t.sub k) (by unfold steps; omega) v o

theorem triples (x : Last χ) (r : ℕ) :
    Guard.Bound (χ:=χ) Needle.Three (Agreement.Bound r) :=
  Aperture.triples (sufficient x) r

end
end Voronoi.Wing
