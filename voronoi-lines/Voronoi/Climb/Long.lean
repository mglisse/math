import Voronoi.Climb.Short

/-!
# The upper part of the path on either long pair
-/

namespace Voronoi.Climb

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}

def pair (f : Model S p) (e : Bool) (i : ↥S.M) :=
  ({f.R.atEnd e i,f.R.z i} : Finset S.label)

theorem trails (s : Scene f) (e : Bool) :
    Leaps.LongTrails S f.a f.root 68719476736 (pair f e) Subtype.val
      (fun i => s.first i.val) (fun i => s.middle i.val) := by
  refine ⟨fun i => (s.chain i.property).2.2.2.1,?_,?_,?_⟩
  · intro i a m
    rcases ends m with rfl|rfl
    · exact long f i.property e
    exact reverse (long f i.property e)
  · intro i a m
    have z := f.roles.long i.property e
    rcases ends m with rfl|rfl
    · exact s.initial i.property z.left
    exact s.initial i.property z.right
  intro i a m x eq
  have z := f.roles.long i.property e
  rcases ends m with rfl|rfl
  · exact s.mark i.property (z.mem_of eq)
  exact s.mark i.property (z.mem_of eq.symm)

theorem first_steps (ord : Branches.Traversal w)
    (u : Branches.Steps (short f) (fun i => q₁ i.val) (fun i => s.bottom i.val) w n₀ D₁)
    {q : Finset S.label → s.Cell} (v : ∀ i ∈ S.M, q i ≤ q₁ i) :
    Double.Separated S.M (w ∘ q) (w ∘ s.bottom) f.R.short n₀ (2*D₁) :=
  directed u (fun _ m => ord.mono (v _ m)) (fun _ _ => le_rfl)
    (fun _ m => in_two (f.chord m).hit)

theorem long_steps (ord : Branches.Traversal w)
    (u : Branches.Steps (pair f e) (fun i => s.first i.val)
      (fun i => s.middle i.val) w n₀ D₁) :
    Double.Separated S.M (w ∘ s.first) (w ∘ s.bottom) (f.R.long e) n₀ (2*D₁) :=
  directed u (fun _ _ => le_rfl) (fun _ m => ord.mono ((high s).low _ m))
    (fun _ m => in_two (f.roles.long m e))

end
end Voronoi.Climb
