import Voronoi.Pointer.Sample

/-!
# Sharing a scale between the short roles
-/

namespace Voronoi.Pointer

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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem pair (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    Steering.Pair (ball f e mi) (ball f (!e) mi) (f.width i) := by
  refine ⟨by rw [ball,ball,Voronoi.Watch.at_center,Voronoi.Watch.at_center],rfl,?_⟩
  change f.width i = max ‖Voronoi.Watch.perp (S.L (f.R.atEnd (!e) i)) (S.Q i (f.R.atEnd e i))‖
    ‖Voronoi.Watch.perp (S.L (f.R.atEnd e i)) (S.Q i (f.R.atEnd (!e) i))‖
  rw [offset,offset]
  cases e
  · exact max_comm _ _
  rfl

theorem wd (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    ‖Voronoi.Watch.perp (site f (!e) i) (ball f e mi).q‖ ≤ f.width i :=
  (le_max_left ..).trans_eq (pair f mi e).width.symm

theorem ratio (f : Model S p) (mi : i ∈ S.M) (e : Bool) :
    Steering.rate (ball f e mi) (site f (!e) i) = angle f i := by
  rw [Steering.rate,gap]
  rfl

theorem mul (f : Model S p) (mi : i ∈ S.M) :
    f.sigma i*normed f i = angle f i := by
  rw [normed,← mul_div_assoc,mul_comm (f.sigma i),f.identity mi,angle]

theorem ap (f : Model S p) (mi : i ∈ S.M) : 0 < angle f i :=
  div_pos (f.pl mi) (S.positive_r _ mi)

theorem np (f : Model S p) (mi : i ∈ S.M) : 0 < normed f i :=
  div_pos (f.ratio mi) (S.positive_r _ mi)

theorem tp (f : Model S p) (mi : i ∈ S.M) : 0 < theta f i :=
  div_pos (f.pt mi) (S.positive_r _ mi)

theorem nw (f : Model S p) (mi : i ∈ S.M) : 0 ≤ f.width i :=
  (norm_nonneg _).trans (wd f mi false)

end
end Voronoi.Pointer
