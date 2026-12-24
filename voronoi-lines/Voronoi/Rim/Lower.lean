import Voronoi.Glint.Chords
import Voronoi.Ramp.Width
import Voronoi.Lever.Reach

/-!
# Reading the long direction on an original ball
-/

namespace Voronoi.Rim

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T W K M R ρ κ η J L : ℝ}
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
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}

theorem span (f : Model S p) (e : Bool) (m : i ∈ S.M) :
    S.d i ≤ 4*(S.r i * |Watch.read (normal S i (f.R.atEnd e i)) (S.L (f.R.z i))|) := by
  let h := f.roles.long m e
  let A := atMark m h.left
  have q : S.d i ≤ 2*A.len (S.L (f.R.z i)) := by
    unfold A
    rw [at_length,dist_comm,dist_eq_norm]
    exact f.roles.reach m e
  have t := A.read_lower (v:=S.L (f.R.z i)) (by
    change 2*‖perp (S.L (f.R.z i)) (S.Q i (f.R.atEnd e i))‖ ≤ _
    have d := f.over_height m
    unfold Model.mid at d
    linarith only [q,Glint.bound f h,d,f.ph m])
  change S.d i ≤ 4*(A.r*|Watch.read A.n (S.L (f.R.z i))|)
  linarith only [q,t]

def sign (f : Model S p) (e : Bool) (i : Finset S.label) : Bool :=
  decide (0 ≤ Watch.read (normal S i (f.R.atEnd e i)) (S.L (f.R.z i)))

theorem long (f : Model S p) (e : Bool) (m : i ∈ S.M) :
    Lever.Long (atMark m (f.roles.long m e).left) (S.L (f.R.z i))
      (Pointer.sense (sign f e i)) (S.d i) := by
  have x := f.roles.long m e
  refine ⟨Pointer.sense_abs _,S.positive_d _ m,at_tied m x.left x.right,Glint.upper x,?_⟩
  change S.d i ≤ 4*(S.r i * (Pointer.sense (sign f e i) *
    Watch.read (normal S i (f.R.atEnd e i)) (S.L (f.R.z i))))
  unfold sign
  rw [Lever.eq_abs (Pointer.sense_abs _) (Pointer.positive_sense _)]
  exact span f e m

def size (s : Scene f) (i : Finset S.label) : ℝ := (s.coarse i).radius

theorem positive (s : Scene f) (i : Finset S.label) : 0 < size s i := (s.coarse i).pos

end
end Voronoi.Rim
