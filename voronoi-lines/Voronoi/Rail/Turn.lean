import Voronoi.Rail.Pair

/-!
# One direct estimate on each scalar range
-/

namespace Voronoi.Rail

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

def Ahead (f : Model S p) (zone : Zone) (b : Frame R3) (i j : Finset S.label) :=
  stamp f zone b i + 2*10^6 * Pointer.width f zone i ≤ stamp f zone b j

theorem scalar (c : Clock s I zone b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j) (t : Ahead f zone b i j)
    (l : S.d i ≤ Rim.size s j)
    (m : dist (S.Q i x) (S.Q j x) ≤ 90*Rim.size s j) :
    orient ε e * Rim.station S x j i ≤ S.d i/10^6 := by
  have a := hx.symm.trans hy
  have g : 10^100*Pointer.allowance f i (f.sigma i) ≤ S.d i := Voyage.cheap c mi
  unfold Ahead at t
  cases zone
  · have u := low_room (c.mem mi) (c.mem mj) a (c.window mi) (c.window mj) t
    have v := Pointer.low c.aim (c.mem mi) (c.mem mj) mi a
      (by norm_num : |(1:ℝ)| = 1) (by rw [one_mul]; exact u.1)
      (by linarith only [u.2,room_low (c.mem mi) (c.here _ mi),
        width_pos f (c.mem mi) .low,width_pos f (c.mem mj) .low])
    rw [one_mul] at v
    refine local_bound (c.mem mi) hx hy v g l m ?_
    have z := Voyage.self c mi mj t e
    unfold Rim.size
    linarith only [z,(s.coarse j).pos]
  · have t' : stamp f .middle b i ≤ stamp f .middle b j :=
      by linarith only [t,width_pos f (c.mem mi) .middle]
    refine local_bound (c.mem mi) hx hy
      (Voyage.middle_test c mi mj a t' (fun h => h.elim)) g l m ?_
    have z := Voyage.middle_capacity c mi mj a t'
    unfold Rim.size
    linarith only [z,(s.coarse j).pos]
  exact (c.scalar rfl).elim

end
end Voronoi.Rail
