import Voronoi.Clasp.Join

/-!
# Choosing the spare step on either side
-/

namespace Voronoi.Clasp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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

open Pitch Voyage
variable {hard hard' : Prop}

theorem scalar (d : Clock s I .middle b ε K₀ n) (mk : k ∈ I) (mi : i ∈ I)
    (a : f.R.atEnd e k = f.R.atEnd e i)
    (l : stamp f .middle b k ≤ stamp f .middle b i) (x : T ≤ S.d i) :
    Direct f e k i (orient ε e) (basic f k) T := by
  apply direct (Voyage.middle_test d mk mi a l (fun z => z.elim))
  linarith only [Voyage.middle_capacity d mk mi a l,x,s.scale (d.mem mi),S.positive_d _ (d.mem mi)]

theorem angular (d : Batch.Data f I .stable n) (v : Setting f I .stable b ε)
    (mk : k ∈ I) (z : Fixed f k (ang f c k)) (x : Good f i (ang f c i) K)
    (a : f.R.atEnd e k = f.R.atEnd e i) (l : 10^9*ang f c i ≤ ang f c k)
    (p : 0 < T) (y : Brace.Wide T (S.r i*ang f c i)) :
    Direct f e k i (orient ε e) (allowance f k (slope f k (ang f c k))) T := by
  have t := (Pitch.turns x z.good (by linarith only [x.pos,l]) e).2
  rw [Dial.flip] at t
  apply direct (Pointer.accurate v d.mem mk x.mem a z.here z.low z.top t (fun h => h.elim))
  linarith only [y.free p,p,mul_le_mul_of_nonneg_left l (S.positive_r _ x.mem).le,
    mul_pos (S.positive_r _ x.mem) x.pos]

end
end Voronoi.Clasp
