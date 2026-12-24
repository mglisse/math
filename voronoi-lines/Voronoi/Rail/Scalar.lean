import Voronoi.Rail.Turn

/-!
# An observation can aim at any later connected use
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

theorem toward_scalar (c : Slabs.Hub s I zone b ε K₀ n q)
    (mi : i ∈ I) (mj : j ∈ I) (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j)
    (a : f.R.long e i = f.R.long e x₀.val)
    (r : s.coarse i = s.coarse x₀.val)
    (l : stamp f zone b i < stamp f zone b x₀.val)
    (t : Voyage.Room (rows s I zone b q) e x₀ y₀)
    (v : s.coarse j = s.coarse y₀.val) :
    Toward s x i j (orient ε e) := by
  have y : x = f.R.atEnd e y₀.val :=
    (hx.trans (congrArg Prod.fst a)).trans (Voyage.Room.common t)
  exact toward (c.mem mj) (c.mem y₀.property) (hy.symm ▸ (f.roles.long (c.mem mj) e).left)
    (y.symm ▸ (f.roles.long (c.mem y₀.property) e).left) v (unit c.aim.sign e)
    (held (c.mem mi) hx y (c.held mi a r l t) (Voyage.cheap c.toClock mi))

theorem reverse_scalar (c : Clock s I zone b ε K₀ n)
    (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j) (hz : x = f.R.atEnd e k)
    (d : s.coarse j = s.coarse k)
    (a : Ahead f zone b k i) (p : |τ| = 1)
    (g : Rim.size s j < Rim.size s i)
    (l : Toward s x i j (orient ε e))
    (r : Toward s x i k (orient ε e)) (w : Toward s x k i (orient ε e)) :
    -(τ*Rim.station S x i j) ≤ S.d i/1000+100*Rim.size s j := by
  have z := unit c.aim.sign e
  have v : Rim.size s k < Rim.size s i := (congrArg Node.radius d.symm).trans_lt g
  have u := close (c.mem mk) (c.mem mi) z w r
  rw [max_eq_right v.le] at u
  exact decide_side (c.mem mi) (c.mem mk) (c.mem mj)
    (hy.symm ▸ (f.roles.long (c.mem mj) e).left)
    (hz.symm ▸ (f.roles.long (c.mem mk) e).left) d z p l
    (scalar c mk mi hz hx a ((s.scale (c.mem mk)).le.trans v.le) u)

end
end Voronoi.Rail
