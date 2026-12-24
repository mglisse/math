import Voronoi.Rail.Scalar

/-!
# Using the observation angle in the stable range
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

structure Stable (f : Model S p) (i : Finset S.label) (α : ℝ) : Prop where
  low : 10^16*Pointer.angle f i ≤ α
  top : α ≤ 10^60*theta f i

theorem reach (h : Rim.Entry s e c ε A B α i x y) (l : α ≤ 10^60*theta f i) :
    Stable f i α := by
  refine ⟨?_,l⟩
  rw [Pointer.angle,←mul_div_assoc,div_le_iff₀ (S.positive_r _ h.mem)]
  linarith only [compressed f h.mem,h.high,h.span,f.pl h.mem,Rim.positive s i]

theorem stable (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (mi : i ∈ I) (mj : j ∈ I) (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j)
    (t : Stable f i α) (a : delta f e i j ≤ 2*α)
    (l : S.d i ≤ Rim.size s j)
    (m : dist (S.Q i x) (S.Q j x) ≤ 90*Rim.size s j)
    (z : 100*Rim.size s j ≤ S.r j*(2*α)) :
    orient ε e * Rim.station S x j i ≤ S.d i/10^6 :=
  local_bound (c.mem mi) hx hy
    (accurate y c.mem mi (c.mem mj) (hx.symm.trans hy) (c.here _ mi) t.low t.top a
      (fun h => h.elim))
    (stable_cost (c.mem mi) (c.thin _ mi) (c.here _ mi) t.low t.top) l m z

theorem toward_stable (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (mi : i ∈ I) (mj : j ∈ I) (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j)
    (a : f.R.atEnd e i = f.R.atEnd e x₀.val)
    (r : s.coarse i = s.coarse x₀.val) (v : s.coarse j = s.coarse y₀.val)
    (t : Stable f i α) (m : Voyage.Pairwise a₁)
    (u : ∀ ⦃k⦄, Voyage.Room a₁ e x₀ k → Voyage.Large s α k.val ∧ delta f e i k.val ≤ 2*α)
    (w : Voyage.Room a₁ e x₀ y₀) :
    Toward s x i j (orient ε e) := by
  have x' : x = f.R.atEnd e y₀.val := (hx.trans a).trans (Voyage.Room.common w)
  have g := stable_cost (c.mem mi) (c.thin _ mi) (c.here _ mi) t.low t.top
  refine toward (c.mem mj) (c.mem y₀.property) (hy.symm ▸ (f.roles.long (c.mem mj) e).left)
    (x'.symm ▸ (f.roles.long (c.mem y₀.property) e).left) v (unit y.sign e)
    (held (hard:=False) (c.mem mi) hx x' ?_ g)
  apply Voyage.stable c y mi a m t.low t.top _ u (fun h => h.elim) w
  refine Voyage.precise_start (c.mem mi) (c.mem x₀.property)
    (Voyage.coarse (c.mem mi) (c.mem x₀.property) r e) (u .refl).1 ?_
  rw [←r]
  linarith only [g,s.scale (c.mem mi),S.positive_d _ (c.mem mi)]

end
end Voronoi.Rail
