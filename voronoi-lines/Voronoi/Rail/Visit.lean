import Voronoi.Rail.Stable

/-!
# Visiting a middle observation from a larger angle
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

theorem reverse_stable {y₁ z₁ : S.label} (z : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (hi : Rim.Entry s e c ε₁ A B α i x y₁)
    (hj : x = f.R.atEnd e j) (hk : Rim.Entry s e c ε₂ C D β k x z₁)
    (d : s.coarse j = s.coarse k)
    (a : 10*α ≤ β) (t : β ≤ 10^60*theta f k) (p : |τ| = 1)
    (g : Rim.size s j < Rim.size s i)
    (l : Toward s x i j (orient ε e))
    (r : Toward s x i k (orient ε e)) (w : Toward s x k i (orient ε e)) :
    -(τ*Rim.station S x i j) ≤ S.d i/1000+100*Rim.size s j := by
  have v := unit y.sign e
  have m : Rim.size s k < Rim.size s i := (congrArg Node.radius d.symm).trans_lt g
  have u := close (z.mem mk) (z.mem mi) v w r
  rw [max_eq_right m.le] at u
  have δ : delta f e k i ≤ 2*β := by
    unfold delta pole
    rw [←hk.left,←hi.left]
    exact (Bearing.move (Bearing.cone hi.aim) (Bearing.cone hk.aim) a).2
  have pt := mul_le_mul_of_nonneg_left a (S.positive_r _ hi.mem).le
  exact decide_side hi.mem hk.mem (z.mem mj) (hj.symm ▸ (f.roles.long (z.mem mj) e).left)
    hk.hit.left d v p l (stable z y mk mi hk.left hi.left (reach hk t) δ
      (hk.span.trans m.le) u (by linarith only [pt,hi.high,Rim.positive s i]))

end
end Voronoi.Rail
