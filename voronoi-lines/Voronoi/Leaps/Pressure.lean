import Voronoi.Leaps.Size

/-!
# A pressure gap after two more short chords
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}

/-- No width of a later short chord enters the test. The earlier point
controls it using the distance traveled and one fixed direction gap. -/
theorem pressure (m : Measurements S a t) (p : Row S a w O i x y) (q : Row S a w O j x y)
    (r : Row S a w O k x y) (g : Stations.Caps S f)
    (sj : Sign S a f j x s₁) (sk : Sign S a f k x s₁) (tiny : Tiny S a i x y)
    (before : w i ≤ length S j x y) (after : w j ≤ w k)
    (gap : 201*length S j x y ≤ length S k x y)
    (late : TwoScales.Small S O (length S k x y) k (TwoScales.head e x y)) :
    10^25*t i < w k := by
  obtain ⟨d,b,u,c,v⟩ := first p m tiny rfl rfl
  rw [←c]
  exact jump p q r g sj sk d b u (p.low.trans before) after gap late v

end
end Voronoi.Leaps
