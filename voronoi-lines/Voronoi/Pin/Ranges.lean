import Voronoi.Pin.Align
import Voronoi.Bundle.Ranges

/-!
# The bounded number of charges to each supporting pair
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

def tag (τ : ℝ) : ScaleTag τ where
  test L i X s d := Slender L τ i X s d
  pos p := p.pos
  angle p := p.angle

def Good (τ : ℝ) (S : Sample R3) := ScaleTag.Good (tag τ) S

theorem sum_caps (V : Motion) (P : Angles) (a : 0 < τ) (b : 0 < κ)
    (t : Guard.Bound (χ:=none) (InPatch τ κ)) : Guard.Bound (χ:=none) (Good τ) :=
  ScaleTag.count (H:=tag τ) V P a b t

end
end Voronoi.Pin
