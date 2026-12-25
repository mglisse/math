import Voronoi.StationRoots.Prepared
import Voronoi.Exposure.Standard

/-!
# Using a smaller angular aperture
-/

namespace Voronoi.StationRules

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

theorem mono (f g : Fin b → ℝ) (l : z ≤ δ) {x y : S.label}
    (a : Polar.Across S N z f g x y) : Polar.Across S N δ f g x y := by
  intro t
  obtain ⟨i,w,v⟩ := a t
  exact ⟨i,⟨w.hit,w.height,w.pos,w.cap.trans l,fun _ e => (w.small _ e).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,v⟩

def shrink (P : Angles (some d)) (h : 0 < z) (l : z ≤ P.δ) : Angles (some d) where
  δ := z
  pos := h
  small := l.trans P.small
  K := P.K
  large := P.large
  b := P.b
  l := P.l
  many := P.many
  cover u S N p a c t v w := (P.cover u S N p a c t v w).mono (fun _ _ => mono a c l)
  labels := P.labels
  slow := P.slow
  bound q S N p a c t v w := (P.bound q S N p a c t v w).mono (fun _ _ => mono a c l)

end
end Voronoi.StationRules
