import Voronoi.Opposite.Distance
import Voronoi.Opposite.Direct
import Voronoi.Soft.Supply

/-!
# A direct estimate at a common small endpoint
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

namespace Test
variable (b : Test S a M T i x u)
include b

theorem ready (p : Setup S a t K) (pb : 0 < B) (big : 17*B ≤ M) (small : M*a i ≤ 1)
    (long : 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) (near : ‖S.Q i x‖ ≤ s)
    (reach : length S i x u+2*s ≤ T) :
    Chords.ReadyAt S c B (fun _ => s) i x y := by
  refine ⟨long,near,?_⟩
  intro n I m h k
  refine .inr (.inr ⟨M*(a i*S.d i),mul_pos b.pm (mul_pos b.pa b.pd),?_,
    fun j ord => b.views m (h j) ?_ ?_ ord,Soft.covers p m pb big⟩)
  · linarith only [mul_le_mul_of_nonneg_right small b.pd.le,b.pd]
  · exact p.normals i m.hit.mem _ m.hit.left _ (h j).hit.mem _ (h j).hit.left
  unfold ShortPairs.length at reach
  linarith only [near,k j,reach,norm_sub_le (S.Q i x) (S.Q (I j) x),
    norm_sub_le_norm_sub_add_norm_sub (S.Q i u) (S.Q i x) (S.Q (I j) x)]

end Test

end
end Voronoi.Opposite
