import Voronoi.Travel.Scene

/-!
# The angular test with a variable tolerance
-/

namespace Voronoi.Product

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {H₀ ℓ α β γ : ℝ}
variable {g : Finset S.label → Finset S.label} {z₀ : Finset S.label → Fin 4 → S.label}
variable {p₀ : Polar.Test R3 q χ} {b₁ : ℕ} {a₁ : Annuli b₁ K}

/-- The angular case can be tested using the actual change of normal,
even if the projection is far from the origin. -/
def Turned (S : Sample R3 χ) (δ : ℝ) (O N : R3) (i : Finset S.label) (ρ : ℝ) :=
  ∀ x ∈ i, let b := ‖normal S i x-N‖
    ρ ≤ 4*b ∧ b ≤ 4*ρ ∧ b ≤ δ/1000 ∧ ‖S.Q i x-O‖ ≤ δ*(S.r i*b)/8

open Polar

namespace Turned
variable (h : Turned S p₀.δ O N i ρ)
include h

theorem angle (u : ‖N‖ = 1) (l : 0 < ρ) (mi : i ∈ S.M) (hx : x ∈ i) :
    let Y := S.inUnits O one_pos
    Grouping.Angle N (Y.X i) (Y.L x) ‖normal S i x-N‖ (Y.r i) p₀.δ := by
  let Y := S.inUnits O one_pos
  obtain ⟨a,_,b,d⟩ := h _ hx
  have z : 0 < ‖normal S i x-N‖ :=
    pos_of_mul_pos_right (l.trans_le a) (by norm_num : (0:ℝ) ≤ 4)
  have r := Y.positive_r i mi
  have e : ‖(Y.L x).residual (Y.X i)-Y.r i • N‖ = Y.r i * ‖normal S i x-N‖ := by
    rw [Site.normal_offset _ _ _ r,dist_eq_norm]
    change Y.r i*‖normal (S.inUnits O one_pos) i x-N‖ = _
    rw [Guard.normal_shift]
  refine Grouping.angle u r z (by linarith only [b,p₀.small]) p₀.pos p₀.small
    ((Y.s.mark _ mi).radius _ hx) ?_ ?_ ?_
  · linarith only [e,mul_pos r z]
  · linarith only [e,mul_pos r z]
  change ‖(S.inUnits O one_pos).Q i x‖ ≤ p₀.δ*(S.r i/1 * ‖normal S i x-N‖)/8
  rwa [Sample.shift,dist_eq_norm,div_one]

theorem slope (u : ‖N‖ = 1) (l : 0 < ρ) (g : S.Hit i x y) :
    let Y := S.inUnits O one_pos
    Witness Y N p₀.δ i x y ∧
      ρ/32 ≤ Polar.β Y N i ∧ Polar.β Y N i ≤ 16*ρ := by
  let Y := S.inUnits O one_pos
  have r := h.angle u l g.mem g.left
  obtain ⟨a,d,b,_⟩ := h _ g.left
  have f : ρ/32 ≤ Polar.β Y N i := by
    change ρ/32 ≤ (‖Height.h N (Y.X i)‖/Height.z N (Y.X i))
    linarith only [a,r.lower]
  have z := (half_pos (Y.positive_r i g.mem)).trans_le r.low
  refine ⟨⟨⟨g.mem,g.left,g.right,g.ne⟩,z,
    (div_pos l (by norm_num)).trans_le f,
    r.upper.trans (by linarith only [b,p₀.pos]),
    fun _ e => (h.angle u l g.mem (g.mem_of e)).small⟩,f,?_⟩
  change (‖Height.h N (Y.X i)‖/Height.z N (Y.X i)) ≤ _
  linarith only [d,r.upper]

end Turned

end
end Voronoi.Product
