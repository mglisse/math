import Voronoi.Bearings.Columns

/-!
# The point assigned to either end applies in a retained interval
-/

namespace Voronoi.Bearings

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

open Azimuth
variable {C₁ : Departure.Gauge} {A₁ : Departure.Net C₁}
variable {Z₁ : S.label → R3} {μ ν : ℝ} {a₁ b₁ : Fin n → ℝ}

theorem span (i₀ : i ∈ S.M) (mx : x ∈ i) (mz : z ∈ i) (pos : 0 < δ)
    (short : S.d i ≤ p.ε*(S.r i*δ/4)) : dist (normal S i x) (normal S i z) ≤ δ/4 := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ i₀)
  rw [dist_eq_norm,same_station i₀,← mul_div_assoc]
  exact (Aspect.span i₀ mx mz).trans (short.trans
    (mul_le_of_le_one_left (by have := S.positive_r _ i₀; positivity)
      (by linarith only [p.tiny])))

theorem Centered.foot {J₁ : Finset S.label → Prop}
    (d : Centered S B (p.ε/16) N s z Z c J₁) (sel : J₁ i)
    (a : Again S z i k) (start : dist (normal S k z) N ≤ s)
    (eq : δ = dist (normal S i x) N) (pos : 0 < δ) (far : 2*B ≤ δ)
    (small : 100*s ≤ δ) (mx : x ∈ i) (short : S.d i ≤ p.ε*(S.r i*δ/4))
    (l : α ≤ δ/8) (u : 4*δ ≤ β) (free : Clear c α β) :
    dist (S.Q i z) Z ≤ p.ε*(S.r i*δ/4) := by
  obtain ⟨y,e,f⟩ := a
  have b := span e.mem mx e.left pos short
  have diff : δ/2 ≤ turn S z i k ∧ turn S z i k ≤ 2*δ := by
    unfold turn
    have t := dist_triangle (normal S i x) (normal S i z) N
    have t' := dist_triangle (normal S i z) (normal S i x) N
    rw [dist_comm (normal S i z) (normal S i x)] at t'
    constructor
    · linarith only [start,eq,pos,small,b,t,dist_triangle (normal S i z) (normal S k z) N]
    linarith only [start,eq,pos,small,b,t',dist_triangle_right (normal S i z) (normal S k z) N]
  have ret : Returns S B N s z i k :=
    ⟨⟨y,e,f⟩,start,by linarith only [diff.1,small,pos],by linarith only [diff.1,far]⟩
  apply (d sel ret ?_).trans
  · have r := mul_pos p.pos (S.positive_r _ e.mem)
    linarith only [mul_le_mul_of_nonneg_left diff.2 r.le,mul_pos r pos]
  rcases free with v|v
  · right
    linarith only [v,l,diff.1]
  left
  linarith only [v,u,diff.2]

end
end Voronoi.Bearings
