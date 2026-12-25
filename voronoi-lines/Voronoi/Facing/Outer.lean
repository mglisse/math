import Voronoi.Facing.Depth

/-!
# Rays at a particular observation on an outer annulus
-/

namespace Voronoi.Facing

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

theorem outer (p : Setup c ε η J) (high : 100*c ≤ δ)
    (e : Pin S ε s D i x y z) (d : 0 < D)
    (e₀ : Pin S ε s E j x y z') (size : S.d j ≤ E)
    (a₀ : Swing c E (S.r j) (normal S j z') f.N a b)
    (move : c*E/(4*S.r j) ≤ a-b)
    (small : 100*(a-b) ≤ c*c*c*‖normal S i z-f.N‖)
    (pos : 0 < ‖normal S i z-f.N‖) (cap : ‖normal S i z-f.N‖ ≤ c)
    (or₀ : c*D ≤ 4*S.r i*‖normal S i z-f.N‖ ∨
      Clearance c s (S.r j) (S.r i) (normal S j z') (normal S i z))
    (near : ‖(S.L z).u-f.e‖ ≤ c) (u : ‖V‖ = 1)
    (test : 2*c*‖normal S i z-f.N‖ ≤ inner ℝ V (normal S i z-f.N))
    (side : 0 ≤ inner ℝ f.T V) :
    ‖Polar.ray f.N (S.X i)-f.T‖ < δ := by
  have t := tilt p e₀ size a₀ move small _ e.first
  have skim := tangent p (norm_normal e.hit.mem e.mem) cap (normal_orth S i z) near t
  rw [center e.hit.mem z]
  exact ray_near p high (S.positive_r _ e.hit.mem) pos
    (e.near.trans (advance p e d e₀ size a₀ small pos or₀)) (close p pos u test side skim)

open Ribbon (Edges Rows)

structure Directional (d₀ : Steps S c ε η J s w F n) (V : R3) : Prop where
  unit : ‖V‖ = 1
  value : ∀ i e, d₀.t i e = inner ℝ V (normal S (d₀.row i e) (d₀.which i e))
  move : ∀ ⦃i j⦄, i < j → ∀ e f,
    c*w (d₀.row i e)/(4*S.r (d₀.row i e)) ≤ d₀.t i e - d₀.t j f
  incline : ∀ ⦃i j⦄, i < j → ∀ e f,
    2*c*‖normal S (d₀.row i e) (d₀.which i e)-normal S (d₀.row j f) (d₀.which j f)‖ ≤
      d₀.t i e - d₀.t j f

def toward (V : R3) (u : Bool) := if u then V else -V

theorem unit_toward (u : Bool) (a : ‖V‖ = 1) : ‖toward V u‖ = 1 := by
  cases u <;> simp [toward,a]

end
end Voronoi.Facing
