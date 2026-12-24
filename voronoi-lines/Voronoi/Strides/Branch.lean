import Voronoi.Strides.Shift

/-!
# Local hypotheses along one spatial branch
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {ι κ₀ : Type} [PartialOrder ι]
variable {E₀ : ι → Finset (S.label × S.label)} {p q w : ι}

/-- Smaller nodes in the partial order are larger spatial cells.
Only cells actually used by an edge have to satisfy the estimates.
In particular multiple observations at incomparable nodes are allowed. -/
structure Branch (S : Sample R3) (ε : ℝ) (t : Finset S.label → ℝ)
    (E₀ : ι → Finset (S.label × S.label)) where
  scale : ι → ℝ
  center : ι → R3
  obs : ι → S.label → S.label → Finset S.label
  sides : ∃ side : S.label → Prop, ∀ ⦃v x y⦄, (x,y) ∈ E₀ v → side x ∧ ¬side y
  hit : ∀ ⦃v x y⦄, (x,y) ∈ E₀ v → S.Hit (obs v x y) x y
  cover : ∀ ⦃v w⦄, v ≤ w → ∀ ⦃x y⦄, (x,y) ∈ E₀ w →
    ‖S.Q (obs w x y) x-center v‖ ≤ scale v ∧
    ‖S.Q (obs w x y) y-center v‖ ≤ scale v ∧ S.d (obs w x y) ≤ scale v
  jump : ∀ ⦃w v⦄, v < w → ∀ ⦃x y⦄, (x,y) ∈ E₀ w → (x,y) ∈ E₀ v →
    Repeat S t (obs w x y) (obs v x y) x y
  small : ∀ ⦃w v⦄, v < w → ∀ ⦃x y⦄, (x,y) ∈ E₀ v → 2*scale w ≤ ε*t (obs v x y)
  gap : ∀ ⦃v w p⦄, v < w → w < p → ∀ ⦃x y u z⦄, (x,y) ∈ E₀ w → (u,z) ∈ E₀ v →
    10^20*t (obs w x y)*(max (S.d (obs w x y)) (20*(2*scale p)))^2 ≤
      t (obs v u z)*S.d (obs w x y)^2

namespace Branch
variable (a₀ : Branch S ε t E₀)
include a₀

theorem near (l : p ≤ w) (g : q < w) (e : (x,y) ∈ E₀ w) (f : (x,y) ∈ E₀ q) :
    ‖S.Q (a₀.obs q x y) x-a₀.center p‖ ≤ 2*a₀.scale p ∧
    ‖S.Q (a₀.obs q x y) y-a₀.center p‖ ≤ 2*a₀.scale p := by
  obtain ⟨l₁,l₂,d⟩ := a₀.cover l e
  have r := a₀.jump g e f
  constructor
  · have u := norm_sub_le_norm_sub_add_norm_sub (S.Q (a₀.obs q x y) x)
      (S.Q (a₀.obs w x y) x) (a₀.center p)
    linarith only [u,r.left,l₁,d,norm_nonneg (S.Q (a₀.obs w x y) x-a₀.center p)]
  have u := norm_sub_le_norm_sub_add_norm_sub (S.Q (a₀.obs q x y) y)
    (S.Q (a₀.obs w x y) y) (a₀.center p)
  linarith only [u,r.right,l₂,d,norm_nonneg (S.Q (a₀.obs w x y) y-a₀.center p)]

end Branch

end
end Voronoi.Strides
