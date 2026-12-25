import Voronoi.Facing.Steps
import Voronoi.Exponent.PolarScales

/-!
# Measurements that persist under small perturbations
-/

namespace Voronoi.Sectors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Polar Facing
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ} {p : Parameters R3 q} {l₁ l₂ : ℝ}

structure Sight (S : Sample R3 χ) (p : Parameters R3 q) (f : Frame R3)
    (a b : ℝ) (i : Finset S.label) (x y : S.label) : Prop where
  sees : Witness S f.N (p.δ/2) i x y
  range : β S f.N i ∈ Set.Ioo a b
  ray : ‖Polar.ray f.N (S.X i)-f.T‖ < p.δ

theorem Sight.window (v : Sight S p f a b i x y) :
    Window S.L f p a b x y (S.X i) := by
  refine ⟨⟨v.sees.height,v.sees.pos,?_,?_⟩,Set.Ioo_subset_Icc_self v.range,v.ray⟩
  · exact v.sees.cap.trans (half_le_self p.pos.le)
  exact fun _ e => (v.sees.small _ e).trans
    (mul_le_mul_of_nonneg_right (half_le_self p.pos.le) (norm_nonneg _))

/-- All original observations are retained. The time map records
where they came from. Its order here is by size of slope. -/
structure Bundle (p : Parameters R3 q) (c : ℝ) (row : Rows S F n) (b : ℕ) where
  f : Frame R3
  A : Fin b → ℝ
  C : Fin b → ℝ
  step : Fin b → Fin n
  seq : Intervals p A C
  sees : ∀ i e, Sight S p f (A i) (C i) (row (step i) e) e.val.1 e.val.2
  dir : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-f.e‖ ≤ c

end
end Voronoi.Sectors
