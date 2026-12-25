import Voronoi.Sectors.Uniform

/-!
# A uniform number of totally ordered steps suffices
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

open Exposure Filter
open scoped Topology
variable {d₁ : ℕ} {S : Sample R3 (some d₁)} {F : S.label → S.label → Prop}
variable {i : Finset S.label} {x y : S.label} {Y : Layout S} {row : Rows S F n}


/-- For all relations and all ordered lists of observations. -/
def Supplies (Y : Layout S) (p : Parameters R3 q) (c : ℝ) (n b : ℕ) :=
  ∀ ⦃F : S.label → S.label → Prop⦄ ⦃ε η J s : ℝ⦄ ⦃w : Finset S.label → ℝ⦄
      (d₀ : Steps S c ε η J s w F n) ⦃V⦄,
    Directional d₀ V → Edges S F → ∀ o, Nonempty (Prepared Y p d₀.row b o)

theorem supply (p : Parameters R3 q) (a : Setup c ε η J)
    (high : 200*c ≤ p.δ) (b : ℕ) :
    ∃ n : ℕ, ∀ S : Sample R3 (some d₁), ∃ Y : Layout S,
      Supplies Y p c (n+1) (b+1) ∧ Good Y (fun _ _ _ _ _ => True) := by
  obtain ⟨K,g⟩ := wide_gap a.pos (4*p.G)
  obtain ⟨D,pack⟩ := Spatial.packing ℝ K
  let m := amount D (2*b+1)
  refine ⟨m*2,?_⟩
  intro S
  obtain ⟨Y,u,good⟩ := realize S p a (m*2+1) (b+1)
  refine ⟨Y,?_,good⟩
  intro F ε η J s w d₀ V v e
  exact u F _ (bundle p g high pack v le_rfl e)

end
end Voronoi.Sectors
