import Voronoi.CourseCount.Caps

/-!
# Choosing a small cap after fixing the exposure
-/

namespace Voronoi.CourseCount

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

def Pays (d : ℕ) (c ε η R : ℝ) :=
  ∀ {P : Sample R3 (some d) → Prop} {q}, Stable P → Supplies P c ε η R q →
    Guard.Bound P (Rate .height 1)

theorem choose (d : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c}, 0 < c → c ≤ c₀ →
    ∃ ε η R, Setup c ε η R ∧ Pays d c ε η R := by
  obtain ⟨D⟩ := DiameterRows.build d
  obtain ⟨u,v,z⟩ := CourseRows.plan
  refine ⟨min D.c u,lt_min D.reset.size.pos v,?_⟩
  intro c pc cap
  obtain ⟨l,m⟩ := le_min_iff.mp cap
  obtain ⟨ε,η,R,H,t⟩ := z pc m
  obtain ⟨b,j,cfg⟩ := t d
  exact ⟨ε,η,R,cfg.setup,fun a h => all cfg l a h⟩

end
end Voronoi.CourseCount
