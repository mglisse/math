import Voronoi.SoftTests.Charts

/-!
# Large and small aspect ratios
-/

namespace Voronoi.SoftTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Copies ShortPairs Soft
variable {r κ : ℝ}

theorem caps (p : Caps K δ B κ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (h : Guard.Bound (χ:=χ) (Charts K η δ B) (Rate μ 2)) :
    Guard.Bound (χ:=χ) (Patches K η B) (Rate μ 2) := by
  let Q : Sample R3 χ → Prop := fun S => ∃ D₀ a t, Patch S D₀ a K η B ∧ Measurements S a t ∧
    ∀ i ∈ S.M, 64*a i ≤ κ
  have slim : Guard.Bound (χ:=χ) Q (Rate μ 2) := by
    refine Paths.by_direction (p.narrow h) p.pos (by linarith only [p.small]) ?_
    rintro S ⟨D₀,a,t,b,m,r⟩
    refine ⟨a,t,m,r,?_⟩
    intro I sub N _ _ z v
    exact ⟨D₀,a,t,(b.sub sub).face N,(m.sub sub).face N,z,v,fun _ l => r _ (sub l)⟩
  have hi := Breadths.count pv pz (show 0 < κ/64 by have := p.pos; positivity)
  refine slim.split hi ?_
  rintro S ⟨D₀,a,t,b,m⟩
  let k := fun i => decide (64*a i ≤ κ)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · exact .inl ⟨D₀,a,t,b.sub sub,m.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j l
  have m₀ : ¬64*a j ≤ κ := fun x => z ((mem_fiber.mp l).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub l)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub l)).le

end
end Voronoi.SoftTests
