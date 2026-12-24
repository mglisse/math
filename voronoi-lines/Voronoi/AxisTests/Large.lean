import Voronoi.AxisTests.Away

/-!
# The case with no contact near the origin
-/

namespace Voronoi.AxisTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Trials
variable {τ : ℝ}

theorem large (pv : Current.Profile μ V) (pos : 0 < γ) (g : γ ≤ 201) :
    Plain μ (χ:=χ) (fun S => Positioned S ∧ AllLarge γ S) := by
  refine ⟨100*201/γ,_,fun h => (V h).price (V h).need,pv.need,pv.cap _,?_⟩
  rintro h q S ⟨sm,large⟩ A
  let V := V h
  refine (A.progress_with (V.test q) le_rfl pos (by norm_num : (0:ℝ) < 201) g
    (by rw [mul_div_cancel₀ _ pos.ne']) ?_)
  intro x y g t
  obtain ⟨i,hi,m⟩ := g t
  exact ⟨i,hi,m,fun _ e => ⟨large _ m.mem _ (m.mem_of e),sm _ m.mem _ (m.mem_of e)⟩⟩

end
end Voronoi.AxisTests
