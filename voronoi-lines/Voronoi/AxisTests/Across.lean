import Voronoi.AxisTests.Chart

/-!
# Protecting the first and last steps of a series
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
open Nearby Guard
variable {p : Tuning P A H B K c M γ ρ}

theorem across (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) : Rule μ (χ:=χ) (4*K) γ ρ (Cluster A H γ) := by
  obtain ⟨R,b,f,l,slow,test⟩ := chart p pv pz
  refine ⟨max 1 R,_,f,l.add (.const 2),slow,?_⟩
  intro w q S h D sep
  by_cases ne : ∃ x y, D.record x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨U,sub,full,base,W,⟨u,inc,sub'⟩,r⟩ := reserve_subseries (δ:=201) h.sm.1 D (le_refl (b w+2)) (by
    intro i hi j _ t
    have d := mul_le_mul_of_nonneg_right (le_max_left 1 R) (S.positive_d i hi).le
    linarith only [t,d]) ne (fun _ _ g => g) (fun _ _ => True) (fun _ _ _ _ _ => .inl trivial)
  have z := h.sub sub
  have c := p.chart z.toWindow full base
  have t := test w q _ ⟨z,c⟩ (W.take (Nat.le_succ _) (le_max_right _ _))
    ((sep.sub (Z:=W) _ inc sub').take _ _)
  exact t.mono fun _ _ g => (r g).take _ _

end
end Voronoi.AxisTests
