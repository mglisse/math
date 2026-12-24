import Voronoi.Breadths.Cap

/-!
# Uniform bound for marks with a distant contact
-/

namespace Voronoi.Breadths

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
open Breadth Bundle ContactOrder
open Ribbon (Edges Rows)
variable {ε τ : ℝ}

theorem count (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (a : 0 < τ) :
    Guard.Bound (χ:=χ) (fun S => Spread S τ) (Rate μ 2) := by
  let c := min (min 1 (P.atQ 0).δ) (min τ (τ^2)) / 1000
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  have b : 1000*c ≤ min (min 1 (P.atQ 0).δ) (min τ (τ^2)) := by unfold c; linarith
  obtain ⟨l,u⟩ := le_min_iff.mp b
  obtain ⟨e,g⟩ := le_min_iff.mp l
  obtain ⟨t,d⟩ := le_min_iff.mp u
  obtain ⟨ε,η,J,p⟩ := Setup.make pc e
  have low := cap pv pz a p (by linarith only [pc,g]) d (by linarith only [pc,t])
  let κ := c/4
  have k : 0 < κ := by unfold κ; positivity
  refine low.split (Turning.all pv pz (by positivity : 0 < 4/(κ^2/2))) ?_
  intro S f
  let y := fun i : Finset S.label =>
    decide (∀ x ∈ i, ∀ z ∈ i, gap (S.L x).u (S.L z).u ≤ κ)
  refine ⟨y,?_⟩
  intro i _
  by_cases e : y i = true
  · exact .inl ⟨fun _ m => f _ (mem_fiber.mp m).1,
      fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e)⟩
  right
  intro j w
  have l : ¬∀ x ∈ j, ∀ z ∈ j, gap (S.L x).u (S.L z).u ≤ κ :=
    fun r => e ((mem_fiber.mp w).2.symm.trans (decide_eq_true r))
  push Not at l
  obtain ⟨x,g,z,l,r⟩ := l
  have s := pow_le_pow_left₀ k.le r.le 2
  rw [gap_sq (S.L x).unit (S.L z).unit] at s
  have w : |inner ℝ (S.L x).u (S.L z).u| ≤ 1-κ^2/2 := by linarith only [s]
  exact ⟨x,g,z,l,Transverse.across (by positivity) (S.L x).unit (S.L z).unit w⟩

end
end Voronoi.Breadths
