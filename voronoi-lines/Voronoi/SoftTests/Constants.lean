import Voronoi.SoftTests.Caps

/-!
# Selecting constants for all charts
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

theorem patches (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    ∃ B, 0 < B ∧ ∀ K : ℝ, 1 ≤ K →
    ∃ η, 0 < η ∧ 1000000000*(factor K)^2*η ≤ 1 ∧ Guard.Bound (χ:=χ) (Patches K η B) (Rate μ 2) := by
  obtain ⟨B,A,J,R,⟨d⟩⟩ := Chords.parameters P (by norm_num : (0:ℝ) < 1/20) (by norm_num)
  have pb := d.room.pb
  refine ⟨B,pb,?_⟩
  intro K pk
  have pd := (P.atQ 0).pos
  have k := one_pos.trans_le pk
  have pf : 0 < factor K := one_pos.trans_le (factor_big pk)
  have ps : 0 < scale B := by unfold scale; positivity
  let κ := min (min (1/1000) (1/scale B))
    (min ((1/20)/(20*B)) (((P.atQ 0).δ*((1/20)/2))/402))
  have p : 0 < κ := by unfold κ; positivity
  let η := min (min ((1/20)^2/10000) (1/(20000*scale B*K)))
    (min (1/(1000000000000*K)) (1/(1000000000*(factor K)^2)))
  have pe : 0 < η := by unfold η; positivity
  obtain ⟨⟨b,h⟩,z,q⟩ : (η ≤ (1/20)^2/10000 ∧ η ≤ 1/(20000*scale B*K)) ∧
      η ≤ 1/(1000000000000*K) ∧ η ≤ 1/(1000000000*(factor K)^2) := by
    simp only [← le_min_iff]; exact le_rfl
  have r : Parameters K B η := by
    refine ⟨pk,pb,pe,b,?_,?_⟩
    · exact (le_div_iff₀' (by positivity)).mp z
    linarith only [(le_div_iff₀' (by positivity : 0 < 20000*scale B*K)).mp h]
  have l : Caps K (P.atQ 0).δ B κ := by
    obtain ⟨⟨v,u⟩,t,w⟩ : (κ ≤ 1/1000 ∧ κ ≤ 1/scale B) ∧
        κ ≤ (1/20)/(20*B) ∧ κ ≤ ((P.atQ 0).δ*((1/20)/2))/402 := by
      simp only [← le_min_iff]; exact le_rfl
    exact ⟨pk,p,by linarith only [v],(le_div_iff₀' (by positivity)).mp t,
      by linarith only [w],(le_div_iff₀' ps).mp u,pb⟩
  exact ⟨η,pe,(le_div_iff₀' (by positivity)).mp q,caps l pv pz (charts pv pz d r)⟩

end
end Voronoi.SoftTests
