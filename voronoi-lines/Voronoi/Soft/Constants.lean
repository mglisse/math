import Voronoi.Soft.Caps

/-!
# Selecting the short chord and angle thresholds
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

theorem patches {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) :
    ∃ B, 0 < B ∧ ∀ K : ℝ, 1 ≤ K →
    ∃ η, 0 < η ∧ 1000000000*(factor K)^2*η ≤ 1 ∧ Guard.Bound (χ:=χ) (Patches K η B) (Agreement.Bound j₀) := by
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
  exact ⟨η,pe,(le_div_iff₀' (by positivity)).mp q,l.patches V P (pv _) pz (charts V pv pz d r)⟩

end
end Voronoi.Soft
