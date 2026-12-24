import Voronoi.Clusters.Caps
import Voronoi.Chords.Constants

/-!
# Choosing all local thresholds before seeing the sample
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

theorem patches (V : Motion χ) (P : Angles χ) (pk : 1 ≤ K) :
    ∃ η, 0 < η ∧ 1000000000*K^2*η ≤ 1 ∧ Guard.Bound (χ:=χ) (Patches K η) := by
  obtain ⟨B,A,J,R,⟨d⟩⟩ := Chords.parameters P (by norm_num : (0:ℝ) < 1/20) (by norm_num)
  have pb := d.room.pb
  have pd := (P.atQ 0).pos
  have k := one_pos.trans_le pk
  let M := max (100*K) (100*B*K)
  let κ := min (1/1000) (min ((1/20)/(20*B)) (((P.atQ 0).δ*((1/20)/2))/402))
  have p : 0 < κ := by unfold κ; positivity
  have pm : 0 < M := by unfold M; positivity
  let η := min (min ((1/20)^2/10000) (1/(10*M))) (min (κ/(64*K)) (1/(1000000000*K^2)))
  have pe : 0 < η := by unfold η; positivity
  have b : η ≤ (1/20)^2/10000 := (min_le_left _ _).trans (min_le_left _ _)
  have h : η ≤ 1/(10*M) := (min_le_left _ _).trans (min_le_right _ _)
  have z : η ≤ κ/(64*K) := (min_le_right _ _).trans (min_le_left _ _)
  have q : η ≤ 1/(1000000000*K^2) := (min_le_right _ _).trans (min_le_right _ _)
  have r : Factor K B M η :=
    ⟨pk,pb,le_max_left _ _,le_max_right _ _,pe,by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h⟩
  have l : Caps K η (P.atQ 0).δ B κ := by
    have t : κ ≤ (1/20)/(20*B) := (min_le_right _ _).trans (min_le_left _ _)
    have w : κ ≤ ((P.atQ 0).δ*((1/20)/2))/402 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨pk,p,by linarith only [show κ ≤ 1/1000 from min_le_left _ _],
      by linarith only [(le_div_iff₀ (by positivity : 0 < 20*B)).mp t],
      by linarith only [w],
      by linarith only [(le_div_iff₀ (by positivity : 0 < 64*K)).mp z],pb⟩
  exact ⟨η,pe,by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp q,
    l.patches (charts V d r b)⟩

end
end Voronoi.Clusters
