import Voronoi.Exposure.Allowance

/-!
# Uniform control of projections in a fixed ball
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {q : ℕ} {safe : Safety S} {G : TestGraph S q} {e : G.edge}

theorem foot_cont {ξ : Type} [TopologicalSpace ξ] {F : ξ → Site R3} {Y : ξ → R3}
    (h : Continuous F) (e : Continuous Y) :
    Continuous (fun z => (F z).foot (Y z)) := by
  unfold Site.foot Site.atStation Site.station
  fun_prop

theorem tube {ξ : Type} [TopologicalSpace ξ] {p : ξ} {W : Set (ξ × R3)}
    (o : IsOpen W) (sub : ∀ X, (p,X) ∈ W) (R : ℝ) :
    ∀ᶠ B in 𝓝 p, ∀ X : R3, ‖X‖ ≤ R → (B,X) ∈ W := by
  have incl : ({p} : Set ξ) ×ˢ Metric.closedBall (0:R3) R ⊆ W := by
    rintro ⟨B,X⟩ ⟨e,_⟩
    change B = p at e
    subst B
    exact sub X
  obtain ⟨U,V,openU,_,h,w,k⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) o incl
  filter_upwards [openU.mem_nhds (h (Set.mem_singleton p))] with B m X a
  exact k ⟨m,w (Metric.mem_closedBall.mpr ((dist_zero_right X).trans_le a))⟩


theorem projected (S : Sample R3 (some d)) (R : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ Y in 𝓝 (start S), ∀ i X, ‖X‖ ≤ R → ‖(Y.1 i).foot X-(S.L i).foot X‖ ≤ ε := by
  refine eventually_all.mpr fun i => ?_
  let W := {z : Layout S × R3 | ‖(z.1.1 i).foot z.2-(S.L i).foot z.2‖ < ε}
  have o : IsOpen W :=
    isOpen_lt ((foot_cont (show Continuous (fun z : Layout S × R3 => z.1.1 i) by fun_prop)
      continuous_snd).sub (foot_cont continuous_const continuous_snd)).norm continuous_const
  have v (X) : (start S,X) ∈ W := by
    change ‖(S.L i).foot X-(S.L i).foot X‖ < ε
    simpa using p
  filter_upwards [tube o v R] with Y q X a
  exact le_of_lt (q X a)

end
end Voronoi.Exposure
