import Voronoi.Exposure.ChartRule
import Voronoi.Log.Wide

/-!
# Pairs at comparable scales of the two feet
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

open Local
variable {κ ε δ : ℝ} {O T P U X : R3} {A : Annuli n κ} {s : Scale R3}

open Log
variable {K γ J μ ξ u v : ℝ} {D : ℕ} {f : Frame R3} {Q R B : R3}

namespace Foot

theorem wide (d : ℕ) (test : Tight.CloseTest R3 q D (4+1) 1 ε) :
    Log.Foot.Test R3 q (charge q D d) (ε/2) (some d) := by
  have p := half_pos test.pos
  refine ⟨p,by linarith only [test.small],?_⟩
  intro S s O T κ n A f fine dir unit axis
  obtain ⟨Y,r,good⟩ := realize (room S s O p A)
  let order := fun k => slope s f O T (A.lo k) ∘ Y.1
  refine ⟨order,order,?_⟩
  intro G z
  have w : Trail G s O T (ε/2) A := ⟨unit,fine,z.outer⟩
  exact w.tight p (by linarith) good r (by norm_num : (0:ℝ) < 4)
    test dir (by norm_num) axis (fun i => (z.entry i).1) (fun i => (z.entry i).2)

theorem comparable (d : ℕ) (cuts : AnnularCuts R3 q D) {η : ℝ} (pe : 0 < η) :
    ∃ α₀ θ₀ : ℝ, 0 < α₀ ∧ 0 < θ₀ ∧ ∀ {α θ ζ}, α ≤ α₀ → θ ≤ θ₀ → ζ ≤ 1/2 →
      ∃ n l K, ∀ u, NearFoot.Comparable R3 u n l η α θ ζ K (some d) := by
  obtain ⟨_,c⟩ := Tight.uniform cuts (by norm_num : (1:ℝ) ≤ 4+1) (by norm_num : (0:ℝ) < 1)
  exact Log.Foot.comparable_with Frame.euclidean (wide d c)
    (fun h => Chart.rule d cuts h) pe

end Foot

end
end Voronoi.Exposure
