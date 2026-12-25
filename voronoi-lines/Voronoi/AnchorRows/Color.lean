import Voronoi.AnchorRows.Series

/-!
# Testing one choice of side and color
-/

namespace Voronoi.AnchorRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

variable {f : ℕ → ℕ} {u : Bool × Fin q}

structure Ready (d : ℕ) (H G K η : ℝ) (b : ℕ) (f : ℕ → ℕ) : Prop where
  test : PinnedScale.Test d K H b f
  high : 1 ≤ H
  gap : H ≤ G
  py : 0 < η
  small : 20000 ≤ η*G
  big : 100 ≤ K
  pos : 0 < b

theorem single (cfg : Ready d H G K η b f) (rule : PinnedScale.Law S w tag η K)
    (tall : ∀ i ∈ S.M, H*S.d i ≤ S.r i) (p : Series T V E L w Y G)
    (many : b ≤ n) (s : ∀ e ∈ E, ∀ i, Same T w Y G tag e i u) :
    ThinAt V E (f L) := by
  obtain ⟨a,j⟩ := u
  cases a
  · exact cfg.test (j₀:=j) many cfg.gap tall
      ⟨p,rule,cfg.high.trans cfg.gap,cfg.py,cfg.small,cfg.big,fun _ m i => (s _ m i).1,
        fun _ m i => (s _ m i).2⟩
  exact flip_thin (cfg.test (j₀:=j) many cfg.gap tall
    ⟨series p,rule,cfg.high.trans cfg.gap,cfg.py,cfg.small,cfg.big,fun _ m i => (s _ m i).1,
      fun _ m i => (s _ m i).2⟩)

end
end Voronoi.AnchorRows
