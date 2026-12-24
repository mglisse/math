import Voronoi.Dates.Limit
import Voronoi.Tandem.Spatial

/-!
# Turning a schedule into an inner spatial test
-/

namespace Voronoi.Dates

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section


open Nearest Budget Orders Short Transverse Ribbon Tier Tandem
variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

theorem draw (p : Cover (fun Y => Schedule Y b L) m S) :
    Draw ℝ (b+1) 3 L m S := by
  obtain ⟨f,c,q⟩ := p
  refine ⟨f,c,?_⟩
  intro I s h d
  obtain ⟨r,k,l⟩ := q I s h d
  exact realize k l

variable [MetricSpace E]

theorem plan {v : ℕ → ℕ → ℕ}
    (p : RadiusPlan S T w a b m R (v (levels S.n)) g) :
    Tandem.Plan S T w ℝ a (b+1) m R 3 (fun h => v h h) (g (levels S.n)) :=
  ⟨⟨p.task.toGauge,p.task.local_test,p.task.terminal⟩,
    fun I h Z e t => draw (p.leaf I h Z e t)⟩

end
end Voronoi.Dates
