import Voronoi.Dates.Stages

/-!
# A spatial test followed by an ordered test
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

theorem radius (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {u : ℕ → ℕ → ℕ} (pv : Current.Profile μ V) (s : Rate μ 1 x) (l : Rate μ 1 y)
    (outer : Rate μ 2 (fun h => u h h)) (inner : Rate μ 2 g)
    (p : ∀ S, Q S → ∃ a : R3 → E, ∃ w,
      RadiusPlan S a w (x (levels S.n)) (y (levels S.n)) m R (u (levels S.n)) g) :
    Guard.Bound (χ:=χ) Q (Rate μ 2) := by
  refine spatial E ℝ pv m (R:=R) (J:=3) s (l.add (.const 1)) outer inner ?_
  intro S h
  obtain ⟨a,w,b⟩ := p S h
  exact ⟨a,w,plan (v:=u) b⟩

end
end Voronoi.Dates
