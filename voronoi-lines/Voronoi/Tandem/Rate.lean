import Voronoi.Tandem.Combine

/-!
# Counting with a bounded number of classes
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

theorem draw (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (m : ℕ) (j : 1 ≤ J) (t : Rate μ 1 x) (c : Rate μ 2 g) :
    Guard.Bound (χ:=χ) (fun S => Draw E (x (levels S.n)) J (g (levels S.n)) m S) (Rate μ 2) := by
  obtain ⟨f,h,s⟩ := count_cover m (Crown.placed (χ:=χ) E j t c)
  refine ⟨f,h,?_⟩
  rintro S ⟨u,l,v⟩
  exact s S ⟨u,l,fun I a => v I a⟩

end
end Voronoi.Tandem
