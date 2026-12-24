import Voronoi.Mount.Order

/-!
# Below the threshold charge to one dyadic radius band
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem inside (o : 1 ≤ K) {A : Annuli b (16*K)}
    (z : ∀ e ∈ H, Witnessed p.place (pairs S) A e) (c : Copies H L)
    (low : 2*A.core < p.R) (hi : ∀ t, 2*A.hi t < p.R)
    (test : ∀ {i : ℕ} {F : Finset (Edge S)} {P : ListData (p.plan.block i) b K},
      P.Valid F L → Cheap F C) : Cheap H (C*(2*1)) := by
  obtain ⟨B,h⟩ := p.plan.trials A (fun e l => p.local_test (z e l) low hi)
  exact B.inner o p.wide (by rw [h]; exact hi) (by rw [h]; exact low) c test

end Base

end
end Voronoi.Mount
