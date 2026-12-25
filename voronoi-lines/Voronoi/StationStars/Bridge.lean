import Voronoi.StationStars.Advance

/-!
# The angular comparison crosses a second vertex
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

variable {x₀ y₀ z₀ : S.label} {I₂ I₃ : Finset S.label}

theorem bridge (g : Caps S f) (p : S.Hit I x₀ y₀) (q : S.Hit I₂ z₀ y₀)
    (r : S.Hit I₃ z₀ y₀) (h : 1000000000*S.d I ≤ D) (u : 1000000000*S.d I₂ ≤ A)
    (a : Move S f D I x₀ I' x₀) (m : Move S f A I₂ z₀ I₃ z₀)
    (e : Stations.value S f I₂ z₀ ≤ Stations.value S f I' x₀) :
    Move S f D I x₀ I₃ z₀ := by
  have near := a.strict p.mem (lt_of_lt_of_le (by have := S.positive_d _ p.mem; positivity) h)
  have last := m.strict q.mem (lt_of_lt_of_le (by have := S.positive_d _ q.mem; positivity) u)
  have t := val_le f (S:=S) I I₃ x₀ z₀
  have w := (long_first p h a).trans ((sub_le_sub_left (last.le.trans e) _).trans t)
  have v := (long_last g q u m).trans ((sub_le_sub_right (e.trans near.le) _).trans t)
  have l := (along_second g p r.mem r.left
    (le_trans (by linarith only [abs_nonneg (inner ℝ (S.L y₀).u (normal S I x₀))] :
      250000*|inner ℝ (S.L y₀).u (normal S I x₀)| ≤
        500000*|inner ℝ (S.L y₀).u (normal S I x₀)|) w) v).signed
  refine ⟨?_,a.margin.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (last.le.trans e) _)
    (mul_nonneg (by norm_num) (S.positive_r _ p.mem).le))⟩
  have x := sub_pos.mpr (last.trans_le (e.trans near.le))
  unfold Stations.value at x ⊢
  rw [inner_sub_left,abs_of_pos x] at l
  linarith only [l,x]

end
end Voronoi.StationStars
