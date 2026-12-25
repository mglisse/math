import Voronoi.DuoRows.Graph

/-!
# Separating contact uncertainties from the selected scales
-/

namespace Voronoi.DuoRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression Dial Duo
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {O : Z → R3} {T : Z → ℝ}
variable {Y : Fin (2*n) → Z → Finset S.label}
open Strides (step between)

structure Scale (p : Plot.Parameters (some d)) (H R : ℝ) (k : ℕ) : Prop where
  big : 10^30 ≤ R
  high : H ≤ R
  small : 10^30 ≤ p.ε*R
  use : 1000*R ≤ 16^k

theorem scale (p : Plot.Parameters (some d)) (H : ℝ) : ∃ R k, Scale p H R k := by
  let R := max (max (10^30) H) (10^30/p.ε)
  obtain ⟨k,w₀⟩ := pow_unbounded_of_one_lt (1000*R) (by norm_num : (1:ℝ) < 16)
  exact ⟨R,k,(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
    (div_le_iff₀' p.units.pe).mp (le_max_right ..),w₀.le⟩

namespace Scale

variable {A B D : ℝ} (g : Scale p H R k)
include g

theorem large : 20 ≤ R := by linarith only [g.big]

theorem low (r : 0 ≤ A) (a : (16:ℝ)^k*A ≤ B) : R*(1000*A) ≤ B := by
  rw [← mul_assoc,mul_comm R]
  exact (mul_le_mul_of_nonneg_right g.use r).trans a

theorem tiny (d : 0 < D) (a : R*D ≤ A) : 10^30*D ≤ p.ε*A :=
  (mul_le_mul_of_nonneg_right g.small d.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a p.units.pe.le)

theorem angular (d : 0 < D) (a : R*D ≤ A) (b : A ≤ 10^12*B) :
    1000*D ≤ p.c*B := by
  have v₀ := g.tiny d a
  have q₀ : 0 ≤ A := (mul_pos (by linarith only [g.large]) d).le.trans a
  have w₀ := mul_le_mul_of_nonneg_right p.units.ec q₀
  linarith only [v₀,w₀,mul_le_mul_of_nonneg_left b p.units.pos.le,d]

theorem locate {P : R3} (m : i ∈ S.M) (d : 0 < D) (a : R*D ≤ f.t i)
    (w₀ : ∀ e, dist (Dial.point f e i) P ≤ D) :
    Located f P D i := ⟨m,w₀,by linarith only [g.tiny d a,d]⟩

end Scale

end
end Voronoi.DuoRows
