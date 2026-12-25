import Voronoi.DuoRows.Axes
import Voronoi.RaySteps.Data

/-!
# Contact errors on adjacent columns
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

def selected (S : Sample R3 (some d)) (l : Z → S.label × S.label)
    (Y : Fin (2*n) → Z → Finset S.label) (i : Fin n) : CoreTable.Table S Z n :=
  ⟨l,Y (step i),fun j => Y (step j)⟩

theorem wide (f : Model S p) (m : i ∈ S.M) : S.d i ≤ f.t i := by
  rw [← f.time m]
  exact le_mul_of_one_le_left (S.positive_d _ m).le ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=300)).trans (f.power m))

open RaySteps (normalAt)

namespace Rows

variable (b₀ : Rows s V l E Y O T H)
include b₀

theorem start (m : x ∈ E) (i) :
    ShiftAngles.chord S (Y i x) (l x).1 (l x).2 ≤ S.r (Y i x) := by
  have t := b₀.hit m i
  have u₀ := f.group.cap _ t.mem _ t.right _ t.mem _ t.left
  rw [ShiftAngles.chord,dist_eq_norm,← Breadth.same_station t.mem]
  exact mul_le_of_le_one_right (S.positive_r _ t.mem).le
    (u₀.trans (by linarith only [p.units.tiny]))

theorem clear (pc : p.c ≤ δ) (m : x ∈ E) (lt : i₀ < i₁) (u₀ : y ∈ E)
    (eq : V e x = V e y) (i₂ j : Fin n) (o) :
    let A := selected S l Y i₂
    dist (contact A j x false) (A.Q y o) ≤
      S.r (A.X i₁ x) * (δ*‖normalAt A i₀ x-normalAt A i₁ x‖) := by
  have t := b₀.rise false _ m _ m rfl _ _ ((between lt).1.trans (between lt).2)
  have w₀ := (b₀.self m (step i₁)).mem
  have v₀ := t.clear false
  let g := delta f false (Y (step i₀) x) (Y (step i₁) x)
  have nn : 0 ≤ g := norm_nonneg _
  have j₀ : f.R.atEnd false (Y (step i₀) x) = (l x).1 := b₀.label m _ false
  have j₁ : f.R.atEnd false (Y (step i₁) x) = (l x).1 := b₀.label m _ false
  apply (b₀.close m u₀ eq (step j) (step i₂) o).trans
  change _ ≤ S.r (Y (step i₁) x) * (δ*‖normal S (Y (step i₀) x) (l x).1 -
    normal S (Y (step i₁) x) (l x).1‖)
  have rd : 2*T x ≤ S.r (Y (step i₁) x)*(δ*g) := by
    unfold g
    linarith only [v₀,(b₀.self m (step i₀)).pos,
      mul_le_mul_of_nonneg_right pc (mul_nonneg (S.positive_r _ w₀).le nn)]
  unfold g delta pole at rd
  rw [j₀,j₁] at rd
  exact rd

end Rows

end
end Voronoi.DuoRows
