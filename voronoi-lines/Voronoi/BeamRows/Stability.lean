import Voronoi.BeamRows.Strict
import Voronoi.Exposure.Stability

/-!
# Preserving the cones and the gaps under perturbation
-/

namespace Voronoi.BeamRows

open Finset Exponent Exponent.Count Exponent.Nearest CenterSlice TiltedLevel RailSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {O : E} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

open Filter
open scoped Topology

variable {δ : Type} [TopologicalSpace δ] {z : δ}

theorem stable {Y R : δ → E} (p : Beam f O (Y z) (R z))
    (y : ContinuousAt Y z) (r : ContinuousAt R z) :
    ∀ᶠ u in 𝓝 z, Beam f O (Y u) (R u) := by
  have g : ContinuousAt (fun u => along f O (R u)) z :=
    (r.sub continuousAt_const).inner continuousAt_const
  have h : ContinuousAt (fun u => up f O (Y u)) z :=
    (y.sub continuousAt_const).inner continuousAt_const
  have n : ContinuousAt (fun u => ‖R u-O‖) z := (r.sub continuousAt_const).norm
  have t : ContinuousAt (fun u => (256:ℝ)*|up f O (R u)|) z :=
    continuousAt_const.mul ((r.sub continuousAt_const).inner continuousAt_const).abs
  filter_upwards [g.eventually_const_lt p.side,
    n.eventually_lt (continuousAt_const.mul g) p.narrow,
    t.eventually_lt g p.low,g.eventually_lt h p.high] with u a b c d
  exact ⟨a,b,c,d⟩

theorem Rows.stable [Fintype ι] {X P Q : δ → Fin n → ι → E}
    (p : Rows f O (X z) (P z) (Q z))
    (x : ∀ i e, ContinuousAt (fun u => X u i e) z)
    (l : ∀ i e, ContinuousAt (fun u => P u i e) z)
    (r : ∀ i e, ContinuousAt (fun u => Q u i e) z) :
    ∀ᶠ u in 𝓝 z, Rows f O (X u) (P u) (Q u) := by
  have a : ∀ᶠ u in 𝓝 z, ∀ i e, Beam f O (X u i e) (P u i e) := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun e =>
      BeamRows.stable (p.left i e) (x i e) (l i e)
  have b : ∀ᶠ u in 𝓝 z, ∀ i e, Beam (turn f) O (X u i e) (Q u i e) := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun e =>
      BeamRows.stable (p.right i e) (x i e) (r i e)
  have v (i e) : ContinuousAt (fun u => along f O (P u i e)) z :=
    ((l i e).sub continuousAt_const).inner continuousAt_const
  have w (i e) : ContinuousAt (fun u => along (turn f) O (Q u i e)) z :=
    ((r i e).sub continuousAt_const).inner continuousAt_const
  have c : ∀ᶠ u in 𝓝 z, ∀ i j, i < j → ∀ e t,
      1000*larger f O (P u i e) (Q u i e) < smaller f O (P u j t) (Q u j t) := by
    simp only [eventually_all]
    exact fun i j ij e t => (continuousAt_const.mul ((v i e).max (w i e))).eventually_lt
      ((v j t).min (w j t)) (p.gap i j ij e t)
  filter_upwards [a,b,c] with u r s t
  exact ⟨r,s,t⟩

end
end Voronoi.BeamRows
