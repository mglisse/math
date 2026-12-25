import Voronoi.RisingRows.Blocks
import Voronoi.Exposure.Stability

/-!
# Preserving all station and height comparisons
-/

namespace Voronoi.RisingRows

open Finset Exponent Exponent.Count Exponent.Nearest HeightPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {a : ℝ} {h : Roof} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

variable {Y : Fin n → G.edge → E} {r : Fin n}

open Filter
open scoped Topology

variable {δ : Type} [TopologicalSpace δ] {z : δ}
variable {X P Q Y R U : δ → E}

theorem Inside.stable (p : Inside f a h (X z) (P z) (Q z))
    (x : ContinuousAt X z) (l : ContinuousAt P z) (r : ContinuousAt Q z) :
    ∀ᶠ u in 𝓝 z, Inside f a h (X u) (P u) (Q u) := by
  have N : ContinuousAt (fun _ : δ => f.N) z := continuousAt_const
  have T : ContinuousAt (fun _ : δ => f.e) z := continuousAt_const
  have u : ContinuousAt (fun x => h.line a (inner ℝ (P x) f.e)) z := by
    unfold Roof.line
    exact continuousAt_const.add (continuousAt_const.mul ((l.inner T).sub continuousAt_const))
  have v : ContinuousAt (fun x => h.line (-a) (-inner ℝ (Q x) f.e)) z := by
    unfold Roof.line
    exact continuousAt_const.add (continuousAt_const.mul ((r.inner T).neg.sub continuousAt_const))
  filter_upwards [
    (l.inner T).eventually_const_lt p.left,(r.inner T).eventually_lt_const p.right,
    (l.inner N).eventually_lt u p.lowLeft,(r.inner N).eventually_lt v p.lowRight,
    u.eventually_lt (x.inner N) p.highLeft,v.eventually_lt (x.inner N) p.highRight]
      with _ b c d e g i
  exact ⟨b,c,d,e,g,i⟩

theorem Ahead.stable (p : Ahead f (X z) (P z) (Q z) (Y z) (R z) (U z))
    (x : ContinuousAt X z) (l : ContinuousAt P z) (r : ContinuousAt Q z)
    (y : ContinuousAt Y z) (v : ContinuousAt R z) (w : ContinuousAt U z) :
    ∀ᶠ u in 𝓝 z, Ahead f (X u) (P u) (Q u) (Y u) (R u) (U u) := by
  have N : ContinuousAt (fun _ : δ => f.N) z := continuousAt_const
  have T : ContinuousAt (fun _ : δ => f.e) z := continuousAt_const
  filter_upwards [(x.inner N).eventually_lt (y.inner N) p.rise,
    (l.inner T).eventually_lt (v.inner T) p.advance,
    (r.inner T).neg.eventually_lt (w.inner T).neg p.retreat] with _ b c d
  exact ⟨b,c,d⟩

theorem Rows.stable [Fintype ι] {X P Q : δ → Fin n → ι → E}
    (p : Rows f a h (X z) (P z) (Q z))
    (x : ∀ i e, ContinuousAt (fun u => X u i e) z)
    (l : ∀ i e, ContinuousAt (fun u => P u i e) z)
    (r : ∀ i e, ContinuousAt (fun u => Q u i e) z) :
    ∀ᶠ u in 𝓝 z, Rows f a h (X u) (P u) (Q u) := by
  have o : ∀ᶠ u in 𝓝 z, ∀ i e, Inside f a h (X u i e) (P u i e) (Q u i e) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun e => ?_
    exact Inside.stable (p.inside i e) (x i e) (l i e) (r i e)
  have g : ∀ᶠ u in 𝓝 z, ∀ i j, i < j → ∀ e w,
      Ahead f (X u i e) (P u i e) (Q u i e) (X u j w) (P u j w) (Q u j w) := by
    simp only [eventually_all]
    exact fun i j ij e w => Ahead.stable (p.ahead i j ij e w)
      (x i e) (l i e) (r i e) (x j w) (l j w) (r j w)
  exact (o.and g).mono fun _ m => ⟨m.1,m.2⟩

end
end Voronoi.RisingRows
