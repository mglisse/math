import Voronoi.BoxAngles.Sight
import Voronoi.NearAxes.Front

/-!
# A common reference turn gives the test on a short path
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

open Ribbon (Edges Rows)
open LocalFrames (need)
open Angular
variable {F : S.label → S.label → Prop}

/-- Bounds relative to a reference movement on the path. -/
structure Fits (S : Sample R3 (some d)) (O : R3) (c : ℝ) (l j : Finset S.label) (u : S.label)
    (i w : Finset S.label) (x y : S.label) (A C : ℝ) : Prop where
  far : Move S i w x y c
  common : Resolves S i w x y O c
  own : Resolves S i w x y (S.Q i x) c
  adj : ‖normal S i x-normal S l u‖ ≤ c*turn S i w x
  dir : ‖heading S i w x-heading S l j u‖ ≤ c
  lo : A ≤ turn S i w x/8
  hi : 8*turn S i w x ≤ C

theorem test {U W : Fin (need p d+1) → ℝ} (g : NearAxes.Fine p c)
    (a : Move S l j u v c) {L : Finset S.label}
    (m : S.Hit L u v) (short : chord S L u v ≤ S.r L)
    (close : ‖B-(S.L u).u‖ ≤ 1/4) (seq : Polar.Intervals p U W)
    (core : Edges S F → Finset S.label) (row : Rows S F (need p d+1))
    (ok : ∀ t e, Fits S (origin S L u v) c l j u (core e) (row t e) e.val.1 e.val.2 (U t) (W t))
    (o : Bool) : ShiftAngles.Test S p core row (NearAxes.face S B o) u v := by
  obtain ⟨f,N,E,T⟩ := a.frame
  let O := origin S L u v
  have pair (t) (e) :
      Sectors.Sight (here S O) p (axes f o) (U t) (W t) (row t e) e.val.1 e.val.2 ∧
      Sectors.Sight (here S (base S core e)) p (axes f o) (U t) (W t) (row t e) e.val.1 e.val.2 := by
    have d := ok t e
    refine d.far.two g d.common d.own d.adj ((axes_N f o).trans N) ?_ d.lo d.hi
    rw [axes_T]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (heading S l j u) _).trans
      (by linarith only [d.dir,T])
  refine ⟨L,m,short,⟨axes f o,U,W,seq,fun t e => (pair t e).1,fun t e => (pair t e).2,?_⟩⟩
  have sz : 1 < need p d+1 := by unfold LocalFrames.need Decomposition.count; omega
  have far : ‖NearAxes.flip B o-(axes f o).e‖ ≤ 1/4 := by rwa [NearAxes.flip_close,E]
  exact fun _ h => NearAxes.front seq (s:=0) (k:=⟨1,sz⟩) (by exact Nat.zero_lt_one)
    row (fun t e => (pair t e).1) far (NearAxes.positive S B o) h

end
end Voronoi.BoxAngles
