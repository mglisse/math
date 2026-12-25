import Voronoi.ParallelPlanes.Read
import Voronoi.Interleave.Exact

/-!
# The same estimate applies to strict winners and to samples with ties
-/

namespace Voronoi.ParallelPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall RowPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {l u p z a c : ℝ} {L H B : Fin b → ℝ} {t : Fin b}
open scoped Topology

open Budget

theorem recorded {S : Sample R3} {F : S.label → S.label → Prop}
    (p : Planes S F b) : Planes (ContactOrder.recorded S) F b := by
  obtain ⟨A,u,v⟩ := p
  refine ⟨A,u,?_⟩
  intro N l r
  obtain ⟨L,H,sep,a⟩ := v N l r
  refine ⟨L,H,sep,?_⟩
  intro x y g t
  obtain ⟨W,h,w⟩ := a g t
  exact ⟨W,⟨h.mem,h.left,h.right,h.ne⟩,w⟩

theorem cover {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
    (paths : Paths n) (cap : 2^levels S.n ≤ Towers.tower J)
    (many : StraightSlice.horizontal (χ.getD 0) n J ≤ b) (p : Planes S F b) :
    Sparse univ F q (fee (χ.getD 0) n J b) := by
  cases χ with
  | none => exact exposed (S:=ContactOrder.recorded S) (F:=F) (b:=b) paths cap many (recorded p)
  | some d => exact exposed (S:=S) (F:=F) (b:=b) paths cap many p

end
end Voronoi.ParallelPlanes
