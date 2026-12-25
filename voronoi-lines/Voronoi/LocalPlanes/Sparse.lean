import Voronoi.LocalPlanes.Read

/-!
# Local parallel slabs for both kinds of nearest-line records
-/

namespace Voronoi.LocalPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks OffsetOrder ParallelPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {E T : Finset (S.label × S.label)} {e g z : S.label × S.label}
variable {L H : S.label × S.label → Fin b → ℝ} {B : Fin b → S.label × S.label → ℝ}
variable {D : S.label × S.label → Fin b → Finset S.label} {t : Fin b}
variable {f : View}
open scoped Topology
variable {c : ℝ} {a : Bool}

def Patch {χ : Option ℕ} (S : Sample R3 χ) (F : S.label → S.label → Prop) (b k : ℕ) :=
  ∃ A : R3, ‖A‖ = 1 ∧ ∀ N : R3, ‖N‖ = 1 → ‖A-N‖ < 1/20 →
    ∃ (D : S.label × S.label → Fin b → Finset S.label), ∃ r r',
      Table S (edges F) N D r r' k

theorem exposed (p : Patch S F b (11*J+1))
    (paths : Paths n) (many : SlidePrice.need J (SlicePlans.loss d n) ≤ b)
    (cap : Towers.logStar (Fintype.card S.label)+2 ≤ J) :
    Sparse univ F q (fee b J) := by
  obtain ⟨A,u,v⟩ := p
  obtain ⟨N,l,w,g⟩ := all_active S A u
  obtain ⟨D,r,r',t⟩ := v N l w
  exact t.sparse l g paths many cap

theorem recorded {S : Sample R3} {F : S.label → S.label → Prop}
    (p : Patch S F b k) : Patch (ContactOrder.recorded S) F b k := by
  obtain ⟨A,u,v⟩ := p
  refine ⟨A,u,?_⟩
  intro N l w
  obtain ⟨D,r,r',t⟩ := v N l w
  refine ⟨D,r,r',⟨t.roles.diff,fun _ _ h => t.roles.color h⟩,t.swap,?_,t.sep⟩
  intro e m i
  have a := t.hit e m i
  exact ⟨a.mem,a.left,a.right,a.ne⟩

theorem sparse {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
    (p : Patch S F b (11*J+1)) (paths : Paths n)
    (many : SlidePrice.need J (SlicePlans.loss (χ.getD 0) n) ≤ b)
    (cap : Towers.logStar (Fintype.card S.label)+2 ≤ J) :
    Sparse univ F q (fee b J) := by
  cases χ with
  | none => exact exposed (S:=ContactOrder.recorded S) (recorded p) paths many cap
  | some d => exact exposed p paths many cap

end
end Voronoi.LocalPlanes
