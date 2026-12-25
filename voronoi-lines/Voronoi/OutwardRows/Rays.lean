import Voronoi.OpposedRows.Ends

/-!
# Increasing height and two outward motions
-/

namespace Voronoi.OutwardRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OpposedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {X Y A D' L' R' W' : R3}

def roof (f : Frame R3) (O : R3) : HeightPaths.Roof :=
  ⟨inner ℝ O f.N,1,zero_le_one⟩

/-- Seen from one of the first contacts, the outward advances are
greater than the gains in contact height but less than the rise of
the center. The contacts need never have a common height bound. -/
structure From (f : Frame R3) (X O Y P Q : R3) : Prop where
  start : inner ℝ O f.N ≤ inner ℝ X f.N
  left : inner ℝ O f.e < inner ℝ P f.e
  right : inner ℝ Q f.e < inner ℝ O f.e
  top : inner ℝ P f.N - inner ℝ O f.N < inner ℝ P f.e - inner ℝ O f.e
  bottom : inner ℝ Q f.N - inner ℝ O f.N < inner ℝ O f.e - inner ℝ Q f.e
  riseL : inner ℝ P f.e - inner ℝ O f.e < inner ℝ Y f.N - inner ℝ X f.N
  riseR : inner ℝ O f.e - inner ℝ Q f.e < inner ℝ Y f.N - inner ℝ X f.N

theorem From.inside (p : From f X O Y P Q) :
    RisingRows.Inside f (inner ℝ O f.e) (roof f O) Y P Q := by
  refine ⟨p.left,p.right,?_,?_,?_,?_⟩ <;> simp only [roof,HeightPaths.Roof.line,one_mul]
  · linarith only [p.top]
  · linarith only [p.bottom]
  · linarith only [p.start,p.riseL]
  · linarith only [p.start,p.riseR]

theorem From.trans (p : From f X O Y P Q) (l : From f Y P A L' R') (r : From f Y Q A L' R') :
    From f X O A L' R' := by
  refine ⟨p.start,p.left.trans l.left,r.right.trans p.right,?_,?_,?_,?_⟩
  · linarith only [p.top,l.top]
  · linarith only [p.bottom,r.bottom]
  · linarith only [p.riseL,l.riseL]
  · linarith only [p.riseR,r.riseR]

theorem ahead (l : From f X P Y L' R') (r : From f X Q Y L' R') :
    RisingRows.Ahead f X P Q Y L' R' :=
  ⟨by linarith only [l.left,l.riseL],l.left,neg_lt_neg r.right⟩

end
end Voronoi.OutwardRows
