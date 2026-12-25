import Voronoi.LocalTilt.Mesh

/-!
# Choosing which of the two opposite direction conventions to use
-/

namespace Voronoi.LocalTilt

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable StarTriples Compression ShiftAngles NearAxes
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {M D k : ℕ} {Y : Exposure.Layout S} {B : R3}

def score (Y : Exposure.Layout S) (T : Table S Z n) (i : Fin n)
    (v : Z) (B : R3) (o : Bool) :=
  atEdge S T.l T.C T.X (chooseDir Y.1 (face S B o)) i v

def Up (Y : Exposure.Layout S) (T : Table S Z n) (i : Fin n)
    (v : Z) (B : R3) (o : Bool) :=
  score Y T i v B o (T.l v).1 ≤ score Y T i v B o (T.l v).2

theorem rev (Y : Exposure.Layout S) (T : Table S Z n)
    (i : Fin n) (v : Z) (B : R3) (x : S.label) :
    score Y T i v B false x = -score Y T i v B true x := by
  have eq : (chooseDir Y.1 (face S B false) x).u = -(chooseDir Y.1 (face S B true) x).u := by
    unfold chooseDir face Sectors.directed
    split <;> simp [Site.rev]
  simp only [score,atEdge,Site.station,eq,inner_neg_left]

theorem sign (Y : Exposure.Layout S) (T : Table S Z n)
    (i : Fin n) (v : Z) (B : R3) : ∃ o, Up Y T i v B o := by
  rcases le_total (score Y T i v B true (T.l v).1) (score Y T i v B true (T.l v).2) with a|a
  · exact ⟨true,a⟩
  exact ⟨false,by rw [Up,rev,rev,neg_le_neg_iff]; exact a⟩

end
end Voronoi.LocalTilt
