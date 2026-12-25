import Voronoi.CoreTable.Ranges

/-!
# A linear bound in a sector under only local scale separation
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}

open LocalFrames (need)
open StarTriples (tri)
variable {B : R3}

theorem test {t : Fin (need p d+1) ↪o Fin n}
    (q : Valid T V E L K) (w : SmallFeet T E c) (g : NearAxes.Fine p c)
    (wide : 64*p.G ≤ K) (high : 1 ≤ c*K)
    (h : StarTriples.Path V T.l E e x z) (s : Spaced t) (dir : Sector T E t B c)
    (o : Bool) :
    ShiftAngles.Test S p (T.C ∘ back T.l (tri e x z)) (rows T.l T.X (tri e x z) t)
      (NearAxes.face S B o) (T.l e).1 (T.l e).2 := by
  obtain ⟨A,C,seq,m⟩ := intervals q w g wide h s
  refine NearAxes.test g q.band (w.seen _ h.center (t 0))
    (w.chord q g h.center (t 0)) (dir.center e h.center) seq _ _ ?_ o
  intro i v
  have a := fits q w g high h s dir 0 i (StarTriples.mark v) (m i _ (StarTriples.mark v))
  rw [pair v] at a
  exact a

theorem sector {Y : Exposure.Layout S}
    (q : Valid T V E L K) (w : SmallFeet T E c) (g : NearAxes.Fine p c)
    (wide : 64*p.G ≤ K) (high : 1 ≤ c*K)
    (ne : r ≠ s) (colors : Colors T E r s)
    (res : ShiftAngles.Respects Y p)
    (space : Spaced t) (dir : Sector T E t B c)
    (up : ∀ i v, v ∈ E →
      atEdge S T.l T.C (T.pick t).X (ShiftAngles.chooseDir Y.1 (NearAxes.face S B o))
        i v (T.l v).1 ≤
      atEdge S T.l T.C (T.pick t).X (ShiftAngles.chooseDir Y.1 (NearAxes.face S B o))
        i v (T.l v).2)
    (many : 4*(need p d+1) ≤ m) : ThinAt V E (StarTriples.cost m L) :=
  StarTriples.angular q.copies ne colors res up many fun _ _ _ a u =>
    test q w g wide high a (space.sub u) dir.pick o

end
end Voronoi.CoreTable
