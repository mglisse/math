import Voronoi.AngularRows.Sector

/-!
# Constant density in a sector for arbitrary radii
-/

namespace Voronoi.AngularRows

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression CoreTable
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {U B : R3} {D : ℝ} {Y : Exposure.Layout S} {k : ℕ}

open LocalFrames (need)

theorem test {t : Fin (need p d+1) ↪o Fin n}
    (q : Pivot T V E L K c) (g : NearAxes.Fine p c)
    (wide : 64*p.G ≤ K)
    (h : StarTriples.Path V T.l E e x z) (s : Spaced t) (dir : Sector T E t B c)
    (o : Bool) :
    ShiftAngles.Test S p (T.C ∘ back T.l (tri e x z)) (rows T.l T.X (tri e x z) t)
      (NearAxes.face S B o) (T.l e).1 (T.l e).2 := by
  obtain ⟨A,C,seq,m⟩ := intervals q g wide h s
  obtain ⟨l,u,b,ok⟩ := q.start _ h.center
  refine BoxAngles.test g (q.far _ h.center (t 0)) u b
    (dir.center e h.center) seq _ _ ?_ o
  intro i v
  have a := fits q h dir 0 i (StarTriples.mark v) ok (m i _ (StarTriples.mark v))
  rw [pair v] at a
  exact a

theorem sector {Y : Exposure.Layout S}
    (q : Pivot T V E L K c) (g : NearAxes.Fine p c)
    (wide : 64*p.G ≤ K)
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
    test q g wide a (space.sub u) dir.pick o

end
end Voronoi.AngularRows
