import Voronoi.AngularRows.Test
import Voronoi.LocalTilt.Codes

/-!
# Making the orientation and the direction sector constant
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

open LocalTilt (Net Code Up sign)
open NearAxes (Fine)
open ShiftAngles (Respects)
variable {N : Net k c} {a₀ : Code k}

def Matches (Y : Exposure.Layout S) (N : Net k c) (T : Table S Z n)
    (e : Z) (i : Fin n) (a : Code k) :=
  N.code (S.L (T.l e).1).u = a.1 ∧ N.code (azimuth T e i) = a.2.1 ∧
  Up Y T i e (N.axis a.1) a.2.2

theorem supply (Y : Exposure.Layout S) (N : Net k c) (T : Table S Z n)
    (e : Z) (i : Fin n) : ∃ a, Matches Y N T e i a := by
  let k₀ := N.code (S.L (T.l e).1).u
  obtain ⟨o,h⟩ := sign Y T i e (N.axis k₀)
  exact ⟨(k₀,N.code (azimuth T e i),o),rfl,rfl,h⟩

theorem sector_of (q : Pivot T V E L K c) (g : Fine p c)
    (pm : 0 < m) (w : ∀ e ∈ E, ∀ i, Matches Y N T e (t i) a₀) :
    Sector T E t (N.axis a₀.1) c := by
  refine ⟨?_,?_⟩
  · intro e l
    rw [← (w e l ⟨0,pm⟩).1]
    exact (N.near _ (S.L _).unit).trans (by linarith only [g.tiny])
  intro i j u a e b
  exact N.close (azimuth T u (t i)) (azimuth T e (t j)) (q.far _ a (t i)).unit (q.far _ b (t j)).unit
    ((w u a i).2.1.trans (w e b j).2.1.symm)

theorem one (q : Pivot T V E L K c) (g : Fine p c)
    (wide : 64*p.G ≤ K)
    (ne : r ≠ s) (colors : Colors T E r s)
    (res : Respects Y p) (space : Spaced t)
    (fit : ∀ e ∈ E, ∀ i, Matches Y N T e (t i) a₀)
    (many : 4*(LocalFrames.need p d+1) ≤ m) : ThinAt V E (StarTriples.cost m L) :=
  sector q g wide ne colors res space (sector_of q g (by omega) fit)
    (o:=a₀.2.2) (fun i e l => (fit e l i).2.2) many

end
end Voronoi.AngularRows
