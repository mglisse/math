import Voronoi.CoreTable.Skip

/-!
# Every selected motion fits the common chart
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

/-- A fixed box for the first line direction and for the direction
of the compensated motion at every measured step. -/
structure Sector (T : Table S Z n) (E : Finset Z) (t : Fin m ↪o Fin n)
    (B : R3) (c : ℝ) : Prop where
  center : ∀ e ∈ E, ‖B-(S.L (T.l e).1).u‖ ≤ 1/4
  heading : ∀ i j, ∀ u ∈ E, ∀ e ∈ E, ‖T.R u (t i) false-T.R e (t j) false‖ ≤ c

theorem Sector.pick (p : Sector T E t B c) {u : Fin b ↪o Fin m} :
    Sector T E (u.trans t) B c :=
  ⟨p.center,fun i j => p.heading (u i) (u j)⟩

theorem fits (q : Valid T V E L K) (w : SmallFeet T E c) (g : NearAxes.Fine p c)
    (high : 1 ≤ c*K) (h : StarTriples.Path V T.l E e x z) (s : Spaced t)
    (dir : Sector T E t B c) (j₀ i : Fin m) (l : u ∈ tri e x z)
    {A C : ℝ} (bounds : A ≤ T.t u (t i) false/8 ∧ 8*T.t u (t i) false ≤ C) :
    NearAxes.Fits S c (T.C e) (T.X (t j₀) e) (T.l e).1 (T.l e).2
      (T.C u) (T.X (t i) u) (T.l u).1 (T.l u).2 A C := by
  obtain ⟨a,eq⟩ := h.touches l
  have v := h.sub l
  exact ⟨w.seen _ v _,w.adjacent q g high h.center v eq (s.1 i),w.short _ v _,
    w.ref q g h.center v eq (s.1 i),dir.heading i j₀ u v e h.center,bounds.1,bounds.2⟩

end
end Voronoi.CoreTable
