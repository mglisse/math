import Voronoi.AngularRows.Intervals

/-!
# All turns fit the same angular test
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

/-- A fixed box for the first line direction and for the direction
of the change of normal at every measured step. -/
structure Sector (T : Table S Z n) (E : Finset Z) (t : Fin m ↪o Fin n)
    (B : R3) (c : ℝ) : Prop where
  center : ∀ e ∈ E, ‖B-(S.L (T.l e).1).u‖ ≤ 1/4
  heading : ∀ i j, ∀ u ∈ E, ∀ e ∈ E, ‖azimuth T u (t i)-azimuth T e (t j)‖ ≤ c

theorem Sector.pick (p : Sector T E t B c) {u : Fin b ↪o Fin m} :
    Sector T E (u.trans t) B c :=
  ⟨p.center,fun i j => p.heading (u i) (u j)⟩

theorem fits (q : Pivot T V E L K c) (h : StarTriples.Path V T.l E e x z)
    (dir : Sector T E t B c) (j₀ i : Fin m) (l : u ∈ tri e x z)
    {O : R3} (ok : ∀ a, ∀ z ∈ E, V a e = V a z → ∀ i,
      BoxAngles.Resolves S (T.C z) (T.X i z) (T.l z).1 (T.l z).2 O c)
    {A C : ℝ} (bounds : A ≤ angle T u (t i)/8 ∧ 8*angle T u (t i) ≤ C) :
    BoxAngles.Fits S O c (T.C e) (T.X (t j₀) e) (T.l e).1
      (T.C u) (T.X (t i) u) (T.l u).1 (T.l u).2 A C := by
  obtain ⟨a,eq⟩ := h.touches l
  have v := h.sub l
  exact ⟨q.far _ v _,ok _ _ v eq _,q.own _ v _,q.close a _ v _ h.center eq.symm (t i),
    dir.heading i j₀ u v e h.center,bounds.1,bounds.2⟩

end
end Voronoi.AngularRows
