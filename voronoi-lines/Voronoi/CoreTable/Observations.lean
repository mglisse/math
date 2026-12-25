import Voronoi.NearAxes.Front
import Voronoi.LocalRings.Geometry
import Voronoi.ContactOrder.Normalize

/-!
# A table of core and later observations for each edge
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}

structure Table (S : Sample R3 (some d)) (Z : Type) (n : ℕ) where
  l : Z → S.label × S.label
  C : Z → Finset S.label
  X : Fin n → Z → Finset S.label

variable (T : Table S Z n)

def Table.label (e : Z) (a : Bool) := side a (T.l e)
def Table.data (e : Z) (a : Bool) := point S (T.label e a) (T.C e)
def Table.D (e : Z) := ShiftAngles.chord S (T.C e) (T.l e).1 (T.l e).2
def Table.Q (e : Z) (a : Bool) := S.Q (T.C e) (T.label e a)
def Table.N (e : Z) (a : Bool) := normal S (T.C e) (T.label e a)
def Table.M (e : Z) (i : Fin n) (a : Bool) := move S (T.C e) (T.X i e) (T.label e a)
def Table.t (e : Z) (i : Fin n) (a : Bool) := ‖T.M e i a‖
def Table.R (e : Z) (i : Fin n) (a : Bool) := Frame.direction (T.M e i a)
def Table.U (e : Z) (i : Fin n) (a : Bool) := S.Q (T.X i e) (T.label e a)-T.Q e a

/-- Only incident edges must respect the same order of travel lengths.
The columns give the actual observations, so no reference times are
needed once we enter the geometric argument. -/
structure Valid (V : Bool → Z → β) (E : Finset Z) (L : ℕ) (K : ℝ) : Prop where
  band : ContactOrder.band S
  copies : Bounded V T.l E L
  large : 1 ≤ K
  core : ∀ e ∈ E, S.Hit (T.C e) (T.l e).1 (T.l e).2
  outer : ∀ e ∈ E, ∀ i, S.Hit (T.X i e) (T.l e).1 (T.l e).2
  pos : ∀ e ∈ E, ∀ i a, 0 < T.t e i a
  adjacent : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i o, K*dist (T.data e a) (T.data z a) ≤ T.t e i o
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → ∀ u v, K*T.t e i u ≤ T.t z j v

def Table.pick (f : Fin m ↪o Fin n) : Table S Z m :=
  ⟨T.l,T.C,fun i => T.X (f i)⟩

def Colors (E : Finset Z) (r s : Fin (S.k+2)) :=
  ∀ e ∈ E, S.color (T.l e).1 = r ∧ S.color (T.l e).2 = s

end
end Voronoi.CoreTable
