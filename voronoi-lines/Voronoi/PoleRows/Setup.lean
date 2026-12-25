import Voronoi.PoleShift.Projection
import Voronoi.HighLists.Sparse
import Voronoi.KeyNet.Normals
import Voronoi.TurnKeys.Data
import Voronoi.LocalLists.Sampling

/-!
# Normal positions for high rows in one contact box
-/

namespace Voronoi.PoleRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet PoleShift GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

/-- All lengths are in units in which the mark diameters are between one and two. -/
def bound (M : ℝ) := 1000+10*M

structure Region (S : Sample R3 (some d)) (M : ℝ) (p : Finset S.label → R3) : Prop where
  positive : 1 ≤ M
  net : Normals S 2 p
  tall : ∀ i ∈ S.M, 1000000*bound M ≤ S.r i
  diam : ∀ i ∈ S.M, S.d i ∈ Set.Icc (1:ℝ) 2
  box : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 402

structure Setup (d : ℕ) (M γ ξ R K : ℝ) (b : ℕ) : Prop where
  vertical : HighBlocks.Test d (4*bound M) γ ξ R b
  cap : γ ≤ 1
  gap : 1 ≤ K
  height : 32000*R*M ≤ K
  pole : 100000*M ≤ ξ*K

def Narrow (S : Sample R3 (some d)) (M : ℝ) (p : Finset S.label → R3)
    (T : Rows S.label Z n) (e : Z) (i : Fin n) :=
  T.rad p e i ≤ M*Travel.scale S 2 (T.X i e)

def anchor (S : Sample R3 (some d)) (T : Rows S.label Z n) (e : Z) :=
  normal S (T.C e) (T.l e).1

def center (S : Sample R3 (some d)) (p : Finset S.label → R3)
    (T : Rows S.label Z n) (e : Z) (i : Fin n) :=
  offset S (T.X i e) (p (T.C e))

theorem Region.big (d₀ : Region S M p) : 1000 ≤ bound M := by
  unfold bound
  linarith only [d₀.positive]

theorem Setup.tiny (s : Setup d M γ ξ R K b) : ξ ≤ 1 := by
  linarith only [s.vertical.small,s.cap]

end
end Voronoi.PoleRows
