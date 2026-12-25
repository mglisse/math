import Voronoi.AngularRows.Codes
import Voronoi.LocalTilt.Groups

/-!
# Uniform length and cost of the local test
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

open LocalTilt (Net Code length slots fee volume layers price)
open NearAxes (Fine)
open ShiftAngles (Respects directions)

theorem groups (N : Net k c) (q : Pivot T V E L K c) (g : Fine p c)
    (wide : 64*p.G ≤ K)
    (ne : r ≠ s) (colors : Colors T E r s)
    (res : Respects Y p) (many : 2*slots p d k ≤ n) :
    ThinAt V E (price (slots p d k) (LocalTilt.count k) (StarTriples.cost (length p d) L)) := by
  obtain ⟨f,space⟩ := spaced many
  have pm : 0 < length p d := by unfold length; positivity
  have sz : Fintype.card (Code k) * length p d < slots p d k := by
    rw [volume]; exact Nat.lt_succ_self _
  rw [← volume]
  refine layers (fun e i => Matches Y N T e (f i)) (fun e _ _ => supply _ _ _ e _) pm sz ?_
  intro F sub t a fit
  exact one (q.sub sub) g wide ne (fun e l => colors e (sub l))
    res (space.sub t) fit le_rfl

theorem graph_of (N : Net k c) (q : Pivot T V E L K c) (g : Fine p c)
    (wide : 64*p.G ≤ K) (sc : AngularScale.Scale p.ε p.K)
    (many : 2*slots p d k ≤ n) : ThinAt V E (fee p d k * L) := by
  obtain ⟨Y,res⟩ := directions S sc
  have eq : fee p d k * L =
      16*price (slots p d k) (LocalTilt.count k) (StarTriples.cost (length p d) L) := by
    simp only [LocalTilt.fee,LocalTilt.price,StarTriples.cost,mul_assoc]
  rw [eq]
  exact q.toSeen.roles fun _ sub _ _ ne colors =>
    groups N (q.sub sub) g wide ne colors res many

end
end Voronoi.AngularRows
