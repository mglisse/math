import Voronoi.LocalTilt.Codes

/-!
# A uniform number of codes and steps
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
variable {N : Net k c} {a₀ : Code k}

def length (p : Polar.Parameters R3 h) (d : ℕ) := 4*(LocalFrames.need p d+1)
def slots (p : Polar.Parameters R3 h) (d k : ℕ) := count k * length p d + 1
def fee (p : Polar.Parameters R3 h) (d k : ℕ) :=
  16*(2^(slots p d k) * count k * 2^(length p d))

theorem groups (N : Net k c) (q : Valid T V E L K) (w : SmallFeet T E c) (g : Fine p c)
    (wide : 64*p.G ≤ K) (high : 1 ≤ c*K)
    (ne : r ≠ s) (colors : Colors T E r s)
    (res : Respects Y p) (many : 2*slots p d k ≤ n) :
    ThinAt V E (price (slots p d k) (count k) (StarTriples.cost (length p d) L)) := by
  obtain ⟨f,space⟩ := spaced many
  have pm : 0 < length p d := by unfold length; positivity
  have sz : Fintype.card (Code k) * length p d < slots p d k := by
    rw [volume]; exact Nat.lt_succ_self _
  rw [← volume]
  refine layers (fun e i => Matches Y N T e (f i)) (fun e _ _ => supply _ _ _ e _) pm sz ?_
  intro F sub t a fit
  exact one (q.sub sub) (w.sub sub) g wide high ne (fun e l => colors e (sub l))
    res (space.sub t) fit le_rfl

theorem graph_of (N : Net k c) (q : Valid T V E L K) (w : SmallFeet T E c) (g : Fine p c)
    (wide : 64*p.G ≤ K) (high : 1 ≤ c*K) (sc : AngularScale.Scale p.ε p.K)
    (many : 2*slots p d k ≤ n) : ThinAt V E (fee p d k * L) := by
  obtain ⟨Y,res⟩ := directions S sc
  have eq : fee p d k * L =
      16*price (slots p d k) (count k) (StarTriples.cost (length p d) L) := by
    simp only [fee,price,StarTriples.cost,mul_assoc]
  rw [eq]
  exact by_roles q fun _ sub _ _ ne colors =>
    groups N (q.sub sub) (w.sub sub) g wide high ne colors res many

end
end Voronoi.LocalTilt
