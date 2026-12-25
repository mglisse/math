import Voronoi.PlaneCopies.Slabs
import Voronoi.Travel.Cones

/-!
# Signed displacements on a table of copies
-/

namespace Voronoi.StationWalks

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}

/-- Between observations of incident edges, only the contact on their
common line is required to advance. The sign is fixed on each side. -/
structure Signed (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (σ : Bool → Bool) : Prop extends Seen T V E L where
  gap : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → Travel.Advance S (T.X i e) (T.X j z) (T.label e a) (σ a)

theorem Signed.sub (p : Signed T V E L σ) (s : F ⊆ E) : Signed T V F L σ :=
  ⟨p.toSeen.sub s,fun a _ m _ h => p.gap a _ (s m) _ (s h)⟩

theorem Signed.pick (p : Signed T V E L σ) (t : Fin b ↪o Fin n) :
    Signed (T.pick t) V E L σ :=
  ⟨p.toSeen.pick t,fun a _ m _ h eq i j lt => p.gap a _ m _ h eq (t i) (t j) (t.strictMono lt)⟩

theorem touched (p : Seen T V E L) (m : x ∈ E) (i : Fin n) (a : Bool) :
    T.label x a ∈ T.X i x := by
  cases a
  · exact (p.outer _ m i).left
  exact (p.outer _ m i).right

theorem distance_le (p : Seen T V E L) (m : x ∈ E) (i : Fin n) (a o : Bool) :
    ‖contact T i x a-contact T i x o‖ ≤ S.d (T.X i x) :=
  Aspect.span (p.outer _ m i).mem (touched p m i o) (touched p m i a)

theorem dir (h : Travel.Cap S U) : Travel.Test S U :=
  ⟨h.unit.trans_le (by norm_num),fun _ m _ l => by linarith only [h.near _ m _ l]⟩

def axis (U : R3) (a : Bool) := if a then U else -U

theorem axis_unit (h : ‖U‖ = 1) (a : Bool) : ‖axis U a‖ = 1 := by
  cases a <;> simp [axis,h]

theorem coord (P U : R3) (a : Bool) : inner ℝ P (axis U a) = Travel.read U a P := by
  cases a <;> simp [axis,Travel.read,Travel.orient,real_inner_comm P U]

end
end Voronoi.StationWalks
