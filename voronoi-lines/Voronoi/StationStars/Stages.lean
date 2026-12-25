import Voronoi.Stations.Move
import Voronoi.TurnStars.Graph

/-!
# Four nearby edges on eight common ranges
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

def read (T : Table S Z n) (f : Frame R3) (i : Fin n) (e : Z) :=
  value S f (T.X i e) (T.l e).1

def Bad (T : Table S Z 8) (V : Bool → Z → β) (E : Finset Z) (f : Frame R3) (e : Z) :=
  ∃ x ∈ E, V true e = V true x ∧ read T f 0 x < read T f 7 e

/-- This information is needed only for a few edges at a time
and can be verified in coordinates chosen for them. -/
structure Stage (T : Table S Z 8) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (f : Frame R3) (s : ℝ) (r : Fin 8 → Set ℝ) : Prop
    extends Seen T V E L where
  caps : Caps S f
  order : ∀ ⦃i j⦄, i < j → Stations.Ordered (r i) (r j)
  far : ∀ e ∈ E, ∀ i, Far S s (T.X i e) (T.l e).1 (T.l e).2
  slot : ∀ e ∈ E, ∀ i, pos S (T.X i e) (T.l e).2 ∈ r i
  turn : ∀ e ∈ E, ∀ z ∈ E, V false e = V false z → ∀ i j, i < j →
    Advance S f (T.X i e) (T.l e).1 (T.l e).2 (T.X j z)

theorem Stage.trial (p : Stage T₈ V E L f s R₀) (m : e ∈ E) (u : z ∈ E)
    (eq : V false e = V false z) (bad : Bad T₈ V E f e)
    (i : Fin 8) (l : 0 < i) (h : i < 5) :
    Straddle S f s (R₀ i) (normalAt T₈ 5 z) (T₈.l e).2 := by
  obtain ⟨x,v,ex,lo⟩ := bad
  have a : (T₈.l z).1 = (T₈.l e).1 := p.copies.fixed false u m eq.symm
  have b : (T₈.l x).2 = (T₈.l e).2 := p.copies.fixed true v m ex.symm
  have r := p.far _ u 5
  rw [a] at r
  have q := p.turn _ u _ m eq.symm _ _ (show (5:Fin 8) < 6 by decide)
  rw [a] at q
  have t := p.turn _ m _ m rfl _ _ (show (6:Fin 8) < 7 by decide)
  have w := q.anchor p.caps r (p.far _ m 6) t
  rw [normalAt,a]
  refine ⟨⟨_,_,p.far _ m i,p.slot _ m i,above p.caps (p.far _ m i) r.hit.mem r.hit.left
    (p.turn _ m _ u eq _ _ h)⟩,?_⟩
  rw [← b]
  exact ⟨_,_,p.far _ v i,p.slot _ v i,below p.caps (p.far _ v i) r.hit.mem r.hit.left
    (p.far _ v 0) (p.turn _ v _ v rfl _ _ l)
    (lo.trans ((t.strict (p.far _ m 6)).trans (q.strict r)))
    (by rw [b]; exact w.trans (sub_le_sub_left lo.le _))⟩

end
end Voronoi.StationStars
