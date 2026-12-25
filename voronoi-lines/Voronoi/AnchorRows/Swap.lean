import Voronoi.PinnedScale.Count

/-!
# Exchanging the two endpoint classes
-/

namespace Voronoi.AnchorRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

def swap (T : Table S Z n) : Table S Z n := ⟨fun e => (T.l e).swap,T.C,T.X⟩

def flip (V : Bool → Z → β) (a : Bool) := V (!a)

theorem bounded {α : Type} {labels : Z → α × α} (p : StarTriples.Bounded V labels E L) :
    StarTriples.Bounded (flip V) (fun e => (labels e).swap) E L := by
  constructor
  · intro a x z m l eq
    cases a
    · exact p.fixed true m l eq
    exact p.fixed false m l eq
  intro a j d
  refine (card_le_card ?_).trans (p.limit (!a) j d.swap)
  intro x m
  obtain ⟨t,a₀,b₀⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨t,a₀,(congrArg Prod.swap b₀ : (labels x).swap.swap = d.swap)⟩

theorem flip_thin (p : ThinAt (flip V) E J) : ThinAt V E J :=
  Log.Cut.Overlap.Thin.flip p

end
end Voronoi.AnchorRows
