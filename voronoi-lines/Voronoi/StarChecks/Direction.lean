import Voronoi.StarChecks.Up

/-!
# The fixed incident order implies an actual expansion
-/

namespace Voronoi.StarChecks

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {N : Finset (α × α)}

theorem Good.rise (g : Good Y z (near E z (zone k)) T i) (v : T ⊆ near E z (room k))
    (u : Retains V) (w : StarLayers.Fixed V F I (colors E Y) P)
    (s : T ⊆ F) (l : i ∈ I)
    (m : e ∈ T) (n : f ∈ T) (eq : V a e = V a f) (p : P e f) :
    score (Y z i) a e < score (Y z i) a f :=
  g.score_lt v m n (u eq) (w.agree l (s m) (s n) eq p)

theorem west (u : Retains V) (eq : V true e = V true f)
    (d : score o true e < score o true f) : f.2 = e.2 ∧ o.r f.1 < o.r e.1 :=
  ⟨(u eq).symm,o.rev_lt.mp d⟩

theorem east (u : Retains V) (eq : V false e = V false f)
    (d : score o false e < score o false f) : f.1 = e.1 ∧ o.r e.2 < o.r f.2 :=
  ⟨(u eq).symm,d⟩

end
end Voronoi.StarChecks
