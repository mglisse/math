import Voronoi.AffinePieces.Union

/-!
# Values independent of the observing edge within a layer
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

def Stable (W : Finset α) (k : ℕ) (u : ι → α → β) :=
  ExceptFor k (fun i => ∀ x ∈ W, ∀ y ∈ W, u i x = u i y)

variable {u : ι → α → β} {v : ι → α → γ}

theorem Stable.prod (p : Stable W k u) (q : Stable W n v) :
    Stable W (k+n) (fun i x => (u i x,v i x)) :=
  (ExceptFor.and p q).map fun _ c x a y b => Prod.ext (c.1 x a y b) (c.2 x a y b)

theorem Stable.map (p : Stable W k u) (r : β → γ) :
    Stable W k (fun i x => r (u i x)) :=
  ExceptFor.map p fun _ c x a y b => congrArg r (c x a y b)

theorem combine [Fintype γ] (u : ι → α → γ → β)
    (s : ∀ j, Stable W k (fun i x => u i x j)) :
    Stable W (Fintype.card γ*k) u := by
  unfold Stable at *
  exact (AffinePieces.all _ s).map fun i c x a y b => funext fun j => c j x a y b

end
end Voronoi.AffinePieces
