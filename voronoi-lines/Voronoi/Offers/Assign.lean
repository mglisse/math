import Voronoi.Farthest.Priority
import Voronoi.Departure.Route

/-!
# One candidate per endpoint of each pair
-/

namespace Voronoi.Offers

open Finset Exponent Departure Axial Farthest
open scoped Classical
noncomputable section

variable {ι κ : Type} {V : Finset ι} {p : ι → κ} {Z : ι → R3} {r : ι → ℕ}
variable {a b d i j : ι} {x y z : κ} {L : κ → Site R3} {T : κ → R3}
variable {w : κ → κ → ι} {N Q X : R3} {ε δ ρ : ℝ}
variable {n m q : ℕ} {l u : Fin n → ℝ} {G F : κ → κ → Prop}
variable {E : Finset (κ × κ)}
open Height

/-- Only the points for the two endpoints of a pair are tested.
The selected copy has priority over all copies close on the edge scale. -/
def Safe (V : Finset ι) (p : ι → κ) (Z : ι → R3) (r : ι → ℕ) (a b : ι) :=
  Alone p Z V r a (dist (Z a) (Z b)/100)

def route (V : Finset ι) (p : ι → κ) (Z : ι → R3) (r : ι → ℕ)
    (w : κ → κ → ι) : Route V Z where
  Label := κ
  label := p
  rank := r
  join a b := p a ≠ p b ∧ w (p a) (p b) = a ∧ w (p b) (p a) = b ∧
    Safe V p Z r a b ∧ Safe V p Z r b a
  flip _ _ h := ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩
  diff _ _ h := h.1
  target := by
    rintro a b d ⟨_,_,l,_⟩ ⟨_,_,u,_⟩ ne e
    rw [e] at l
    exact ne (l.symm.trans u)
  far _ _ h := h.2.2.2.1

theorem private_of_close (a₀ : Alone p Z V r a ρ)
    (d₀ : dist (Z a) Q ≤ 3*ρ) (d₁ : dist (Z b) Q ≤ 3*ρ) :
    Safe V p Z r a b := by
  intro i m f t v
  apply a₀ i m f t
  linarith only [v,d₀,d₁,dist_triangle_right (Z a) (Z b) Q,
    dist_nonneg (x:=Z a) (y:=Q)]

end
end Voronoi.Offers
