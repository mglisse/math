import Voronoi.Rim.Price

/-!
# Choosing the common spatial origin after the path is fixed
-/

namespace Voronoi.Rim

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T W K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}

theorem choose (g : Advice S b a₁ a₂ (origins S) G)
    (t : u < v ∧ v < t₀)
    (j₀ : Entry s e b ε (a₁ u) (a₂ u) α j x z)
    (i₀ : Entry s e b ε (a₁ v) (a₂ v) β i x y)
    (k₀ : Entry s e b ε (a₁ t₀) (a₂ t₀) γ k x z)
    (d : s.coarse j = s.coarse k)
    (r : Framed b (a₁ v) (S.L z))
    (p : view b (a₁ v) (a₂ v) S x y)
    (q : view b (a₁ v) (a₂ v) S x z)
    (m : view b (a₁ v) (a₂ v) S y z)
    (l : signed ε G v y ≤ signed ε G v z)
    (a : dist (S.Q i x) (S.Q j x) ≤ 90*max (size s i) (size s j))
    (h : size s j < size s i →
      -(ε*station S x i j) ≤ S.d i/1000+100*size s j) :
    ∃ O, Origin s i j x y O := by
  rcases le_or_gt (size s i) (size s j) with c|c
  · rw [max_eq_right c] at a
    exact ⟨_,origin i₀ c a⟩
  rw [max_eq_left c.le] at a
  have v := ordered ⟨t,j₀,i₀,k₀,d,c,a,h c⟩ g r p q m l
  exact ⟨S.Q j x,Arena.origin j₀.mem x,by linarith only [a,positive s i],
    by rw [dist_self]; linarith only [positive s j],by linarith only [v,positive s j]⟩

end
end Voronoi.Rim
