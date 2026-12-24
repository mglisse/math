import Voronoi.Tilted.Rule
import Voronoi.Tilted.Node

/-!
# The triples left after the earlier width and angle bounds
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

def Residual (n : ℕ) (S : Sample R3 χ) := Rule n S ∧ ∀ i ∈ S.M, ¬Soft.Large S 4 i ∧ ¬Enough n S i

theorem Residual.data (h : Residual n S) (p : Paths.Group S c J a t)
    (u : c ≤ 1) : Data S a t := by
  refine ⟨p.toMeasurements,fun i mi => (h.1 i mi).1,?_,?_,?_,?_,?_⟩
  · intro i mi
    obtain ⟨x,y,g,l,_⟩ := obstruction mi (h.2 i mi).1
    exact ⟨x,y,g,l⟩
  · intro i x y e l
    rw [← measured p.toMeasurements e.mem]
    exact protect e.mem (h.1 _ e.mem).1 (h.2 _ e.mem).1 e l
  · intro i x y e l
    have d := fails (h.1 _ e.mem).1 (h.2 _ e.mem).2 e l
    have w := h.1.angle (h.2 _ e.mem).2 e l
    exact tiny (ratio_low e.mem) (le_max_of_le_left (norm_nonneg _)) w d
  · intro i x y e
    unfold Chords.slope
    linarith only [p.near _ e.mem _ e.right _ e.left,p.small _ e.mem,u]
  exact fun _ _ _ l g w d => (p.cap _ l _ w _ g _ d).trans u

theorem Residual.cover (h : Residual n S) (k : 1 ≤ n) (p : Paths.Group S c J a t)
    (u : c ≤ 1) : Cover S t (budget (Nat.log 2 n+2)) := by
  have g := h.data p u
  obtain ⟨b,v⟩ := Range.of_gap g k fun _ _ _ e =>
    h.1.angle (h.2 _ e.mem).2 e
  exact Tilted.cover g v

end
end Voronoi.Tilted
