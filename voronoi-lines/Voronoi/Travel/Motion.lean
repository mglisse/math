import Voronoi.Travel.Cones

/-!
# Using a common origin once both contacts travel
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Synchrony
variable {e e' : Edges F} {b₁ b₂ : Bool} {r₀ : Ribbon.Rows S F n}

theorem projected (h : ‖U‖ = 1) (b : Bool) (X Y : R3) :
    dist (read U b X) (read U b Y) ≤ ‖X-Y‖ := by
  rw [Real.dist_eq]
  have e := abs_real_inner_le_norm U (X-Y)
  rw [h,one_mul,inner_sub_right] at e
  cases b
  · change |-inner ℝ U X- -inner ℝ U Y| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    exact e
  exact e

theorem Lead.compare (h : Lead U b₁ d X Y) :
    ‖Y-X‖ ≤ 8*Dist.dist (read U b₁ Y) (read U b₁ X) :=
  h.dist.trans (mul_le_mul_of_nonneg_left (by rw [Real.dist_eq]; exact le_abs_self _) (by norm_num))

namespace Steps
variable (p : Steps S F n U signs)

abbrev loc (i : Fin n) (e : Edges F) (b : Bool) := spot S p.row i e b

theorem moving (V : Motion χ) (q : ℕ) (O : R3) (z : Fin V.need → Fin n)
    (l h : Fin V.need → ℝ)
    (nonneg : ∀ i, 0 ≤ l i) (ordered : ∀ i, l i ≤ h i)
    (gap : ∀ ⦃i j⦄, i < j → 100*h i < l j)
    (inside : ∀ i e b, ‖p.loc (z i) e b-O‖ ∈ Set.Icc (l i) (h i)) :
    Sparse univ F q (V.price V.need (levels S.n)) := by
  refine V.cover q (S:=S.inUnits O one_pos) le_rfl nonneg ordered gap ?_
  intro x y g i
  let e : Edges F := ⟨(x,y),g⟩
  have h := p.hit (z i) e
  refine ⟨p.row (z i) e,⟨h.mem,h.left,h.right,h.ne⟩,?_⟩
  intro t w
  rw [Bundle.translated_foot]
  rcases w with rfl|rfl
  · exact inside i e false
  exact inside i e true

theorem gaps (V : Motion χ) (q : ℕ) (O : R3) (z : Fin V.need → Fin n)
    (e₀ : Edges F)
    (gap : ∀ ⦃i j⦄, i < j → ∀ e f a b, 100*‖p.loc (z i) e a-O‖ < ‖p.loc (z j) f b-O‖) :
    Sparse univ F q (V.price V.need (levels S.n)) := by
  let g := fun i (r : Edges F × Bool) => ‖p.loc (z i) r.1 r.2-O‖
  letI : Nonempty (Edges F) := ⟨e₀⟩
  choose l low using fun i => Finite.exists_min (g i)
  choose h high using fun i => Finite.exists_max (g i)
  exact p.moving V q O z (fun i => g i (l i)) (fun i => g i (h i)) (fun _ => norm_nonneg _)
    (fun i => low i (h i)) (fun i j lt => gap lt _ _ _ _)
    (fun i e b => ⟨low i (e,b),high i (e,b)⟩)

end Steps

end
end Voronoi.Travel
