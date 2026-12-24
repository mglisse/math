import Voronoi.Wing.Origin

/-!
# One fixed outer observation for every step on the middle edge
-/

namespace Voronoi.Wing

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ T K R ρ κ η J : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Ledge Endpoint Departure Pitch Timeline
variable {ι : Type} {M : ℕ} {E V : Finset (ι × ι)} {L : ι → S.label}
variable {r : Fin h → ι × ι → I} {u v w : Fin h} {l a : Fin h → ℝ}
variable {z : Setup f} {A B C D : ι × ι} {G : Fin h → S.label → ℝ}
variable {strong : Bool}
open Aperture
variable {d : Bool}

def Small (z : Setup f) (r : Fin h → ι × ι → I) (C : ι × ι) (i : Finset S.label) :=
  ∀ j, accuracy*z.far i ≤ 10^40*z.price (r j C).val

theorem Small.gap (x : Small z r C i) (hi : z.Entry i) (u : Fin h) :
    10^120*z.size i ≤ z.price (r u C).val := hi.space.small hi.pos (x u)

variable (t : Pattern z E L r M b l a e strong G A B C D)
variable (y : Clean z L r e G A C D)
include t y

theorem choose (u : Fin h) (k : Fin n ↪o Fin h) (m : Arena.count χ ≤ n) :
    (∃ j, Small z r C (r (k j) A).val) ∨ ∃ j, Small z r C (r (k j) D).val := by
  obtain ⟨v,_,x⟩ := exists_min_image (univ : Finset (Fin h))
    (fun j => z.price (r j C).val) ⟨u,mem_univ _⟩
  have far (T : ι × ι) (w : ¬∃ j, Small z r C (r (k j) T).val) (j : Fin n) :
      10^40*z.price (r v C).val ≤ accuracy*z.far (r (k j) T).val := by
    by_contra! h
    exact w ⟨j,fun i => h.le.trans (mul_le_mul_of_nonneg_left (x i (mem_univ _)) (by norm_num))⟩
  by_contra o
  exact both t y v k m (far A (not_or.mp o).1) (far D (not_or.mp o).2)

end
end Voronoi.Wing
