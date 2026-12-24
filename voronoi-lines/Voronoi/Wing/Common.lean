import Voronoi.Wing.Weak

/-!
# Two strong rows are close at the smaller of their scales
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

theorem one (t : Screen z E L r M b l a e true)
    (p : B ∈ E) (q : D ∈ E) (g : side (!e) B = side (!e) D) (i j : Fin h) :
    dist (point f e (r i B).val) (point f e (r j D).val) ≤
      10^40*z.size (r j D).val := by
  have x := t.entry i p
  have y := t.entry j q
  have h₀ : f.len (r i B).val ≤ z.price (r i B).val := x.good.chord
  have h₁ : dist (point f (!e) (r i B).val) (point f (!e) (r j D).val) ≤
      10^17*(z.price (r i B).val+z.size (r j D).val) := (t.joined p q g i j).distance
  let a := point f e (r i B).val
  let c := point f e (r j D).val
  let x₀ := point f (!e) (r i B).val
  let y₀ := point f (!e) (r j D).val
  have z₁ : dist a c ≤ dist a x₀ + dist x₀ y₀ + dist c y₀ := by
    linarith only [dist_triangle_right a c y₀,dist_triangle a x₀ y₀]
  dsimp only [a,c,x₀,y₀] at z₁
  rw [Aperture.chord,Aperture.chord] at z₁
  linarith only [h₀,h₁,z₁,small_at_strong t p q g rfl i j,y.short,y.pos]

theorem common (t : Screen z E L r M b l a e true)
    (p : B ∈ E) (q : D ∈ E) (g : side (!e) B = side (!e) D) (i j : Fin h) :
    dist (point f e (r i B).val) (point f e (r j D).val) ≤
      10^40*min (z.size (r j B).val) (z.size (r j D).val) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^40)]
  apply le_min _ (one t p q g i j)
  rw [dist_comm, t.same p j i]
  exact one t q p g.symm j i

end
end Voronoi.Wing
