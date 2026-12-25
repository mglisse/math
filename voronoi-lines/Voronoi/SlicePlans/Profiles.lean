import Voronoi.SlicePlans.Axes

/-!
# The horizontal coordinate of a site is affine in height
-/

namespace Voronoi.SlicePlans

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {E T : Finset (S.label × S.label)} {e g z : S.label × S.label}
variable {L H : S.label × S.label → Fin b → ℝ} {B : Fin b → S.label × S.label → ℝ}
variable {D : S.label × S.label → Fin b → Finset S.label} {t : Fin b}
variable {f : View}

def profile (f : View) (A : Site R3) : Slopes.Form :=
  ((f.loc A 1).re - (f.loc A 0).re,(f.loc A 0).re)

theorem read (f : View) (A : Site R3) (z : ℝ) :
    Slopes.value (profile f A) z = (f.loc A z).re := by
  have v := f.loc_linear A 0 1 z
  rw [show lin z 0 1 = z by simp [lin]] at v
  rw [v]
  simp only [profile,Slopes.value,lin]
  ring

def rel {α : Type} (E : Finset (α × α)) (x y : α) := (x,y) ∈ E

def loss (d n : ℕ) := miss d n + miss d n

end
end Voronoi.SlicePlans
