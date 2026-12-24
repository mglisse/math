import Voronoi.Aperture.Judgement

/-!
# Information independent of the order of the two ends
-/

namespace Voronoi.Aperture

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ T K R ρ κ η J : ℝ}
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

theorem opposite (z : Setup f) (e : Bool) : z.sense (!e) = -z.sense e := by
  cases e <;> simp [Setup.sense,Pointer.orient]

theorem reverse (v : Arena.signed (z.sense e) G u x ≤ Arena.signed (z.sense e) G u y) :
    Arena.signed (z.sense (!e)) G u y ≤ Arena.signed (z.sense (!e)) G u x := by
  simp only [Arena.signed,opposite,neg_mul,neg_le_neg_iff]
  exact v

theorem chord (f : Model S p) (e : Bool) (i : Finset S.label) :
    dist (point f e i) (point f (!e) i) = f.len i := by
  rw [dist_eq_norm]
  cases e
  · exact norm_sub_rev _ _
  rfl

theorem two (f : Model S p) (e : Bool) (mi : i ∈ S.M) :
    S.Hit i (f.R.atEnd e i) (f.R.atEnd (!e) i) := by
  cases e
  · exact (f.chord mi).hit
  exact (f.chord mi).hit.symm

theorem color (f : Model S p) (e : Bool) (mi : i ∈ S.M) (mj : j ∈ S.M) :
    S.color (f.R.atEnd e i) = S.color (f.R.atEnd e j) := by
  obtain ⟨x,y⟩ := Prod.mk.inj (f.data.same i mi j mj)
  obtain ⟨v,_⟩ := Prod.mk.inj y
  cases e <;> assumption

end
end Voronoi.Aperture
