import Voronoi.Aperture.Signs

/-!
# Reading a short chord on the physical labels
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

namespace Screen
variable (t : Screen z E L r M b l a e strong)
include t

theorem mem (p : A ∈ E) (i : Fin h) : (r i A).val ∈ S.M := (t.entry i p).good.mem

theorem hit (p : A ∈ E) (i : Fin h) (d : Bool) :
    S.Hit (r i A).val (label L d A) (label L (!d) A) := by
  rw [label,label,←t.ends i p d,←t.ends i p (!d)]
  exact two f d (t.mem p i)

theorem colors (p : A ∈ E) (q : C ∈ E) (i : Fin h) (d : Bool) :
    S.color (label L d A) = S.color (label L d C) := by
  rw [label,label,←t.ends i p d,←t.ends i q d]
  exact color f d (t.mem p i) (t.mem q i)

theorem site (p : A ∈ E) (i : Fin h) (d : Bool) :
    Pointer.site f d (r i A).val = S.L (label L d A) := congrArg S.L (t.ends i p d)

theorem contact (p : A ∈ E) (i : Fin h) (d : Bool) :
    point f d (r i A).val = S.Q (r i A).val (label L d A) :=
  congrArg (S.Q _) (t.ends i p d)

theorem pole_eq (p : A ∈ E) (i : Fin h) (d : Bool) :
    pole f d (r i A).val = normal S (r i A).val (label L d A) :=
  congrArg (normal S _) (t.ends i p d)

theorem read (p : A ∈ E) (i : Fin h) (d : Bool) :
    reading f d (r i A).val =
      inner ℝ (pole f d (r i A).val) (S.L (label L (!d) A)).u := by
  rw [reading,t.site p i (!d)]
  rfl

theorem framed (p : A ∈ E) (i : Fin h) (d : Bool) :
    Arena.Framed b (l i) (S.L (label L d A)) := by
  cases d
  · exact (t.ready.pair i A p).1
  exact (t.ready.pair i A p).2

end Screen

end
end Voronoi.Aperture
