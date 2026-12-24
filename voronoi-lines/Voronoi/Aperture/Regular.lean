import Voronoi.Aperture.Order

/-!
# Three regular direction comparisons suffice for the outer test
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

structure Clean (z : Setup f) (L : ι → S.label) (r : Fin h → ι × ι → I)
    (e : Bool) (G : Fin h → S.label → ℝ) (A C D : ι × ι) : Prop where
  middle : ∀ i, Arena.signed (z.sense e) G i (label L e C) ≤
    Arena.signed (z.sense e) G i (label L (!e) C)
  first : ∀ i j, Pitch.Compared f e (r j D).val (r i C).val
  last : ∀ i j, Pitch.Compared f (!e) (r j A).val (r i C).val

namespace Pattern
variable (t : Pattern z E L r M b l a e strong G A B C D)
include t

theorem clean (x : n+3 ≤ h) :
    ∃ k : Fin n ↪o Fin h, Clean z L (r ∘ k) e (G ∘ k) A C D := by
  let d := fun y w => Bearing.usually t.ready.windows b ((S.L w).u-(S.L y).u)
  obtain ⟨k,y⟩ := Exposure.suborder ((d (label L e C) (label L (!e) C)).and
    ((d (label L (!e) C) (label L (!e) D)).and (d (label L e C) (label L e A)))) x
  have p := t.fork
  refine ⟨k,fun i => (t.before p.c (k i) e t.advice (y i).1).le,
    fun i j => t.compare p.c p.d (k i) (k j) e p.cd t.advice (y i).2.1 (p.cd_le _),?_⟩
  intro i j
  apply t.compare p.c p.a (k i) (k j) (!e) p.ac.symm t.advice
  · rw [Bool.not_not]
    exact (y i).2.2
  rw [Bool.not_not]
  exact reverse (z:=z) (e:=e) (p.ac_le _)

end Pattern

end
end Voronoi.Aperture
