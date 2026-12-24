import Voronoi.Aperture.Modes

/-!
# One choice of turn and strong end for the entire table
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

def cost (k n : ℕ) := k*(2*8^n)

theorem select [Fintype ι] (t : Table z E L r M)
    (many : 8*n < h)
    (test : ∀ F ⊆ E, ∀ k : Fin (n+1) ↪o Fin h, ∀ b l a e strong,
      Screen z F L (r ∘ k) M b l a e strong → Cheap F m) :
    Cheap E (cost m h) := by
  let d := fun A i => code z (r i A).val
  have b : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  unfold cost
  rw [←b]
  refine ContactOrder.words d (by rwa [b]) ?_
  rintro F y ⟨A,p⟩ k same
  let w := d A (k 0)
  have f₁ (i : Fin (n+1)) (C : ι × ι) (q : C ∈ F) : code z (r (k i) C).val = w :=
    same C q A p i 0
  obtain ⟨l,a,x⟩ := (t.panel.sub y k).ready (σ:=w.1) ⟨A,p⟩
    (fun i C q => congrArg Prod.fst (f₁ i C q))
  refine test F y k _ l a w.2.1 w.2.2 ⟨t.sub y k,?_,x⟩
  intro i C q
  rw [←f₁ i C q]
  exact (exists_mode z _).choose_spec (t.entry _ (y q))

end
end Voronoi.Aperture
