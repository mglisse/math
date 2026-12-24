import Voronoi.Aperture.Selection

/-!
# An ordered fork suffices for the weighted estimate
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

abbrev label (L : ι → S.label) (e : Bool) (A : ι × ι) := L (side e A)

structure Pattern (z : Setup f) (E : Finset (ι × ι)) (L : ι → S.label)
    (r : Fin h → ι × ι → I) (M : ℕ) (b : Frame R3) (l a : Fin h → ℝ)
    (e strong : Bool) (G : Fin h → S.label → ℝ) (A B C D : ι × ι) : Prop
    extends Screen z E L r M b l a e strong where
  advice : Arena.Advice S b l a (Arena.origins S) G
  fork : Medians.Fork E L e (Arena.signed (z.sense e) G) A B C D

theorem Pattern.sub (t : Pattern z E L r M b l a e strong G A B C D)
    (y : Fin m ↪o Fin h) :
    Pattern z E L (r ∘ y) M b (l ∘ y) (a ∘ y) e strong (G ∘ y) A B C D :=
  ⟨t.toScreen.sub y,t.advice.sub y,t.fork.restrict y⟩

def Excludes (χ : Option ℕ) (n : ℕ) :=
  ∀ {S : Sample R3 χ} {p : Plot.Parameters χ} {f : Model S p} {z : Setup f}
    {ι : Type} {E : Finset (ι × ι)} {L : ι → S.label} {I : Finset (Finset S.label)}
    {r : Fin n → ι × ι → I} {M : ℕ} {b : Frame R3} {l a : Fin n → ℝ}
    {e strong : Bool} {G : Fin n → S.label → ℝ} {A B C D : ι × ι},
    Pattern z E L r M b l a e strong G A B C D → False

theorem large [Fintype ι] (y : Excludes χ n)
    (t : Screen z E L r M b l a e strong) (q : Medians.Steps n ≤ h) :
    Cheap E (M+(M+M)) := by
  obtain ⟨G,u⟩ := Arena.choice S b (Arena.origins S) t.ready.windows
  apply Medians.bound (s:=e) (u.sign (t.sign e)) t.count q
  intro k A B C D w
  exact y (A:=A) (B:=B) (C:=C) (D:=D) (G:=G ∘ k) ⟨t.sub k,u.sub k,w⟩

end
end Voronoi.Aperture
