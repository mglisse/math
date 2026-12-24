import Voronoi.Wing.Choice

/-!
# Only the neighbor on the weak end can have small scale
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

theorem small_at_strong (t : Screen z E L r M b l a e strong)
    (p : C ∈ E) (q : A ∈ E) (g : side (!e) C = side (!e) A)
    (h₁ : strong = true) (i j : Fin h) :
    z.price (r i C).val ≤ 10^21*z.size (r j A).val :=
  (t.joined p q g i j).strong (((t.mode i _ p).2 h₁).2)

variable (t : Pattern z E L r M b l a e strong G A B C D)
variable (y : Clean z L r e G A C D)
include t y

theorem first (x : Small z r C (r v A).val) (l : u < v) (r₁ : v < w) : False := by
  have p := t.fork
  have z₁ := strong_only t.toScreen p.c p.a p.ac.symm x (fun i => y.last i v) l r₁
  have a := t.entry v p.a
  linarith only [x.gap a u,a.pos,small_at_strong t.toScreen p.c p.a p.ac.symm z₁ u v]

theorem remain (k : Fin n ↪o Fin h) (m : Arena.count χ ≤ n)
    (l : ∀ i, u < k i) (q : ∀ i, k i < w) :
    strong = true ∧ ∃ v, Small z r C (r v D).val := by
  rcases choose t y u k m with ⟨i,x⟩|⟨i,x⟩
  · exact (first t y x (l i) (q i)).elim
  have p := t.fork
  exact ⟨strong_only t.toScreen p.c p.d p.cd x (fun j => y.first j (k i)) (l i) (q i),k i,x⟩

end
end Voronoi.Wing
