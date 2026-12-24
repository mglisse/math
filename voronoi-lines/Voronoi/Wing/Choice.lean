import Voronoi.Wing.Both

/-!
# Choosing the side that sees the far line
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

theorem flank (t : Screen z E L r M b l a e strong)
    (p : C ∈ E) (q : D ∈ E) (d : Bool) (x : u < v) (y : v < w) :
    ∃ i, Flank.Chosen f d z.c (r v D).val (r i C).val := by
  by_cases h : Flank.Left f d z.c (r v D).val
  · exact ⟨u,fun _ => t.gap x p q,fun l => (l h).elim⟩
  exact ⟨w,fun l => (h l).elim,fun _ => t.gap y q p⟩

theorem near (t : Screen z E L r M b l a e strong)
    (p : C ∈ E) (q : D ∈ E) (g : side d C = side d D)
    (x : Small z r C (r v D).val) (i : Fin h) :
    dist (point f d (r v D).val) (point f d (r i C).val) ≤ 10^55*z.price (r i C).val := by
  have y := t.entry v q
  have h : dist (point f d (r i C).val) (point f d (r v D).val) ≤
      10^17*(z.price (r i C).val+z.size (r v D).val) :=
    (t.joined p q g i v).distance
  rw [dist_comm]
  linarith only [y.pos,x.gap y i,h]

theorem strong_only (t : Screen z E L r M b l a e strong)
    (p : C ∈ E) (q : D ∈ E) (g : side d C = side d D)
    (x : Small z r C (r v D).val)
    (o : ∀ i, Pitch.Compared f d (r v D).val (r i C).val)
    (l : u < v) (y : v < w) : strong = true := by
  obtain ⟨i,z₁⟩ := flank t p q d l y
  have a := t.entry v q
  by_contra h
  have h₀ : strong = false := Bool.eq_false_iff.mpr h
  exact Brace.exclude a.good (t.entry i p).good t.caps
    (t.incident q p g.symm v i) z₁ (o i) a.space a.short (x i)
    (near t p q g x i) ((t.mode i _ p).1 h₀)

end
end Voronoi.Wing
