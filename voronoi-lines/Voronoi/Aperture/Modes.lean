import Voronoi.Ledge.Tests

/-!
# A word records the turn and the end with forced motion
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

/-- The factor ten between the two thresholds allows a change of pole
inside a smaller angular window. -/
def Mode (z : Setup f) (i : Finset S.label) (e strong : Bool) :=
  (strong = false → z.price i ≤ 10^13*f.len i) ∧
  (strong = true → Pitch.Large f i (z.k i) ∧ z.hard (!e) i)

theorem exists_mode (z : Setup f) (i : Finset S.label) :
    ∃ r : Bool × Bool, z.Entry i → Mode z i r.1 r.2 := by
  by_cases h : z.Entry i
  · by_cases g : Pitch.Large f i (z.k i)
    · obtain ⟨e,x⟩ := h.ends g
      refine ⟨(!e,true),fun _ => ⟨by simp,fun _ => ⟨g,?_⟩⟩⟩
      simpa only [Bool.not_not] using x
    exact ⟨(false,false),fun _ => ⟨fun _ => by
      change allowance f i (z.k i) ≤ _
      unfold Pitch.Large at g
      linarith only [g,f.pl h.good.mem],by simp⟩⟩
  exact ⟨(false,false),fun v => (h v).elim⟩

def code (z : Setup f) (i : Finset S.label) :=
  (Vane.face z.c (pole f false i),(exists_mode z i).choose)

structure Screen (z : Setup f) (E : Finset (ι × ι)) (L : ι → S.label)
    (r : Fin h → ι × ι → I) (M : ℕ) (b : Frame R3) (l a : Fin h → ℝ)
    (e strong : Bool) : Prop extends Table z E L r M where
  mode : ∀ i, ∀ A ∈ E, Mode z (r i A).val e strong
  ready : Vane.Ready E b l a (Kite.left S L) (Kite.right S L)
    (Kite.poles f false r) (Kite.angles f false z.c r)

theorem Screen.sub (t : Screen z E L r M b l a e strong) (y : Fin m ↪o Fin h) :
    Screen z E L (r ∘ y) M b (l ∘ y) (a ∘ y) e strong :=
  ⟨t.toTable.sub Subset.rfl y,fun _ => t.mode _,
   ⟨t.ready.windows.sub y,fun _ => t.ready.pos _,fun _ => t.ready.pair _,
    fun _ => t.ready.aim _⟩⟩

end
end Voronoi.Aperture
