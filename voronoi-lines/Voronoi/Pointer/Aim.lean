import Voronoi.Pointer.Angles

/-!
# Partition into observations governed by one setting
-/

namespace Voronoi.Pointer

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem aim (s : Scene f) (z : Batch.Data f I zone n) :
    Sight.Select I 4 (fun J => ∃ b ε, Setting f J zone b ε) := by
  let c i := decide (0 ≤ reading f false i)
  let d i := decide (0 ≤ sense (c i) * Steering.coord s.signed.frame (vector f false i))
  apply Sight.select ((card_le_univ (I.image fun i => (c i,d i))).trans (by decide))
  rintro J j ⟨i,m⟩ same
  refine ⟨axes s.signed.frame (d i),sense (c i),?_,sense_abs _,?_,?_⟩
  · unfold axes
    split
    · exact s.signed.caps
    exact s.signed.caps.flip
  · intro l ml e
    obtain ⟨u,v⟩ : c i = c l ∧ d i = d l := Prod.mk.inj (same i m l ml)
    rw [u,v]
    exact selected _ _ _ _ _ rfl _
  intro r l ml e
  have t := j ml
  rw [show c i = c l from (Prod.mk.inj (same i m l ml)).1]
  exact pairing (z.mem t) (big (z.mem t) (z.here _ t) r) (sense_abs _) (positive_sense _) _

theorem Setting.chosen (x : Setting f I zone b ε) (a : I ⊆ S.M) (mi : i ∈ I) (e) :
    Steering.Chosen b (ball f e (a mi)) (site f (!e) i) (orient ε e) :=
  fun _ => x.points _ mi _

end
end Voronoi.Pointer
