import Voronoi.Condense.Grid

/-!
# Pricing separated directions one color at a time
-/

namespace Voronoi.Condense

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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {k₁ : Finset S.label → Finset S.label} {t₁' : Finset S.label → R3}

def Cost (χ : Option ℕ) (h m : ℕ) :=
  ∀ {S : Sample R3 χ} {p : Plot.Parameters χ} {f : Model S p} {s : Scene f}
    {I : Finset (Finset S.label)} {zone K₀ n e}, levels S.n = h →
      Listed s I zone K₀ n → Separated s I e → I.card ≤ K₀*m

theorem cost (χ : Option ℕ) (r : ℕ) : Needle.Uniform (Cost χ) (Agreement.Bound r) := by
  obtain ⟨u,b,v⟩ := Spots.lists χ r (by norm_num : (0:ℝ) < 1/2)
  refine ⟨_,(Agreement.Bound.const 1).add ((Agreement.Bound.const 6).mul b),?_⟩
  intro h m hm S p f s I zone K₀ n e eq l a
  obtain ⟨H,d,y⟩ := v (S.within I l.mem) (fun _ x => f.roles.three (l.mem x))
  obtain ⟨k,w,z⟩ := place f l.mem (A:=Spots.points (S.within I l.mem)) y e
  change H.card ≤ (support I).card * u (levels S.n) at d
  apply (number w a).trans
  apply (Nat.add_le_add (l.long e) (z.trans (Nat.mul_le_mul_left _ (d.trans
    (Nat.mul_le_mul_right _ (total l)))))).trans
  change K₀ + 2*(K₀*3*u (levels S.n)) ≤ K₀*m
  rw [eq]
  exact (le_of_eq (by ring : K₀ + 2*(K₀*3*u h) = K₀*(1+6*u h))).trans
    (Nat.mul_le_mul_left _ hm)

end
end Voronoi.Condense
