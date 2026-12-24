import Voronoi.Clasp.Strong

/-!
# Information at a test observation shared by the two orders
-/

namespace Voronoi.Ledge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

structure Setup (f : Model S p) where
  b : Frame R3
  c : Frame R3
  ε : ℝ
  size : Finset S.label → ℝ
  k : Finset S.label → ℝ
  sign : Finset S.label → ℝ

namespace Setup
variable (z : Setup f)

def price (i : Finset S.label) := allowance f i (z.k i)
def hard (e : Bool) (i : Finset S.label) := Clasp.Force f e z.b i (z.k i) (z.sign i)
def sense (e : Bool) := orient z.ε e
def far (i : Finset S.label) := S.r i * ang f z.c i

structure Entry (i : Finset S.label) : Prop where
  good : Good f i (ang f z.c i) (z.k i)
  pos : 0 < z.size i
  short : f.len i ≤ 16*z.size i
  cost : z.price i ≤ 10^9*z.size i
  space : Brace.Wide (z.size i) (z.far i)
  reads : ∀ e, angle f i ≤ 2*(z.sense e * reading f e i)
  ends : Pitch.Large f i (z.k i) → ∃ e, z.hard e i

def Push (e : Bool) (i j : Finset S.label) :=
  Clasp.Push f e i j (z.sense e) (z.price i) (z.size j) (z.hard e i)

def Connect (e : Bool) (i j : Finset S.label) :=
  Clasp.Joined f e i j (z.sense e) (z.price i) (z.size j) (z.hard e i)

def Direct (e : Bool) (k i : Finset S.label) :=
  Clasp.Direct f e k i (z.sense e) (z.price k) (z.size i)

end Setup

theorem ends (mi : i ∈ S.M) (h : allowance f i K ≤ 10^6 * f.len i ∨
    ∃ e, Strong f b e mi K γ) (x : Pitch.Large f i K) :
    ∃ e, Clasp.Force f e b i K γ := by
  rcases h with l|⟨e,z⟩
  · unfold Pitch.Large at x
    linarith only [x,l,f.pl mi]
  exact ⟨e,mi,z⟩

end
end Voronoi.Ledge
