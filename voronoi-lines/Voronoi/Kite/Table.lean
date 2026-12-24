import Voronoi.Rail.Trial
import Voronoi.Vane.Contacts

/-!
# The geometric data needed from either time order
-/

namespace Voronoi.Kite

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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline

def angle (f : Model S p) (e : Bool) (c : Frame R3) (i : Finset S.label) :=
  ‖pole f e i-c.N‖

def angles (f : Model S p) (e : Bool) (c : Frame R3) (r₀ : Fin h → ι × ι → I) :=
  fun i a => angle f e c (r₀ i a).val

def poles (f : Model S p) (e : Bool) (r₀ : Fin h → ι × ι → I) :=
  fun i a => pole f e (r₀ i a).val

def left (S : Sample R3 χ) (L₁ : ι → S.label) (a : ι × ι) := S.L (L₁ a.1)
def right (S : Sample R3 χ) (L₁ : ι → S.label) (a : ι × ι) := S.L (L₁ a.2)

structure Table (s : Scene f) (I : Finset (Finset S.label)) (e : Bool)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (name : ι × ι → β₁)
    (M : ℕ) (r₀ : Fin h → ι × ι → I) : Prop where
  mem : I ⊆ S.M
  near : ∀ i, ∀ a ∈ E₀, L₁ a.1 = f.R.atEnd e (r₀ i a).val
  far : ∀ i, ∀ a ∈ E₀, L₁ a.2 = f.R.z (r₀ i a).val
  cell : ∀ u v, ∀ a ∈ E₀, ∀ c ∈ E₀, a.2 = c.2 → s.coarse (r₀ u a).val = s.coarse (r₀ v c).val
  label : ∀ u v, ∀ a ∈ E₀, ∀ c ∈ E₀, L₁ a.1 = L₁ c.1 → L₁ a.2 = L₁ c.2 →
    s.coarse (r₀ u a).val = s.coarse (r₀ v c).val → name a = name c
  price : ∀ h x y, (E₀.filter fun a => Endpoint.side h a = x ∧ name a = y).card ≤ M

structure Screen (s : Scene f) (I : Finset (Finset S.label)) (e : Bool)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (name : ι × ι → β₁)
    (M : ℕ) (r₀ : Fin h → ι × ι → I) (c : Frame R3) (τ : ℝ) : Prop
    extends Table s I e E₀ L₁ name M r₀ where
  unit : |τ| = 1
  panel : Vane.Panel E₀ c (left S L₁) (right S L₁) (poles f e r₀) (angles f e c r₀)
  room : ∀ i, ∀ a ∈ E₀, 10^7*Rim.size s (r₀ i a).val ≤
    Departure.accuracy*(S.r (r₀ i a).val*angles f e c r₀ i a)
  toward : ∀ i j, ∀ a ∈ E₀, ∀ c ∈ E₀, a.1 = c.1 →
    Toward s (L₁ a.1) (r₀ i a).val (r₀ j c).val τ

end
end Voronoi.Kite
