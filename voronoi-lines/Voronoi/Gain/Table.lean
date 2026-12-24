import Voronoi.Gain.Costs

/-!
# Successive visits of a short group in the selected annuli
-/

namespace Voronoi.Gain

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}

structure Table (s : Scene f) (c₀ : Settings p) (I : Finset (Finset S.label))
    (name : Finset S.label → ℕ) {n : ℕ} {E : Finset (S.label × S.label)}
    (A : Fin n → E → Finset S.label) (O : R3) (T : ℝ) : Prop where
  names : Names f I name
  clean : Shelter.Clean f
  free : Revisits.Free I (Again f name)
  mem : ∀ i a, A i a ∈ I
  edge : ∀ i a, f.R.short (A i a) = a.val
  same : ∀ i j a, name (A i a) = name (A j a)
  ranges : Horizon.Ranges s.far (Compass.contact f) A O T c₀.R

namespace Table
variable (b : Table s c₀ I name A₀ O T)
include b

theorem sub (j : F₁ ⊆ E₀) (v : Fin m ↪o Fin n) : Table s c₀ I name
    (fun (t : Fin m) (a : F₁) => A₀ (v t) ⟨_,j a.prop⟩) O T :=
  ⟨b.names,b.clean,b.free,fun _ _ => b.mem ..,fun _ _ => b.edge ..,fun _ _ _ => b.same ..,
    b.ranges.pos,fun _ _ _ => b.ranges.near ..,fun _ _ => b.ranges.low ..,
    fun _ _ h _ _ => b.ranges.grow _ _ (v.strictMono h) ..⟩

theorem member (t) (a) : A₀ t a ∈ S.M := b.names.sub (b.mem ..)
theorem pair (t u a) : f.R.short (A₀ t a) = f.R.short (A₀ u a) :=
  (b.edge _ _).trans (b.edge _ _).symm

theorem bands (h : r₀ < r₁) (a) : Guard.band S (A₀ r₀ a) < Guard.band S (A₀ r₁ a) :=
  b.names.order b.clean (b.mem ..) (b.mem ..) (b.pair ..) (b.same ..)
    (b.ranges.strict c₀.large h a a) (b.free (b.mem ..) (b.mem ..)) (b.free (b.mem ..) (b.mem ..))

theorem path (a) : Path s T (fun r => A₀ r a) := by
  refine ⟨fun _ => b.member ..,fun _ =>
    (le_mul_of_one_le_left b.ranges.pos.le c₀.large.le).trans (b.ranges.low ..),?_⟩
  intro i j h
  have v := b.names.jump s (b.mem i a) (b.mem j a) (b.pair ..) (b.same ..) (b.bands h a)
  apply le_trans _ (upper s (b.member j a) (b.names.small _ (b.mem ..)))
  linarith only [v,f.pt (b.member i a)]

theorem located (t a) : Duo.Located f O T (A₀ t a) :=
  c₀.locate (b.member ..) b.ranges.pos
    ((b.ranges.low ..).trans (s.travel (b.member ..)).2) (b.ranges.near t a)

theorem advance (h : r₀ < r₁) (a) : Duo.Advance s T (A₀ r₀ a) (A₀ r₁ a) := by
  have t := b.bands h a
  have r : S.r (A₀ r₀ a) ≤ S.r (A₀ r₁ a) := by
    linarith only [Dial.band f (b.member ..) (b.member ..) t,S.positive_r _ (b.member r₀ a)]
  have l := Compass.enough s (b.member ..) (b.pair r₀ r₁ a) r (s.travel (b.member ..)).2
    (b.names.turn s (b.mem ..) (b.mem ..) (b.pair ..) (b.same ..) t)
  exact ⟨b.pair ..,l.turn,fun e => by
    rw [mul_assoc]
    exact c₀.angular b.ranges.pos (b.ranges.low r₀ a) (l.last e)⟩

end Table

end
end Voronoi.Gain
