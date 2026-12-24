import Voronoi.Peak.Choice

/-!
# Using the maximum as a second contact for the angular test
-/

namespace Voronoi.Peak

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
variable {best : Finset S.label → Finset S.label}

/-- The extra observation is needed in the small H case only. -/
structure Extra (f : Model S p) (i : Finset S.label) : Prop where
  use : ∃ j ∈ S.M, 990*f.q i < 1000*(D₀[j]-D₀[i]) ∧ Shelter.Comparison f i j

theorem Band.extra (b : Mast.Band f i j) (s : Scene f)
    (l : 990*f.q i < 1000*(D₀[j]-D₀[i])) : Extra f i := by
  have y : f.H i ≤ S.d j := by
    apply b.first.trans
    have := f.enough b.mem
    apply Ticks.above (S.positive_d _ b.later)
    unfold Bend.level Model.diam
    unfold Model.diam at l
    omega
  have z : S.d i ≤ S.d j := by
    apply le_of_lt
    apply Ticks.less (S.positive_d _ b.later)
    have := f.enough b.mem
    unfold Model.diam at l
    omega
  refine ⟨j,b.later,l,b.pair,b.radius,z,b.near s z,?_⟩
  linarith only [b.angle_le,y,Mast.scale b.later b.second,Beam.late f b.later,f.pt b.later]

def leaf (s : Scene f) (i : Finset S.label) := s.net.leaf (s.ref (f.R.short i))

def given (s : Scene f) (best : Finset S.label → Finset S.label) (i : Finset S.label) :=
  s.net.cell (s.ref (f.R.short i)) D₀[best i]

namespace Maxima
variable (b : Maxima f I best)
include b

theorem known (s : Scene f) : Knows I (key f) (fun i => (given s best i,leaf s i)) := by
  intro i mi j mj h
  have r : f.R.short i = f.R.short j := congrArg Prod.fst h
  dsimp only [given,leaf]
  rw [b.fixed mi mj h,r]

theorem indices (v : Names f I name) (u : Shelter.Clean f) (mi : i ∈ I)
    (r : Revisits.Comes I (Again f name) i) (x : ¬ Sentry.Seen s i) :
    s.W i ≤ D₀[best i] ∧ D₀[best i] ≤ f.narrow i := by
  have h := b.large_return v u mi r x
  have a := (b.band v mi).gap s u
  have z := f.w (v.sub mi) s.offset
  have := f.enough (v.sub mi)
  unfold Model.narrow Scene.W
  omega

theorem rest (v : Names f I name) (u : Shelter.Clean f) (mi : i ∈ I)
    (r : Revisits.Comes I (Again f name) i) (x : ¬ Sentry.Seen s i) :
    s.narrow i ≤ given s best i ∧ given s best i ≤ s.coarse i ∧ s.coarse i ≤ leaf s i := by
  have h : s.coarse i ≤ leaf s i := s.pin (v.sub mi) (Mast.low (v.sub mi) (v.small _ mi))
  have g : s.coarse i = s.net.cell (s.ref (f.R.short i)) (s.W i) :=
    Node.ancestors h (s.net.contains ..) rfl
  have l := (s.chain (v.sub mi)).2.2.2.2.2.2.1.trans (s.chain (v.sub mi)).2.2.2.2.2.1
  have t : s.narrow i = s.net.cell (s.ref (f.R.short i)) (f.narrow i) :=
    Node.ancestors (l.trans h) (s.net.contains ..) rfl
  obtain ⟨o,p⟩ := b.indices v u mi r x
  refine ⟨?_,?_,h⟩
  · rw [t]
    exact s.net.nested _ p
  rw [g]
  exact s.net.nested _ o

end Maxima

end
end Voronoi.Peak
