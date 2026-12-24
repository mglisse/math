import Voronoi.Peak.Layout

/-!
# The only outstanding tests take place around a common origin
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}

/-- The subfamily has one origin and is in one of the two regimes.
No time orders or lists from the spatial argument remain. -/
def Target (p : Plot.Parameters χ) (h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {κ₁ : Type} {tag : Finset S.label → κ₁},
    levels S.n = h → Scene f → Needle.Prices S f.t f.R n →
    ∀ I ⊆ S.M, Kind f I tag → Origins.Room I f.pos (localBound f) (farBound f) f.t →
      Sight.Select I n (Sight.Tests f.R tag (Guard.band S) h n)

theorem finish (z : Target p h n) (eq : levels S.n = h) (s : Scene f)
    (a : Needle.Prices S f.t f.R n) (u : I ⊆ S.M) (b : Kind f I tag) :
    Sight.Final I f.R s.coarse s.narrow tag (Guard.band S) h n :=
  ⟨R3,inferInstance,Node.radius,Node.center,f.pos,S.d,localBound f,farBound f,f.t,
    layout s u,fun _ j => a.moves _ (j.trans u),fun _ j => z eq s a _ (j.trans u) (b.sub j)⟩

theorem large (z : Target p h n) (c : Compass.Paid p F h n) (eq : levels S.n = h)
    (o : Branches.Walks w w') (a : Needle.Prices S f.t f.R n) (u : Shelter.Clean f)
    (q : I ⊆ S.M) (x : ∀ i ∈ I, Bend.Big f i) (m : ℕ) :
    Double.Cases f.R s.coarse s.bottom w w' (Sentry.Seen s) (Guard.band S) h F m n I :=
  ⟨Bend.Back s,s.narrow,.inl ⟨Bend.large_case c eq o q x u,finish z eq s a q (.inl x)⟩⟩

theorem small (z : Target p h n) (c : Gain.Paid p h n) (eq : levels S.n = h)
    (o : Branches.Walks w w') (a : Needle.Prices S f.t f.R n) (u : Shelter.Clean f)
    (v : Mast.Sorted f I name) (l : 1 ≤ n) (d : units I f.R.short name ≤ m) (F : ℕ) :
    Double.Cases f.R s.coarse s.bottom w w' (Sentry.Seen s) (Guard.band S) h F m n I := by
  obtain ⟨b,t⟩ := maxima f I
  refine ⟨Mast.Again f name,s.narrow,.inr ⟨ℕ,ℕ,ℝ,inferInstance,inferInstance,name,w ∘ s.far,
    f.H,Mast.scaleAt s,given s b,leaf s,closed c eq o.left a u v d l t,?_⟩⟩
  intro J j r
  apply finish z eq s a (j.trans v.sub)
  exact .inr ⟨fun _ y => final v.toNames u t (j y) (r _ y).1 (r _ y).2,
    fun _ _ _ _ e => congrArg Prod.snd e⟩

end
end Voronoi.Peak
