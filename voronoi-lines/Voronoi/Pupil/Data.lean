import Voronoi.Pupil.Far
import Voronoi.Voyage.Stable

/-!
# Angular data shared by both counts
-/

namespace Voronoi.Pupil

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}

structure Team (s : Scene f) (I : Finset (Finset S.label))
    (b : Frame R3) (ε : ℝ) (n m L₀ : ℕ) (g : Canopy.Net R3)
    (q : Finset S.label → R3) (r : Finset S.label → β₁)
    (a : Bool → Finset S.label → Tag g) : Prop
    extends Batch.Data f I .stable n where
  aim : Setting f I .stable b ε
  grid : Grid f I q g m
  long : Long s I g a L₀
  along : Along f I g r
  travel : Voyage.Pairwise (plan s I r a)

theorem Keys.knownPlan (x : Keys f I J₁ rep) (s : Scene f)
    (a : Bool → Finset S.label → Tag g) : (plan s I rep a).Known := by
  intro i mi j mj w
  exact x.known mi mj (short.mp w).2

theorem Keys.travel (x : Keys f I J₁ rep) (s : Scene f) (sub : I ⊆ S.M)
    (a : Bool → Finset S.label → Tag g) : Voyage.Pairwise (plan s I rep a) := by
  apply Voyage.keys sub (x.knownPlan s a)
  intro i mi j mj w
  have t := (short.mp w).2
  exact ⟨_,x.subset (x.here i mi),x.place _ mi,by rw [t]; exact x.place _ mj⟩

theorem team (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (x : Keys f I J₁ rep) (v : Grid f I (pole f false ∘ rep) g m)
    (l : Long s I g a L₀) :
    Team s I b ε n m L₀ g (pole f false ∘ rep) rep a :=
  ⟨c,y,v,l,x.along v,x.travel s c.mem a⟩

end
end Voronoi.Pupil
