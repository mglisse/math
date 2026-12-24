import Voronoi.Peak.Closed
import Voronoi.Bend.Test

/-!
# A single layout for the two angular cases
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

variable {κ₁ : Type} {tag : Finset S.label → κ₁}

/-- Only the short-pair supply differs. In the small H case the
price of a short name already includes its radius band. -/
def Kind (f : Model S p) (I : Finset (Finset S.label)) (tag : Finset S.label → κ₁) :=
  (∀ i ∈ I, Bend.Big f i) ∨
    (∀ i ∈ I, Bend.Small f i ∧ Extra f i) ∧
      Knows I (fun i => (f.R.short i,tag i)) (Guard.band S)

theorem Kind.sub (v : Kind f I tag) (j : I₁ ⊆ I) : Kind f I₁ tag := by
  rcases v with v|⟨a,b⟩
  · exact .inl (fun _ m => v _ (j m))
  exact .inr ⟨fun _ m => a _ (j m),b.sub j⟩

def localBound (f : Model S p) (i : Finset S.label) := Bend.reach f i 20
def farBound (f : Model S p) (i : Finset S.label) := Bend.reach f i 1020

theorem pin (s : Scene f) (mi : i ∈ S.M) : 100*(s.coarse i).radius ≤ localBound f i := by
  rw [s.basic mi]
  apply (mul_le_mul_of_nonneg_right (by norm_num [Ticks.pow16] : (100:ℝ) ≤ Ticks.pow16 2)
    (Ticks.pos _).le).trans
  unfold localBound Bend.reach
  rw [←Ticks.add,Ticks.le]
  have := f.enough mi
  have := f.w mi s.offset
  unfold Scene.W Bend.level
  omega

theorem room (mi : i ∈ S.M) (mj : j ∈ S.M) (a : s.coarse i = s.coarse j) :
    4*(s.narrow j).radius ≤ farBound f i := by
  rw [s.top mj]
  apply (mul_le_mul_of_nonneg_right (by norm_num [Ticks.pow16] : (4:ℝ) ≤ Ticks.pow16 1)
    (Ticks.pos _).le).trans
  unfold farBound Bend.reach
  rw [←Ticks.add,Ticks.le]
  have v := s.same mi mj a
  have := s.chart.close mj mi (s.chart.matching mj mi v.symm)
  have := f.w mi s.offset
  have := f.w mj s.offset
  have := f.enough mi
  have := f.enough mj
  unfold Scene.W at v
  unfold Bend.level Model.narrow
  omega

theorem layout (s : Scene f) (u : I ⊆ S.M) :
    Origins.Layout I s.coarse s.narrow Node.radius Node.center f.pos S.d (localBound f) (farBound f) := by
  refine ⟨fun _ _ l => s.net.f.grow (Node.higher l),fun _ _ l => Node.close l,
    ?_,fun _ m => S.positive_d _ (u m),fun _ m => (s.scale (u m)).le,fun _ m => pin s (u m),
    fun _ m _ l => room (u m) (u l)⟩
  intro i m v h
  rw [dist_comm]
  exact s.near (u m) (h.trans (s.contains ..))

end
end Voronoi.Peak
