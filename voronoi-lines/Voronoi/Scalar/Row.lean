import Voronoi.Pointer.Room
import Voronoi.Partner.Bound

/-!
# One comparison region for a repeated coarse cell
-/

namespace Voronoi.Scalar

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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

theorem radius (s : Scene f) (mi : i ∈ S.M) : f.t i < (s.narrow i).radius := by
  rw [s.top mi]
  refine (Ticks.upper _).trans_le (Ticks.grow ?_)
  have := f.enough mi
  have := f.raised mi
  unfold Model.narrow Model.diam
  omega

theorem wide (s : Scene f) (mi : i ∈ S.M)
    (l : 4*(s.narrow i).radius ≤ T) (r : T ≤ Peak.farBound f i) :
    Rings.Wide f (s.coarse i).center T i := by
  have u : dist (s.coarse i).center (f.pos i) ≤ 2*(s.coarse i).radius := s.near mi (s.contains i (s.W i))
  have a : (s.coarse i).radius ≤ (s.narrow i).radius :=
    s.net.f.grow (Node.higher ((s.chain mi).2.2.2.2.2.2.1.trans
      (s.chain mi).2.2.2.2.2.1))
  refine ⟨?_,?_,r⟩
  · rw [dist_comm]
    linarith only [u,l,a,(s.narrow i).pos]
  linarith only [radius s mi,l,(s.narrow i).pos]

/-- At a common coarse cell we can use the wide comparison with no grouping cost. -/
theorem region (mi : i ∈ S.M) (mj : j ∈ S.M) (v : s.coarse i = s.coarse j) :
    Rings.Place f {i,j} (s.coarse i).center := by
  refine ⟨by exact insert_subset mi (singleton_subset_iff.mpr mj),.inr ⟨min (Peak.farBound f i) (Peak.farBound f j),?_⟩⟩
  simp only [Finset.forall_mem_insert,mem_singleton,forall_eq]
  constructor
  · exact wide s mi (le_min (Peak.room mi mi (s:=s) rfl) (Peak.room mj mi v.symm))
      (min_le_left ..)
  rw [v]
  exact wide s mj (le_min (Peak.room mi mj v) (Peak.room mj mj (s:=s) rfl))
    (min_le_right ..)

end
end Voronoi.Scalar
