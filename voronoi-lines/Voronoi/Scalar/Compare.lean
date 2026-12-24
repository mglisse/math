import Voronoi.Scalar.Scale

/-!
# The band and width are fixed to bounded accuracy on a close long row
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

def Similar (f : Model S p) (zone : Zone) (i j : Finset S.label) :=
  Guard.band S i = Guard.band S j ∧
  Ticks.tick (width f zone j) ≤ Ticks.tick (width f zone i) + 12

theorem close (d : Batch.Data f I zone n) (h : zone ≠ .stable)
    (a : Partner.Aligned f I) (mi : i ∈ I) (mj : j ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (u : delta f e i j ≤ 10^50 * max (width f zone i) (width f zone j)) :
    Similar f zone i j := by
  have t := region (d.mem mi) (d.mem mj) v
  have m : i ∈ ({i,j} : Finset _) := by simp
  have l : j ∈ ({i,j} : Finset _) := by simp
  have g : ({i,j} : Finset _) ⊆ I := insert_subset mi (singleton_subset_iff.mpr mj)
  have w : Rings.Near f (mode zone) e (10^50) i j :=
    ⟨d.mem mi,d.mem mj,r,cap p,by rwa [eq_error f h,eq_error f h] at u⟩
  have z : Guard.band S i = Guard.band S j := by
    cases zone
    · exact le_antisymm (w.symm.extra t l m (d.here _ mj).2) (w.extra t m l (d.here _ mi).2)
    · exact Partner.band w t m l (fun _ x => (d.here _ (g x)).1)
        (fun _ x _ y => a _ (g x) _ (g y))
    contradiction
  refine ⟨z,?_⟩
  rw [eq_error f h,eq_error f h]
  exact Rings.similar w.calm z _

theorem arc (mi : i ∈ S.M) (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j)
    (x : Stations.Caps S b) :
    99 * delta f e i j ≤ 100 * |step f e b i j| := by
  have r := Steering.measure (Pointer.cap f mi e x) (later_cap mj h x)
  rw [later_turn,later_pole] at r
  exact r

end
end Voronoi.Scalar
