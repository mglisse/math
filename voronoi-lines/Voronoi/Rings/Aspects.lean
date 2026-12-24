import Voronoi.Rings.Places

/-!
# Two near normals force similar logarithmic aspect ratios
-/

namespace Voronoi.Rings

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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}

open Bend

theorem under (f : Model S p) (mi : i ∈ S.M) :
    S.d i ≤ Peak.localBound f i := by
  apply (Ticks.upper (S.d i)).le.trans
  apply Ticks.grow
  have v := f.enough mi
  unfold level Model.diam
  omega

theorem length (a : Beam.Pair f e i j) (v : Within f O i) (w : Within f O j) :
    D₀[j] ≤ D₀[i]+20*f.q i/1000+2 := by
  have h := under f a.mem
  have l : S.d j ≤ 200 * Peak.localBound f i := by
    linarith only [v.1,h,diameter a w]
  have z : 200 * Peak.localBound f i ≤ Ticks.pow16 (D₀[i]+20*f.q i/1000+2) := by
    rw [Ticks.add,mul_comm (200:ℝ)]
    exact (mul_le_mul_of_nonneg_left
      (by norm_num [Ticks.pow16] : (200:ℝ) ≤ Ticks.pow16 2) (Bend.pos f i 20).le)
  exact (Ticks.mono (S.positive_d _ a.later) (l.trans z)).trans_eq (Ticks.exact_level _)

theorem span (a : Beam.Pair f e i j) (v : Wide f O T i) (w : Wide f O T j) :
    D₀[j] ≤ D₀[i]+20*f.q i/1000+4 := by
  have l := Ticks.mono (f.pt a.later) (w.2.1.le.trans v.2.2)
  unfold Peak.farBound reach level at l
  rw [Ticks.exact_level] at l
  have h : D₀[j]+f.q j ≤ Ticks.tick (f.t j) := (f.raised a.later).1
  have := a.symm.width
  have := f.enough a.mem
  omega

namespace Place
variable (b₁ : Place f I O)
include b₁

theorem distance (mi : i ∈ I) (mj : j ∈ I) (a : Beam.Pair f e i j) :
    1000*(D₀[j]-D₀[i]) ≤ 21*f.q i := by
  have := f.enough a.mem
  rcases b₁.position with y|⟨t,y⟩
  · have := length a (y _ mi) (y _ mj)
    omega
  have := span a (y _ mi) (y _ mj)
  omega

theorem aspect (mi : i ∈ I) (mj : j ∈ I) (a : Beam.Pair f e i j) :
    1000*f.q j ≤ 1022*f.q i := by
  have := f.enough a.mem
  have := b₁.distance mi mj a
  have := a.width
  omega

end Place

end
end Voronoi.Rings
