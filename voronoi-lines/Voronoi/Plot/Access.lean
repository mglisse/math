import Voronoi.Plot.Cells

/-!
# Reading position and time from the coarse cell
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
open SpatialTree
variable {s : Scene f} {j₀ j₁ : ℤ}

namespace Scene
variable (s : Scene f)

theorem scale (m : i ∈ S.M) : S.d i < (s.coarse i).radius := by
  rw [s.basic m]
  exact f.above m s.offset

theorem upper (m : i ∈ S.M) : 10^100*(s.far i).radius < f.t i := by
  rw [s.outer m]
  exact f.time_room m s.offset

theorem travel (m : i ∈ S.M) : S.d i ≤ (s.far i).radius ∧ (s.far i).radius ≤ f.t i := by
  have v := s.scale m
  rw [s.basic m] at v
  refine ⟨?_,(le_mul_of_one_le_left (s.far i).pos.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))).trans (s.upper m).le⟩
  rw [s.outer m]
  exact v.le.trans (Ticks.grow (s.order m).2.2.2.2.1.le)

theorem short_travel (m : i ∈ S.M) :
    S.d i ≤ (s.coarse i).radius ∧ (s.coarse i).radius ≤ f.t i :=
  ⟨(s.scale m).le,(s.net.f.grow (Node.higher (s.chain m).2.2.2.2.2.1)).trans (s.travel m).2⟩

theorem pin (m : i ∈ S.M) (h : f.H i ≤ f.t i) :
    s.coarse i ≤ s.net.leaf (s.ref (f.R.short i)) := by
  have z : dist (s.ref (f.R.short i)) (f.pos i) ≤ Ticks.pow16 (s.W i)/8 := by
    have d : S.d i < Ticks.pow16 (s.W i) := f.above m s.offset
    linarith only [s.close _ m h,d,dist_nonneg (x:=s.ref (f.R.short i)) (y:=f.pos i)]
  have l := s.cells.pad i m z
  exact l.le.trans (s.net.contains _ _)

theorem branch (m : i ∈ S.M) (h : f.H i ≤ f.t i) :
    s.far i ≤ s.net.leaf (s.ref (f.R.short i)) :=
  (s.chain m).2.2.2.2.2.1.trans (s.pin m h)

theorem same (mi : i ∈ S.M) (mj : j ∈ S.M) (e : s.coarse i = s.coarse j) :
    s.W i = s.W j := Ticks.strict.injective
  ((s.basic mi).symm.trans ((congrArg Node.radius e).trans (s.basic mj)))

theorem decode (mi : i ∈ S.M) (mj : j ∈ S.M) (e : s.coarse i = s.coarse j) :
    s.far i = s.far j := by
  have a : s.far i ≤ s.coarse i := (s.chain mi).2.2.2.2.2.1
  have b : s.far j ≤ s.coarse j := (s.chain mj).2.2.2.2.2.1
  have t : s.U i = s.U j := s.chart.decode mi mj (s.same mi mj e)
  rw [e] at a
  exact Node.ancestors a b (s.net.f.strict.injective
    ((s.outer mi).trans ((congrArg _ t).trans (s.outer mj).symm)))

theorem near {A : s.Cell} (m : i ∈ S.M) (a : A ≤ s.leaf i) :
    dist A.center (f.pos i) ≤ 2*A.radius := s.net.above a (s.member m)

theorem within {A : s.Cell} (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : A ≤ s.leaf i) (b : A ≤ s.leaf j) :
    dist (f.pos i) (f.pos j) ≤ 4*A.radius := s.net.inside a (s.member mi) b (s.member mj)

end Scene

end
end Voronoi.Plot
