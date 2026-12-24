import Voronoi.Dial.Signs

/-!
# What the bottom endpoint controls in a common branch
-/

namespace Voronoi.Dial

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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

theorem difference (f : Model S p) (e : Bool) (i : Finset S.label) :
    dist (point f e i) (f.pos i) ≤ f.len i := Scene.end_dist f i e

theorem movement (f : Model S p) (e : Bool) (i j : Finset S.label) :
    dist (point f e i) (point f e j) ≤ f.len i + dist (f.pos i) (f.pos j) + f.len j := by
  linarith only [difference f e i,difference f e j,
    dist_triangle (point f e i) (f.pos i) (point f e j),
    dist_triangle_right (f.pos i) (point f e j) (f.pos j)]

theorem above (s : Scene f) (mi : i ∈ S.M) {Z : s.Cell} (h : Z ≤ s.bottom i) :
    f.len i ≤ 16*Z.radius := by
  have v := (s.short mi false).2.1
  have z : (s.bottom i).radius ≤ Z.radius := s.net.f.grow (Node.higher h)
  linarith only [v,z]

theorem inside (s : Scene f) (mi : i ∈ S.M) {Z : s.Cell} (h : Z ≤ s.bottom i) (e : Bool) :
    dist Z.center (point f e i) ≤ 18*Z.radius := by
  have a := s.near mi (h.trans (s.chain mi).1)
  linarith only [a,difference f e i,above s mi h,
    dist_triangle_right Z.center (point f e i) (f.pos i)]

theorem short (f : Model S p) (m : i ∈ S.M) : 10^10*f.len i ≤ S.d i := by
  have h : (10:ℝ)^10 ≤ 10^220 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact ((mul_le_mul_of_nonneg_right h (f.pl m).le).trans (f.tiny m).le).trans
    ((f.over_height m).trans (Climb.below m))

theorem coarse (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (h : s.coarse i ≤ s.bottom j) (e : Bool) :
    dist (point f e j) (point f e i) ≤ 21*(s.coarse i).radius := by
  have v := s.within mj mi (h.trans (s.chain mj).1) (s.contains ..)
  linarith only [v,above s mj h,movement f e j i,short f mi,s.scale mi,f.pl mi]

theorem watch (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.atEnd e i = f.R.atEnd e j)
    (h : s.coarse i ≤ s.bottom j) :
    Watch f e i j (1000*(s.coarse i).radius) :=
  ⟨mi,mj,a,by linarith only [s.scale mi,(s.coarse i).pos],
    by linarith only [coarse s mi mj h e,(s.coarse i).pos]⟩

theorem branch (s : Scene f) (m : i ∈ S.M) : s.coarse i ≤ s.bottom i :=
  (s.chain m).2.2.2.2.1.trans ((s.chain m).2.2.2.1.trans ((Climb.high s).low _ m))

theorem watch_same (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.atEnd e i = f.R.atEnd e j)
    (h : s.coarse i = s.coarse j) :
    Watch f e i j (1000*(s.coarse i).radius) := watch mi mj a (h.le.trans (branch s mj))

theorem watch_above (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (l : s.coarse j < s.coarse i) (h : s.coarse i ≤ s.bottom j) :
    Watch f e j i (S.d j) := by
  have v := Ramp.descend mj mi a.symm l (h.trans (s.chain mj).1)
  have z := (Ramp.scale_gap f mi mj s.offset v).2.1
  have g : (s.coarse i).radius ≤ (s.fine j).radius := by
    rw [s.basic mi,s.lo mj]
    exact Ticks.grow z.le
  refine ⟨mj,mi,(congrArg Prod.fst a).symm,le_rfl,?_⟩
  rw [dist_comm]
  linarith only [coarse s mi mj h e,g,(s.low mj).1,(s.fine j).pos]

end
end Voronoi.Dial
