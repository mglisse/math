import Voronoi.Plot.Access

/-!
# The endpoints seen by the first pair tests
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

theorem fit (m : i ∈ S.M) (h : 0 < d) (v : dist X (f.pos i) ≤ d)
    (l : f.last i ≤ Ticks.tick d) (h₀ : Ticks.tick d ≤ f.wide i) :
    (s.cell i (Ticks.tick d)).Near 32 d X := by
  let A := s.cell i (Ticks.tick d)
  have z : A.radius = Ticks.pow16 (Ticks.tick d) := s.band m l h₀
  have l := z.le.trans (Ticks.lower h)
  have b := Ticks.upper d
  rw [Ticks.succ,←z] at b
  have u := s.near m (s.contains i (Ticks.tick d))
  change dist A.center (f.pos i) ≤ 2*A.radius at u
  exact ⟨l,by linarith only [b],by linarith only [v,l,u,dist_triangle_right X A.center (f.pos i)]⟩

theorem any (f : Model S p) (m : i ∈ S.M) (z : x ∈ i) : dist (S.Q i x) (f.pos i) ≤ S.d i :=
  (S.s.mark _ m).spread _ z _ (f.chord m).hit.left

theorem end_dist (f : Model S p) (i : Finset S.label) (e : Bool) :
    dist (S.Q i (f.R.atEnd e i)) (f.pos i) ≤ f.len i := by
  cases e
  · change dist (f.pos i) (f.pos i) ≤ _
    rw [dist_self]
    exact norm_nonneg _
  rw [dist_eq_norm]
  exact le_rfl

theorem short (m : i ∈ S.M) (e : Bool) :
    (s.bottom i).Near 32 (f.len i) (S.Q i (f.R.atEnd e i)) :=
  s.fit m (f.pl m) (end_dist f i e) le_rfl (by change f.last i ≤ _; have := s.order m; omega)

theorem mark (m : i ∈ S.M) (l : x ∈ i) : (s.middle i).Near 32 (S.d i) (S.Q i x) := by
  apply s.fit m (S.positive_d _ m) (any f m l)
  · change f.last i ≤ Model.diam (S:=S) i
    have := s.order m
    omega
  change Model.diam (S:=S) i ≤ _
  have := s.order m
  omega

theorem initial (m : i ∈ S.M) (l : x ∈ i) :
    (s.first i).Near 32 (Leaps.upper S f.root i) (S.Q i x) := by
  have high : S.d i ≤ Leaps.upper S f.root i :=
    le_mul_of_one_le_left (S.positive_d _ m).le (f.one_root m)
  apply s.fit m ((S.positive_d _ m).trans_le high) ((any f m l).trans high)
  · change f.last i ≤ f.start i
    have := s.order m
    omega
  change f.start i ≤ _
  have := s.order m
  omega

theorem lower (m : i ∈ S.M) (e : Bool) :
    (s.fine i).Near 32 (Model.mid (S:=S) i) (S.Q i (f.R.atEnd e i)) := by
  apply s.fit m (div_pos (S.positive_d _ m) (by norm_num)) ((end_dist f i e).trans (f.over_len m))
  · exact (s.order m).1.le
  change Model.lower (S:=S) i ≤ _
  have := s.order m
  omega

end Scene

end
end Voronoi.Plot
