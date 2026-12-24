import Voronoi.Rings.Stage

/-!
# The geometric information remaining at one origin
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

def Within (f : Model S p) (O : R3) (i : Finset S.label) :=
  dist (f.pos i) O ≤ Peak.localBound f i ∧ ¬(Close f O i ∧ Distant S O i)

def Wide (f : Model S p) (O : R3) (T : ℝ) (i : Finset S.label) :=
  dist (f.pos i) O ≤ 2*T ∧ f.t i < T ∧ T ≤ Peak.farBound f i

structure Place (f : Model S p) (I : Finset (Finset S.label)) (O : R3) : Prop where
  mem : I ⊆ S.M
  position : (∀ i ∈ I, Within f O i) ∨ ∃ T, ∀ i ∈ I, Wide f O T i

theorem Place.sub (z : Place f I O) (u : I₁ ⊆ I) : Place f I₁ O := by
  refine ⟨u.trans z.mem,?_⟩
  rcases z.position with a|⟨t,a⟩
  · exact .inl fun _ m => a _ (u m)
  exact .inr ⟨t,fun _ m => a _ (u m)⟩

theorem light (mi : i ∈ S.M) (mk : k ∈ S.M) (a : Beam.Pair f e i k)
    (x : Guard.band S i ≠ Guard.band S k) (v : y ∈ k) :
    S.d k ≤ 20 * (dist (f.pos i) O + S.d i + dist (S.Q k y) O) := by
  have p := S.positive_d _ mi
  rw [←f.roles.triple _ mk] at v
  simp only [Trio.labels,mem_insert,mem_singleton] at v
  rcases v with rfl|rfl|rfl
  · change S.d k ≤ 20 * (dist (f.pos i) O + S.d i + dist (f.pos k) O)
    linarith only [p,a.apart x,dist_triangle_right (f.pos i) (f.pos k) O,S.positive_d _ mk]
  · have g : dist (S.Q k (f.R.y k)) (f.pos k) ≤ f.len k := Scene.end_dist f k true
    linarith only [p,a.apart x,dist_triangle_right (f.pos i) (f.pos k) O,g,
      Dial.short f mk,dist_triangle_left (f.pos k) O (S.Q k (f.R.y k)),
      S.positive_d _ mk]
  rw [←a.right]
  have z := Scene.any f mi a.first.hit.right
  linarith only [p,S.positive_d _ mk,a.away x (Or.inr rfl),z,dist_triangle (S.Q i (f.R.z i)) (f.pos i) O,
    dist_triangle_right (S.Q i (f.R.z i)) (S.Q k (f.R.z i)) O]

/-- A distant position bounds the diameter by motion. Otherwise
one close contact suffices. There is no need to identify the
contact in advance or to compare two midpoints again. -/
theorem diameter (a : Beam.Pair f e i j) (v : Within f O j) :
    S.d j ≤ 100 * (dist (f.pos i) O + S.d i) := by
  have p := S.positive_d _ a.mem
  have r := dist_nonneg (x:=f.pos i) (y:=O)
  by_cases h : Close f O j
  · by_cases s : Guard.band S i = Guard.band S j
    · linarith only [p,r,a.symm.same s.symm]
    have w : ¬ Distant S O j := fun z => v.2 ⟨h,z⟩
    unfold Distant at w
    push Not at w
    obtain ⟨y,u,b⟩ := w
    linarith only [p,r,light (O:=O) a.mem a.later a s u,b]
  unfold Close at h
  linarith only [r,p,h,a.shift.1,dist_triangle_left (f.pos j) O (f.pos i)]

end
end Voronoi.Rings
