import Voronoi.Shelter.Passage

/-!
# The bounded list of cells read from the covering mark
-/

namespace Voronoi.Shelter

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
open Dial

def options (s : Scene f) (j : Finset S.label) :=
  Finset.univ.filter fun A : s.Cell =>
    A.height = (s.middle j).height ∧ dist A (s.middle j) ≤ 32*(s.middle j).radius

theorem size (s : Scene f) (q : Spatial.Packing (R3 × ℝ) 32 D₁) (j : Finset S.label) :
    (options s j).card ≤ D₁*2 := by
  have z : Anchors.Separate (options s j) (s.middle j).radius := by
    intro A m B b ne
    exact Node.apart (mem_filter.mp m).2.1.ge (mem_filter.mp b).2.1.ge ne
  exact z.local_count (Node.packing q) (s.middle j).pos (s.middle j) Subset.rfl
    (fun _ m => (mem_filter.mp m).2.2)

theorem found (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (h : 2*dist (f.pos i) (f.pos j) ≤ S.d j) :
    s.cell i D₀[j] ∈ options s j := by
  let A := s.cell i D₀[j]
  let B := s.middle j
  have v : A.radius = B.radius := rfl
  have b : S.d j < 16*B.radius := by
    have z := Ticks.upper (S.d j)
    rw [Ticks.succ] at z
    rwa [show B = s.middle j from rfl,s.mid mj]
  have z : dist A.center (f.pos i) ≤ 2*A.radius := s.near mi (s.contains ..)
  have w : dist B.center (f.pos j) ≤ 2*B.radius := s.near mj (s.contains ..)
  refine mem_filter.mpr ⟨mem_univ _,rfl,?_⟩
  change dist A B ≤ 32*B.radius
  rw [Node.dist_nodes,v,sub_self,abs_zero]
  refine max_le ?_ (mul_nonneg (by norm_num) B.pos.le)
  linarith only [z,w,b,h,v,B.pos,dist_triangle A.center (f.pos i) B.center,
    dist_triangle_right (f.pos i) B.center (f.pos j)]

end
end Voronoi.Shelter
