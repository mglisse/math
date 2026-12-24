import Voronoi.Plot.Apart

/-!
# Reduction to a common family of spatial paths
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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

def Tests (p : Parameters χ) (h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p}, levels S.n = h → Scene f →
    Needle.Prices S f.t f.R n → Double.Class h n S.M

theorem plan (v : Needle.Uniform (Tests p) (Agreement.Bound depth₀)) :
    Needle.Uniform (Needle.Plan (χ:=χ) p.c p.J p.cut (10^40) 101) (Agreement.Bound depth₀) := by
  obtain ⟨b,h⟩ := available
  obtain ⟨u,s,g⟩ := v.and (Needle.Uniform.fixed (Agreement.Bound depth₀) b)
  refine ⟨u,s,?_⟩
  intro l N a S y t R e d z
  let f : Model S p := ⟨y,t,R,d⟩
  obtain ⟨q,r⟩ := g l N a
  apply ((h f).mono r).map
  rintro I j _ ⟨_,⟨w⟩⟩
  exact q (S:=S.within I j) (f:=f.sub j) e w (z.sub j)

theorem result (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (v : Needle.Uniform (Tests p) (Agreement.Bound depth₀)) : Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  Needle.result V (pv _) (Recursive.earlier pz) p.units (Ticks.pos p.depth) (by norm_num) (by decide) (plan v)

theorem Scene.localTravel (s : Scene f) (z : Needle.Prices S f.t f.R n) :
    f.R.Local S.M s.coarse n ∧ f.R.Local S.M s.far n := by
  constructor
  · exact z.localAt s.coarse Node.radius fun i m =>
      ⟨by linarith only [(s.short_travel m).1,(s.coarse i).pos],(s.short_travel m).2⟩
  exact z.localAt s.far Node.radius fun i m =>
    ⟨by linarith only [(s.travel m).1,(s.far i).pos],(s.travel m).2⟩

end
end Voronoi.Plot
