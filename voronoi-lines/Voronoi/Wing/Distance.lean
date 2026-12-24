import Voronoi.Aperture.Regular

/-!
# A shared contact gives an origin for the other edge
-/

namespace Voronoi.Wing

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ T K R ρ κ η J : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Ledge Endpoint Departure Pitch Timeline
variable {ι : Type} {M : ℕ} {E V : Finset (ι × ι)} {L : ι → S.label}
variable {r : Fin h → ι × ι → I} {u v w : Fin h} {l a : Fin h → ℝ}
variable {z : Setup f} {A B C D : ι × ι} {G : Fin h → S.label → ℝ}
variable {strong : Bool}
open Aperture
variable {d : Bool}

theorem any (f : Model S p) (e d : Bool) (i : Finset S.label) :
    dist (point f e i) (point f d i) ≤ f.len i := by
  by_cases h : d = e
  · rw [h,dist_self,←chord f e]
    exact dist_nonneg
  have x : d = !e := by cases e <;> cases d <;> simp_all
  exact x.symm ▸ (chord f e i).le

theorem at_origin (x : z.Entry i) (e d : Bool) :
    dist (point f d i) (point f e i) ≤ z.price i := (any f d e i).trans x.good.chord

theorem outside (x : z.Entry i) (y : z.Entry j) (e d : Bool)
    (g : z.Connect d i j) (q : 10^40*z.price i ≤ accuracy*z.far j) (o : Bool) :
    dist (point f o j) (point f e i) ≤ accuracy*z.far j := by
  have r := dist_triangle (point f o j) (point f d j) (point f e i)
  have w := dist_triangle_left (point f d j) (point f e i) (point f d i)
  have l : dist (point f d i) (point f d j) ≤ 10^17*(z.price i+z.size j) := g.distance
  have p : 0 < z.price i := x.good.cost
  linarith only [r,w,l,p,q,any f o d j,at_origin x e d,y.short,y.pos,y.space.tight y.pos]

theorem other (x : z.Entry i) (e d : Bool) (q : 10^40*z.price i ≤ accuracy*z.far j) :
    dist ((Pointer.site f d i).foot (point f e i)) (point f e i) ≤ accuracy*z.far j := by
  refine (Arena.closest _ _ (S.X i)).trans ?_
  change dist (point f d i) (point f e i) ≤ accuracy*z.far j
  have p : 0 < z.price i := x.good.cost
  linarith only [p,q,at_origin x e d]

end
end Voronoi.Wing
