import Voronoi.Gate.Free

/-!
# Recovering the covered observations
-/

namespace Voronoi.Gate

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem stock (z : Task p h n m) (t : Entrance p (D₁*2) h n) (eq : levels S.n = h)
    (q : Spatial.Packing (R3 × ℝ) 32 D₁) (o : Branches.Walks w w')
    {A : Bool → Finset S.label → s.Cell}
    (sub : I ⊆ S.M) (v : Depot.Stock I f.R w s.coarse s.bottom A h (f.R.width S.M*n) n) :
    I.card ≤ f.R.width S.M*n*Depot.extra n (fine n m) := by
  letI : Nonempty s.Cell := ⟨s.net.leaf 0⟩
  have tree : Branches.Tree s.Cell (D₁*2) := Node.tree q
  have a := t.prices eq f.roles f.measured
  have u := Shelter.launch (s:=s) (t.start s eq o)
  have cover := Shelter.larger s q t.enough
  have large : Depot.Larger I f.R (Shelter.Cover f) s.coarse s.bottom (Guard.band S) n := by
    refine ⟨fun _ a _ b => cover.1 _ (sub a) _ (sub b),?_⟩
    intro L l q law
    obtain ⟨y,H,d,e,g,k⟩ := cover.2 _ (l.trans sub) q
      fun _ m => ⟨sub (law _ m).1,(law _ m).2⟩
    exact ⟨y,H,fun _ m => d _ (sub m),e,g,k⟩
  refine Depot.remove tree o.left (f.roles.valid.sub sub) v S.d
    (fun _ mi _ mj y => y.order (sub mi) (sub mj)) large (a.band.sub sub) ?_
  intro J j b
  have d := j.trans sub
  have l := u.sub d
  obtain ⟨r⟩ := l.fine.get tree o l.size l.low
    ((Double.width J f.R none).trans (f.R.width_sub d))
  refine free z t (s:=s.sub d) eq tree o ?_ (v.sub j) r
  exact fun _ mi _ mj g => b _ mi _ mj
    ((Shelter.cover_sub d).mp g)

end
end Voronoi.Gate
