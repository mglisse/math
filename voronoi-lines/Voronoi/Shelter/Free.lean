import Voronoi.Shelter.Reduce
import Voronoi.Plot.Goal

/-!
# It suffices to work on a family without a covering relation
-/

namespace Voronoi.Shelter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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

def Clean (f : Model S p) := Depot.Free S.M (Cover f)

theorem cover_sub (v : I ⊆ S.M) : Cover (f.sub v) i j ↔ Cover f i j :=
  ⟨fun h => ⟨h.pair,h.band,h.gap,h.near,h.small⟩,fun h => ⟨h.pair,h.band,h.gap,h.near,h.small⟩⟩

theorem clean_sub (u : Clean f) (j : I ⊆ S.M) : Clean (f.sub j) :=
  fun i a k b c => u i (j a) k (j b) ((cover_sub j).mp c)

def Tests (p : Plot.Parameters χ) (F h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Walks w w' → Needle.Prices S f.t f.R n → Clean f →
      ∃ (G : Finset S.label → Prop), Double.After S.M f.R s.wide s.coarse s.fine
        s.bottom s.bottom w w' G (Guard.band S) h F n

theorem sufficient (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : ∀ F, Needle.Uniform (Tests p F) (Agreement.Bound depth₀)) :
    Needle.Uniform (Plot.Tests p) (Agreement.Bound depth₀) := by
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨g,b,v⟩ := ((Ramp.launch p V (D*2) pv pz).and (y (D*2))).and
    (Needle.Uniform.fixed (Agreement.Bound depth₀) (D*2))
  refine ⟨g,b,?_⟩
  intro h n a S f eq s z
  obtain ⟨⟨c,k⟩,l⟩ := v h n a
  obtain ⟨w,w',r⟩ := Node.walks s.net.f
  refine ⟨f.R,s.Cell,ℕ,inferInstance,inferInstance,⟨s.net.leaf 0⟩,inferInstance,
    D*2,s.coarse,s.fine,s.bottom,s.bottom,s.first,w,w',Cover f,Guard.band S,
    Node.tree q,r,f.roles.triple,f.roles.valid,z.band,launch (s:=s) (c s eq r),
    ⟨S.d,fun _ mi _ mj u => u.order mi mj⟩,larger s q l,?_⟩
  intro I j u
  obtain ⟨G,d⟩ := k (s.sub j) eq r (z.sub j)
    (fun i a k b c => u i a k b ((cover_sub j).mp c))
  exact ⟨s.wide,G,d⟩

theorem result (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : ∀ F, Needle.Uniform (Tests p F) (Agreement.Bound depth₀)) :
    Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  Plot.result V pv pz (sufficient V pv pz y)

end
end Voronoi.Shelter
