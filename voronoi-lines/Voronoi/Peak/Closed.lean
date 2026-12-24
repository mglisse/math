import Voronoi.Peak.Block
import Voronoi.Gain.Repeated

/-!
# The small H case through acquisition of short pairs with bands
-/

namespace Voronoi.Peak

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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}
variable {best : Finset S.label → Finset S.label}

theorem closed (z : Gain.Paid p n₀ n) (eq : levels S.n = n₀)
    (o : Branches.Traversal w) (a : Needle.Prices S f.t f.R n) (u : Shelter.Clean f)
    (v : Sorted f I name) (h : units I f.R.short name ≤ m) (l : 1 ≤ n)
    (b : Maxima f I best) :
    Revisits.Close I f.R s.coarse s.narrow (given s best) (leaf s)
      (Sentry.Seen s) (Guard.band S) (Again f name) name (w ∘ s.far) f.H (scaleAt s) n₀ m n := by
  subst n₀
  obtain ⟨c,d⟩ := z
  refine ⟨local_again ..,Mast.times v u o,h.trans (Nat.le_mul_of_pos_right _ l),?_,
    Fine.transform ((s.localTravel a).2.sub v.sub) o,?_,b.known s,fun _ mi => b.rest v.toNames u mi⟩
  · intro i mi j mj h
    exact congrArg w (s.decode (v.sub mi) (v.sub mj) h)
  intro J j free
  exact ⟨_,_,Nat.le_add_left _ _,d,Gain.repeated c o (v.toNames.subset j) u free⟩

theorem final (v : Names f I name) (u : Shelter.Clean f) (b : Maxima f I best)
    (mi : i ∈ I) (r : Revisits.Comes I (Again f name) i) (x : ¬ Sentry.Seen s i) :
    Bend.Small f i ∧ Extra f i :=
  ⟨v.small _ mi,Band.extra (b.band v mi) s (b.large_return v u mi r x)⟩

end
end Voronoi.Peak
