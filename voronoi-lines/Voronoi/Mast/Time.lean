import Voronoi.Mast.Sorted

/-!
# Pressure orders the larger cells on each group
-/

namespace Voronoi.Mast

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
open Bend (Small reach)
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}

/-- A return within one short group and one radius band. -/
structure Again (f : Model S p) (name : Finset S.label → ℕ) (i j : Finset S.label) :
    Prop extends Band f i j where
  group : name i = name j
  index : Ticks.index (f.q i) < Ticks.index (f.q j)

theorem local_again (f : Model S p) (I : Finset (Finset S.label)) (name) :
    Revisits.Localized I f.R.short (Guard.band S) (Again f name) := by
  intro i _ j _ a
  exact ⟨a.pair,a.radius,fun h => a.index.ne (congrArg (fun l => Ticks.index (f.q l)) h)⟩

def scaleAt (s : Scene f) (i : Finset S.label) := (s.far i).radius

theorem upper (s : Scene f) (mi : i ∈ S.M) (x : Small f i) : f.H i ≤ scaleAt s i :=
  le_trans (le_mul_of_one_le_left (f.ratio mi).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))) (high s mi x)

namespace Names
variable (b : Names f I name)
include b

theorem branch (s : Scene f) {w : s.Cell → ℕ} (o : Branches.Traversal w) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : w (s.far i) < w (s.far j)) :
    scaleAt s j < scaleAt s i := by
  have v := s.branch (b.sub mi) (low (b.sub mi) (b.small i mi))
  rw [a] at v
  by_contra! h
  have r := Node.compare (s.branch (b.sub mj) (low (b.sub mj) (b.small j mj)))
    v (Ramp.height (s:=s) h)
  exact l.not_ge (o.mono r)

theorem turn (s : Scene f) (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (h : name i = name j) (l : Guard.band S i < Guard.band S j) (e : Bool) :
    Turn s e i j := by
  have v : Watch f e i j (S.d i) :=
    ⟨b.sub mi,b.sub mj,common a e,le_rfl,b.near mi mj a h e⟩
  exact v.band s l

theorem jump (s : Scene f) (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (h : name i = name j) (l : Guard.band S i < Guard.band S j) :
    10^12*f.t i ≤ f.H j := by
  have z := (b.turn s mi mj a h l false).amount (common a false)
  apply Offsets.pressure_step (f.pt (b.sub mi)) (S.positive_r _ (b.sub mi))
    (Dial.band f (b.sub mi) (b.sub mj) l)
  have p := (S.positive_r _ (b.sub mj)).le
  linarith only [mul_le_mul_of_nonneg_right z p,
    mul_le_mul_of_nonneg_right (scale (b.sub mi) (b.small _ mi)) p,
    angle (b.sub mi) (b.sub mj) a,mul_pos (S.positive_r _ (b.sub mi)) (f.ratio (b.sub mj))]

theorem later (s : Scene f) (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (h : name i = name j) (l : Guard.band S i < Guard.band S j) :
    scaleAt s i < f.H j := by
  apply lt_of_le_of_lt (s.travel (b.sub mi)).2
  linarith only [b.jump s mi mj a h l,f.pt (b.sub mi)]

end Names

end
end Voronoi.Mast
