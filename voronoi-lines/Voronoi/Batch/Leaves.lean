import Voronoi.Batch.Cut

/-!
# The three ranges of the short chord
-/

namespace Voronoi.Batch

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

inductive Zone
  | low
  | middle
  | stable
  deriving DecidableEq, Fintype

/-- Cutoffs for H/t and the transverse width test. -/
def cutoff : ℝ := 10^80
def margin : ℝ := 10^200

def Uses (f : Model S p) (o : Zone) (i : Finset S.label) :=
  match o with
  | .low => Bend.Small f i ∧ Peak.Extra f i
  | .middle => Bend.Big f i ∧ f.H i ≤ cutoff*f.t i
  | .stable => cutoff*f.t i ≤ f.H i

structure Data (f : Model S p) (I : Finset (Finset S.label)) (o : Zone) (n : ℕ) : Prop where
  mem : I ⊆ S.M
  clean : Shelter.Clean f
  band : f.R.Local I (Guard.band S) n
  thin : ∀ i ∈ I, Thin f margin i
  here : ∀ i ∈ I, Uses f o i

def File (s : Scene f) (I : Finset (Finset S.label)) (K₀ : ℕ) :=
  ∃ q : Finset S.label → s.Cell,
    (∀ i ∈ I, s.fine i ≤ q i ∧ q i ≤ s.bottom i) ∧ units I f.R.short q ≤ K₀

structure Listed (s : Scene f) (I : Finset (Finset S.label)) (o : Zone) (K₀ n : ℕ)
    : Prop extends Data f I o n where
  long : ∀ c, units I (f.R.long c) s.coarse ≤ K₀
  known : o = .low → units I f.R.short (Guard.band S) ≤ K₀
  file : o ≠ .low → File s I K₀

variable {zone : Zone}

theorem Data.sub (d : Data f I zone n) (j : J₁ ⊆ I) : Data f J₁ zone n :=
  ⟨j.trans d.mem,d.clean,d.band.sub j,fun _ m => d.thin _ (j m),fun _ m => d.here _ (j m)⟩

theorem File.sub (a : File s I K₀) (j : J₁ ⊆ I) : File s J₁ K₀ := by
  obtain ⟨q,h,b⟩ := a
  exact ⟨q,fun _ m => h _ (j m),(units_sub j _ _).trans b⟩

theorem Listed.sub (d : Listed s I zone K₀ n) (j : J₁ ⊆ I) :
    Listed s J₁ zone K₀ n :=
  ⟨d.toData.sub j,fun c => (units_sub j _ _).trans (d.long c),
    fun l => (units_sub j _ _).trans (d.known l),fun l => (d.file l).sub j⟩

end
end Voronoi.Batch
