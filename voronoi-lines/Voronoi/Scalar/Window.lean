import Voronoi.Scalar.End
import Voronoi.Tape.Record

/-!
# Reduction at small readings to a single geometric test
-/

namespace Voronoi.Scalar

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

def rows {β : Type} (s : Scene f) (I : Finset (Finset S.label))
    (zone : Zone) (b : Frame R3) (q : Finset S.label → β) :=
  Tape.plan s I q (fun _ _ => ()) (Tape.rank I (stamp f zone b)) true

variable {β₁ : Type} {q : Finset S.label → β₁}

theorem long : (rows s I zone b q).name (some e) i = (rows s I zone b q).name (some e) j ↔
    f.R.long e i = f.R.long e j ∧ s.coarse i = s.coarse j := by
  simp only [rows,Tape.plan,Tape.put_long,and_true]

theorem short : (rows s I zone b q).name none i = (rows s I zone b q).name none j ↔
    f.R.short i = f.R.short j ∧ q i = q j := by
  simp only [rows,Tape.plan,Tape.put_short]

theorem ordered (mi : i ∈ I) (mj : j ∈ I) :
    (rows s I zone b q).time i ≤ (rows s I zone b q).time j ↔
    stamp f zone b i ≤ stamp f zone b j :=
  Tape.rank_le (time:=stamp f zone b) mi mj

namespace Clock
variable (c : Clock s I .low b ε K₀ n)
include c

theorem overlap : (rows s I .low b (Guard.band S)).Overlap := by
  intro e i mi j mj k mk r a w y
  obtain ⟨l,v⟩ := long.mp r
  exact c.low_overlap mi mj mk l v (Scalar.short.mp a).1
    ((ordered mi mj).mp w) ((ordered mj mk).mp y)

theorem second {b₁ C₁ : ℕ}
    (t : ∀ e, (rows s I .low b (Guard.band S)).Test (some e) b₁ C₁) :
    Tape.Second s I K₀ b₁ C₁ :=
  ⟨_,rows s I .low b (Guard.band S),Tape.paid (c.known rfl) (Tape.no_cost c.long),
    fun _ _ _ _ x => (Scalar.short.mp x).2,.inl ⟨rfl,c.overlap⟩,t⟩

end Clock

end
end Voronoi.Scalar
