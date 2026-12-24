import Voronoi.Pupil.Neighbors
import Voronoi.Tape.Record

/-!
# The long and short links of the angular order
-/

namespace Voronoi.Pupil

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}

def plan (s : Scene f) (I : Finset (Finset S.label))
    (r : Finset S.label → β₁) (a : Bool → Finset S.label → Tag g) :=
  Tape.plan s I r a (time I f) false

theorem short : (plan s I r a).name none i = (plan s I r a).name none j ↔
    f.R.short i = f.R.short j ∧ r i = r j := Tape.put_short (a:=a)

theorem long : (plan s I r a).name (some e) i = (plan s I r a).name (some e) j ↔
    f.R.long e i = f.R.long e j ∧ s.coarse i = s.coarse j ∧ a e i = a e j := Tape.put_long (q:=r)

def Long (s : Scene f) (I : Finset (Finset S.label)) (g : Canopy.Net R3)
    (a : Bool → Finset S.label → Tag g) (L₀ : ℕ) :=
  ∀ e, Chains f I g (Condense.long s e) (a e) L₀

theorem Long.chain (c : Long s I g a L₀) (mi : i ∈ I) (mj : j ∈ I)
    (z : (plan s I r a).name (some e) i = (plan s I r a).name (some e) j) :
    ∃ U : g.Cell, cube g f i ≤ U ∧ cube g f j ≤ U := by
  obtain ⟨s,w,t⟩ := long.mp z
  exact (c e).join mi mj (Prod.ext s w) t

theorem Long.linked (c : Long s I g a L₀) (v : Along f I g r) (e : Bool) :
    Linked f g ((plan s I r a).board.near e) := by
  rintro i j (x|x)
  · obtain ⟨y,z⟩ := (short (s:=s) (I:=I) (r:=r) (a:=a) (i:=i.val) (j:=j.val)).mp x
    exact v i.property j.property y z
  exact c.chain (e:=e) (r:=r) i.property j.property x

theorem Long.far (c : Long s I g a L₀) (r : Finset S.label → β₁) :
    Linked f g (plan s I r a).board.far := by
  rintro i j (x|⟨e,x⟩)
  · exact Bool.false_ne_true x |>.elim
  exact c.chain (e:=e) (r:=r) i.property j.property x

theorem Long.paid (c : Long s I g a L₀)
    (p : units I f.R.short r ≤ K₀) (h : 2*L₀ ≤ K₀) :
    (plan s I r a).Small K₀ :=
  Tape.paid p fun e => (Chains.bill (z:=f.R.long e) (y:=s.coarse) (c e)).trans h

end
end Voronoi.Pupil
