import Voronoi.Scalar.Window
import Voronoi.Propagation.Key

/-!
# Station inequalities between marked balls
-/

namespace Voronoi.Voyage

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
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

/-- Station shift at the common end, measured on the source line. -/
def shift (f : Model S p) (e : Bool) (i j : Finset S.label) :=
  (site f e i).station (point f e j) - (site f e i).station (point f e i)

def Held (f : Model S p) (e : Bool) (i j : Finset S.label) (ε B : ℝ) (hard : Prop) :=
  ε*shift f e i j ≤ 10^5 * B ∧ (hard → ε*shift f e i j ≤ -(B/3000))

def Paid (s : Scene f) (e : Bool) (i j : Finset S.label) (D : ℝ) :=
  ∃ d, Link s.net f.pos (point f e) i j d ∧ 10^21 * d ≤ D

theorem Paid.mono (a : Paid s e i j D) (l : D ≤ E) : Paid s e i j E := by
  obtain ⟨d,v,u⟩ := a
  exact ⟨d,v,u.trans l⟩

theorem single (mi : i ∈ S.M) (w : Pointer.Test f e mi j K ε hard D)
    (r : allowance f i K + dist (point f e j) (point f e i) ≤ D) :
    Held f e i j ε (allowance f i K) hard := by
  let d : Finset S.label → ℝ := fun _ => D
  obtain ⟨A,L,T,x,t,c,y,q⟩ := w
  have a : |ε * shift f e i j| ≤ dist (point f e j) (point f e i) := by
    have l := position_le (site f e i) (point f e i) y.sign (point f e) j i
    simpa only [Propagation.position,shift,sub_self,mul_zero,sub_zero] using l
  have g : Applies (ball f e mi) (site f (!e) i) (allowance f i K) ε hard
      (point f e j) (d j) := ⟨A,L,T,x,t,c,y,q⟩
  have v := Applies.test (i:=j) (q:=point f e) (d:=d) g
    ((add_le_add le_rfl a).trans r)
  change ε * shift f e i j ≤ threshold hard (allowance f i K) at v
  unfold threshold at v
  split at v
  · exact ⟨by linarith only [v,c.length],fun _ => by linarith only [v,c.length]⟩
  next h => exact ⟨by linarith only [v,c.length],fun z => (h z).elim⟩

end
end Voronoi.Voyage
