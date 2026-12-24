import Voronoi.Kite.Screen

/-!
# One last station comparison on an ordered triple of steps
-/

namespace Voronoi.Kite

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline

def Shift (s : Scene f) (e : Bool) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (r₀ : Fin h → ι × ι → I) :=
  ∀ u v w : Fin h, u < v → v < w → ∀ a ∈ E₀, ∀ c ∈ E₀, a.1 = c.1 →
    Rim.size s (r₀ u c).val < Rim.size s (r₀ v a).val →
    -(Pointer.sense (Rim.sign f e (r₀ v a).val)*Rim.station S (L₁ a.1) (r₀ v a).val (r₀ u c).val)
      ≤ S.d (r₀ v a).val/1000+100*Rim.size s (r₀ u c).val

theorem Shift.sub (t : Shift s e E₀ L₁ r₀) (k : V₀ ⊆ E₀) (v : Fin m ↪o Fin h) :
    Shift s e V₀ L₁ (r₀ ∘ v) :=
  fun _ _ _ l r _ p _ q => t _ _ _ (v.strictMono l) (v.strictMono r) _ (k p) _ (k q)

def length (χ : Option ℕ) := 2*Vista.length χ+1

def cost (χ : Option ℕ) (M h : ℕ) := Vane.cost (Vista.cost M (Vista.length χ+1)) h

namespace Screen
variable (j' : Screen s I e E₀ L₁ name M r₀ c τ)
include j'

theorem finish [Fintype ι] (g₀ : Frame R3)
    (r : Vane.Ready E₀ g₀ l₁ l₂ (left S L₁) (right S L₁) (poles f e r₀) (angles f e c r₀))
    (y : Shift s e E₀ L₁ r₀) (z : Vista.length χ ≤ h) :
    Cheap E₀ (Vista.cost M h) := by
  apply Vista.bound (s:=s) (e:=e) (b:=g₀) (a₁:=l₁) (a₂:=l₂)
    (L:=L₁) (name:=name) (r:=fun u a => (r₀ u a).val) (d₀:=angles f e c r₀) _ z
  exact ⟨r.windows,j'.entry g₀ r,j'.cell,j'.label,j'.price,
    fun u v _ p _ q => j'.close u v p q,y⟩

end Screen

end
end Voronoi.Kite
