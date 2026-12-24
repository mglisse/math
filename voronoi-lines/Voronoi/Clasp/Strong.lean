import Voronoi.Clasp.Way

/-!
# A one-sided estimate with a predetermined strong end
-/

namespace Voronoi.Clasp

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

open Pitch Voyage
variable {hard hard' : Prop}

variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}

theorem strong (d : Batch.Data f I .stable n) (p₁ : Setting f I .stable b ε)
    (mi : i ∈ I) (a : f.R.atEnd e i = f.R.atEnd e x₀.val) (v : Voyage.Pairwise a₁)
    (x : Fixed f i (ang f c i))
    (h : allowance f i (slope f i (ang f c i)) ≤ 10^9*T)
    (w : dist (point f e i) (point f e x₀.val) ≤ 40*T)
    (l : 0 < T) (y : T ≤ S.d x₀.val)
    (u : ∀ ⦃k⦄, Room a₁ e x₀ k → Voyage.Large s (ang f c i) k.val ∧
      100*Kite.angle f e c k.val ≤ ang f c i)
    (r : Room a₁ e x₀ y₀) :
    Held f e i y₀.val (orient ε e) (allowance f i (slope f i (ang f c i)))
      (Force f e b i (slope f i (ang f c i)) (sign f b c i)) := by
  apply Voyage.stable d p₁ mi a v x.low x.top _ _ _ r
  · have g := (u .refl).1
    unfold Voyage.Large at g
    rw [dist_comm]
    linarith only [g,w,h,l,y,s.scale (d.mem x₀.property)]
  · exact fun _ z => ⟨(u z).1,(turn x.good (u z).2).2⟩
  intro t k z
  exact ⟨sign f b c i,(force x.mem).mp t,way x.good (u z).2 p₁.caps
    (d.mem k.property) (a.trans (Room.common z)),by
      linarith only [(turn x.good (u z).2).1,x.pos]⟩

end
end Voronoi.Clasp
