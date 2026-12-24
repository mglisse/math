import Voronoi.Transit.Short
import Voronoi.Leaps.LongPaths

/-!
# Testing motion first on long edges
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
variable {b : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}
variable {M₀ : ℕ}
open SpatialTree
variable {X₀ : Finset R3} {b₁ : SpatialTree.Levels X₀} {D₁ : ℕ}
variable {ι : Type} {h m₀ : ι → Finset S.label} {p q : ι → Node b₁} {v₀ : Node b₁ → ℕ}

theorem earlyLongSteps (V : Motion χ) (t₀ : LongTrails S a b m h m₀ p q)
    (board : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (hm : 1 ≤ m) (test : Stations.AngleTest (χ:=χ) c M₀ π)
    (large : 10^30 ≤ R) (step : 20100 < ε/100000*R) (ord : Branches.Traversal v₀)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D₁)
    (sz : Early.length V D₁ (longSize V M₀ m) ≤ n₀) :
    Branches.Steps h p q v₀ n₀ (Early.cost V (longCost V M₀ m π) (levels S.n)) := by
  intro I r hit gap
  let a₀ (j) (e : ↥I) : Early.Visit S b₁ (upper S b) (fun i _ _ => S.d i) (Long S a b m) e.val.1 e.val.2 := by
    have entry := t₀.good _ _ (hit j e)
    have z := entry.hit
    have b := t₀.first _ _ (hit j e)
    refine ⟨m₀ (r j e),p (r j e),q (r j e),t₀.low _,?_,⟨z,Aspect.span z.mem z.left z.right,
      t₀.last _ _ (hit j e)⟩,entry⟩
    linarith only [b.1,b.2.1,(p (r j e)).pos]
  refine Early.count V ord (by linarith only [large]) pack sz ?_ I a₀ gap
  intro F O W d u v
  exact longGraph board test hm large step V u v

end
end Voronoi.Leaps
