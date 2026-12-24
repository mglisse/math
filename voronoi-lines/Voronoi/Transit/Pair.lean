import Voronoi.Transit.Long
import Voronoi.Powers.Select

/-!
# Paths with an observation at an intermediate scale
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {D₁ : Finset S.label → ℝ} {L₁ : Finset S.label → S.label → S.label → ℝ}
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}
open TwoScales Stations
variable {w : Node f → ℕ} {I : Finset (S.label × S.label)} {D₀ : ℕ}
variable {B₀ : Stations.Data S.label} {g : ℕ → ℕ}

theorem earlySteps (V : Motion χ) (o : Branches.Traversal w)
    (s : ∀ i, Scan S D₁ L₁ i.val (p₁ i) (q₁ i))
    (p : Ready S D₁ L₁ c ε η J a t B₀)
    (test : AngleTest (χ:=χ) c n g)
    (large : 201 ≤ R) (step : 20100 < ε/100000*R)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (size : Early.length V D₀ (words V (Powers.rows V n)) ≤ n₀) :
    Branches.Steps (fun i : ↥S.M => i.val) p₁ q₁ w n₀ (Early.cost V (expense V n g) (levels S.n)) := by
  intro I r hit ord
  have entry (j) (e : ↥I) := (s (r j e)).see (x:=e.val.1) (y:=e.val.2)
    (Sample.hit (mem_occurrences.mpr ⟨(r j e).property,hit j e⟩))
  choose base down above data using entry
  let a₀ (j) (e : ↥I) : Early.Visit S f D₁ L₁ (fun _ _ _ => True) e.val.1 e.val.2 := by
    refine ⟨(r j e).val,p₁ (r j e),base j e,down j e,?_,data j e,trivial⟩
    have b := (s (r j e)).first _ (data j e).hit.left
    linarith only [b.1,b.2.1,(p₁ (r j e)).pos]
  refine Early.count V o (by linarith only [large]) pack size ?_ I a₀ ?_
  · intro F O W d u _
    exact graph (π₀:=id) (name:=fun x _ => x) V p test large step u
  intro i j e x y
  exact (o.mono (above i x)).trans_lt (ord i j e x y)

end
end Voronoi.Powers
