import Voronoi.Transit.Pair
import Voronoi.Powers.Place

/-!
# Combining the two traversals after testing motion first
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
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}
open TwoScales Stations
variable {w : Node f → ℕ} {I : Finset (S.label × S.label)} {D₀ : ℕ}
variable {B₀ : Stations.Data S.label} {g : ℕ → ℕ}
variable {u₀ : ℕ → ℕ}

theorem earlyPlaced (V : Motion χ) (p : Rising.Units P c ε η J 1)
    (G : Paths.Group S c J a t) (b : Carry S t l₀)
    (test : AngleTest (χ:=χ) c n g) (large : 201 ≤ R) (step : 20100 < ε/100000*R)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (size : Early.length V D₀ (words V (Powers.rows V n)) ≤ n₀)
    (treePack : Spatial.Packing (R3 × ℝ) 32 k₀) :
    S.M.card ≤ (support S.M).card * Branches.toll n₀ (levels S.n)
      (Early.cost V (expense V n g) (levels S.n)) (k₀*2) l₀ := by
  obtain ⟨D₁,L₁,u,X₀,f,p₁,q₁,s,h⟩ := b
  obtain ⟨B,h₀⟩ := prepare p G u
  obtain ⟨w,z,walk⟩ := Node.walks f
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have eq : (univ : Finset ↥S.M).image (fun i => i.val) = S.M := by
    ext x
    simp
  have out {w : Node f → ℕ} (o : Branches.Traversal w) :
      Branches.Steps (fun i : ↥S.M => i.val) p₁ q₁ w n₀ (Early.cost V (expense V n g) (levels S.n)) :=
    earlySteps V o s h₀ test large step pack size
  have q := Branches.count (Node.tree treePack) walk (fun i => (s i).low)
    (fun i => S.s.size _ i.property) (by omega) (by have := S.small; omega)
    sm (out walk.left) (out walk.right) h
  rw [eq] at q
  exact q

end
end Voronoi.Powers
