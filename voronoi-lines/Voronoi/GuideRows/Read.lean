import Voronoi.PressureJump.Test
import Voronoi.CellEvents.Count

/-!
# Realizing each occurrence of a short pair by its cell alone
-/

namespace Voronoi.GuideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies Tier
open scoped Classical
noncomputable section

variable {d : ℕ}
variable {S : Sample R3 (some d)} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {q : ↥S.M → Node f} {o₁ o₂ : Bool} {K₀ D₀ D₁ n₀ J M : ℕ}
variable {c ε η R H G δ : ℝ} {B₀ : Stations.Data S.label}

theorem realize (p : Plot S B x y q) (sub : B ⊆ A) (w : Node f → ℕ) :
    ∀ e, ∀ i ∈ reads B x y (w ∘ q) e, ∃ U, w U = i ∧
      TopRows.Record S (fun _ => 0) (PressureJump.assignedLength A x y) 32 e U U := by
  intro e i h
  obtain ⟨j,m,rfl,rfl⟩ := mem_reads.mp h
  refine ⟨q j,rfl,j.val,?_,?_⟩
  · change TwoScales.Entry S j.val (x j) (y j) 32
      (PressureJump.assignedLength A x y j.val (x j) (y j)) (q j)
    rw [PressureJump.at_mark (sub m)]
    exact p _ m
  exact mul_nonneg (by norm_num) (q j).pos.le

theorem support (B : Finset ↥S.M) (x y : ↥S.M → S.label) (time : ↥S.M → ℕ) :
    ∀ e, (reads B x y time e).Nonempty → e ∈ B.image (edge x y) := by
  rintro e ⟨i,m⟩
  obtain ⟨j,v,rfl,_⟩ := mem_reads.mp m
  exact mem_image_of_mem _ v

end
end Voronoi.GuideRows
