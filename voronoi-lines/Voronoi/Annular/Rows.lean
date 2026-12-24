import Voronoi.Annular.Graph

/-!
# Selecting the rows while retaining the identity of every observed pair
-/

namespace Voronoi.Annular

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}
variable {c ε η R J : ℝ} {M q₀ l₀ n₀ D₀ : ℕ} {e : Bool} {π : ℕ → ℕ}
variable {F G : S.label → S.label → Prop} {W₀ : Chords.Table S n₀}
variable {B₀ : Stations.Data S.label} {I : Finset (S.label × S.label)}
variable {q : ↥S.M → Node f} {U₀ : Finset S.label} {P₀ : Angles χ}

open TwoScales
variable (d : Column S a t A n b r x y z u g o o')
    (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (test : Stations.AngleTest (χ:=χ) c M π) (large : 201 ≤ R)
    (step : 20100 < ε/100000*R)
include d p test large step

theorem rows (V : Motion χ) (o₀ : Branches.Traversal w)
    (plot₀ : Plot S B x y q) (sub : B ⊆ A)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D₀)
    (sz : Anchors.amount 0 D₀ (size V M+1) ≤ n₀) :
    Guides.Test B x y (w ∘ q) n₀ (cost V M π (levels S.n)) := by
  intro I a₀ used edge₀ ord
  rcases I.eq_empty_or_nonempty with h|h
  · intro p; simp [h]
  letI : Nonempty ↥I := Finset.nonempty_coe_sort.mpr h
  have large₀ : 1 ≤ R := by linarith only [large]
  obtain ⟨O,δ,b₀,read⟩ := Node.rings o₀ (a:=fun r e => q (a₀ r e)) ord
    (ratio_big (by norm_num : (1:ℝ) ≤ 32) large₀) pack sz
  let F := fun x y => (x,y) ∈ I
  have pick (x y) (m : F x y) : ∃ e : I, e.val = (x,y) := ⟨⟨_,m⟩,rfl⟩
  choose! k eq using pick
  let W₀ : Chords.Table S (size V M) := fun r x y => (a₀ (b₀ r) (k x y)).val
  have data {e e' : S.label} (l : F e e') (r) :
      x (a₀ (b₀ r) (k e e')) = e ∧ y (a₀ (b₀ r) (k e e')) = e' :=
    Prod.mk.inj ((edge₀ (b₀ r) (k e e')).trans (eq e e' l))
  have listed : ListedRows A x y F W₀ := fun _ _ h t =>
    ⟨_,sub (used _ _),rfl,data h t⟩
  have table : Table S O F (length S) W₀ 32 R δ := by
    refine ⟨by norm_num,large₀,?_⟩
    intro e e' l t
    have d₁ := plot₀ _ (used (b₀ t) (k e e'))
    unfold Markers.span at d₁
    rw [(data l t).1,(data l t).2] at d₁
    exact ⟨d₁.hit,d₁.chord,fun z m => read t (k e e') (by norm_num) _ (d₁.near z m)⟩
  exact graph d p test large step V table listed I fun _ h => ⟨h,rfl,rfl⟩

end
end Voronoi.Annular
