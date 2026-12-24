import Voronoi.Guides.Spaced

/-!
# Events on one side of all short pairs
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {p q : ↥S.M → Node f} {T : Finset ℕ} {a₁ a₂ : ℕ} {c : ℝ} {Y : R3}

def Separates (B : Finset ↥S.M) (x y : ↥S.M → S.label)
    (time : ↥S.M → ℕ) (events : S.label → Finset ℕ) :=
  ∀ i ∈ B, ∀ k ∈ B, edge x y k = edge x y i → i ≠ k →
    divides (events (x i)) (time i) (time k)

def bill (D : ℕ) := (Markers.fee*3+1)*(D*4)

variable (d : Column S a t A n b r x y z u g o o') (loc : Placed S t A s)
    (plot₀ : Plot S B x y q) (sub : B ⊆ A) (gap : Spaced S t B r x y)
    (o₀ : Branches.Traversal w)
include d loc plot₀ sub gap o₀

theorem charge (pack : Spatial.Packing (R3 × ℝ) 1600 D)
    (budget : (B.image (record x y s)).card ≤ m)
    (v₀ : Signals S t B r x y (m*Markers.fee*3))
    (h₀ : ∀ i ∈ B, w (q i) ∈ T) :
    ∃ events, Timeline.Valid events T ∧ Timeline.weight events ≤ m*bill D ∧
      Separates B x y (w ∘ q) events := by
  obtain ⟨V,l,v₁⟩ := v₀
  let R := B.image (record x y s)
  let near := localGuide S w T x y
  let far (j : (S.label × S.label) × Node f) := farGuide w T j.2
  let a₀ := pay V x near
  let b₀ := pay R (fun j => j.1.1) far
  have p₀ : Timeline.Valid a₀ T := valid x (fun _ => Guides.subset ..)
  have p₁ : Timeline.Valid b₀ T := valid _ (fun _ => Guides.subset ..)
  have p₂ : Timeline.weight a₀ ≤ V.card*(D*4) := cost _ (fun _ => bound pack ..)
  have p₃ : Timeline.weight b₀ ≤ R.card*(D*4) := cost _ (fun _ => bound pack ..)
  obtain ⟨valid₀,size⟩ := join p₀ p₁ p₂ p₃
  refine ⟨_,valid₀,size.trans ?_,?_⟩
  · rw [← add_mul]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add l budget)).trans_eq ?_
    unfold bill
    ring
  have middle (i) (hi : i ∈ B) (k) (hk : k ∈ B) (h : Link S t x y i k)
      (g : r i < r k) : divides (a₀ (x i) ∪ b₀ (x i)) (w (q i)) (w (q k)) := by
    obtain ⟨j,hj,e⟩ := v₁ i hi k hk h g
    have pay₁ : near j ⊆ a₀ (x i) := by rw [← e.1]; exact pay_sub (atTime:=near) (name:=x) hj
    exact (divides_near d plot₀ sub hi hk h g o₀ (h₀ i hi) e).sub
      (pay₁.trans subset_union_left)
  have outside (i) (hi : i ∈ B) (k) (hk : k ∈ B)
      (e : edge x y k = edge x y i) (h : t i.val ≤ t k.val) (v : ¬ Link S t x y i k) :
      divides (a₀ (x i) ∪ b₀ (x i)) (w (q i)) (w (q k)) := by
    have mem : record x y s i ∈ R := mem_image_of_mem (record x y s) hi
    have f₁ := pay_sub (name:=fun j : (S.label × S.label) × Node f => j.1.1)
      (atTime:=far) (i:=record x y s i) (V:=R) mem
    change farGuide w T (s i) ⊆ b₀ (x i) at f₁
    exact (divides_far d loc plot₀ sub hi hk e h v o₀ (h₀ i hi)).sub
      (f₁.trans subset_union_right)
  intro i hi k hk e ne
  have eq : x k = x i := congrArg Prod.fst e
  by_cases v : Link S t x y i k
  · rcases lt_or_gt_of_ne (show r i ≠ r k from fun f => ne (gap i hi k hk v f)) with g|g
    · exact middle i hi k hk v g
    have u₀ := (middle k hk i hi v.symm g).flip
    rw [eq] at u₀
    exact u₀
  rcases le_total (t i.val) (t k.val) with f|f
  · exact outside i hi k hk e f v
  have u₀ := (outside k hk i hi e.symm f (fun w => v w.symm)).flip
  rw [eq] at u₀
  exact u₀

end
end Voronoi.Guides
