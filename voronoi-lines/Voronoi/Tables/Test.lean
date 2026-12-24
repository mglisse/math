import Voronoi.Tables.Ranges
import Voronoi.Orders.Density

/-!
# The sparse graph test along each branch
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

variable {g : ℕ → ℕ} {Y : R3}

theorem part_iff {ι γ : Type} {A : Finset ι} {f : ι → γ} {i : ι} {v : γ} :
    i ∈ part A f v ↔ i ∈ A ∧ f i = v := mem_filter

theorem test (t₀ : Rungs.Test (χ:=χ) m g) (cap : Travel.Cap S Y)
    (h : Bands S a A n b) (p : Side S a t A n b x y z) (q : Side S a t A n b y x z)
    (w : Reading S a t A n b x y s R) (far : ∀ i ∈ A, Far S b R i) :
    Heavy.Test (read A (point n s R b) (edge x y)) m (Orders.density (g (levels S.n))) := by
  intro F r hit _ order
  choose v a₀ d using fun t e => mem_image.mp (hit t e)
  have mem (t e) := (part_iff.mp (a₀ t e)).1
  have move (t u) (l : t < u) (e j) :
      point n s R b (v t e) < point n s R b (v u j) := by
    rw [(part_iff.mp (a₀ t e)).2,(part_iff.mp (a₀ u j)).2]
    exact order _ _ l e j
  let I := fun t i x₀ y₀ => ∃ e, (v t e).val = i ∧ x (v t e) = x₀ ∧ y (v t e) = y₀
  have board : Rungs.Board S a I := by
    constructor
    · rintro t _ _ _ ⟨e,rfl,rfl,rfl⟩
      exact (p.both _ (mem t e)).hit
    · rintro t u l _ _ _ _ _ ⟨e,rfl,rfl,rfl⟩ ⟨j,rfl,d,rfl⟩
      exact from_branch p w h (mem t e) (mem u j) (far _ (mem t e)) (move _ _ l e j) d
    rintro t u l _ _ _ _ _ ⟨e,rfl,rfl,rfl⟩ ⟨j,rfl,rfl,d⟩
    exact from_branch q w.rev h (mem t e) (mem u j) (far _ (mem t e)) (move _ _ l e j) d
  let G := fun x y => (x,y) ∈ F
  have used (x₀ y₀) (m : G x₀ y₀) (t) : ∃ i, I t i x₀ y₀ := by
    let e : ↥F := ⟨_,m⟩
    exact ⟨_,e,rfl,congrArg Prod.fst (d t e),congrArg Prod.snd (d t e)⟩
  exact Orders.cheap (t₀ _ S a Y G I cap board used) S.rank_size (fun _ m => m)

end
end Voronoi.Tables
