import Voronoi.JointRows.Trial
import Voronoi.GraphCopies.Transfer

/-!
# Transferring local tests along the graph of vertex copies
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open LocalGrid GraphCopies StarTriples
variable {Z δ : Type} [Fintype Z] {V : Bool → Z → δ} {e : Z → Name γ ι}
variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)} {A : γ × γ → Finset ι} {p : γ → ι → ℝ}

theorem thin [Fintype γ] (a : Cheap U C) : Compression.ThinAt OffsetOrder.ends U C := by
  let S := U.image Prod.fst ∪ U.image Prod.snd
  have x := Recursive.unweighted a S
  have t : U.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S) = U :=
    filter_true_of_mem fun z m =>
      ⟨mem_union_left _ (mem_image_of_mem _ m),mem_union_right _ (mem_image_of_mem _ m)⟩
  rw [t] at x
  exact x.trans (Nat.mul_le_mul_left _ (card_union_le _ _))

theorem bounded [LinearOrder ι] (c : CopiesAt e V L) : Bounded V e univ (Fintype.card Z) :=
  ⟨fun a x y _ _ h => c.tags a x y h,fun _ _ _ => card_le_univ _⟩

theorem simple [LinearOrder ι] (c : CopiesAt e V L) : Simple V e univ :=
  fun a x _ y _ => c.unique a x y

theorem vertex_side (V : Bool → Z → δ) (a : Bool) (z : Z) :
    side a (edge V univ z) = vertex V univ a z := by cases a <;> rfl

theorem shared {a : Bool} {z y : Z} (h : side a (edge V univ z) = side a (edge V univ y)) :
    V a z = V a y := by
  rw [vertex_side,vertex_side] at h
  exact (vertex_eq (mem_univ _) (mem_univ _)).mp h

theorem tag [LinearOrder ι] (c : CopiesAt e V L) (a : Bool) (z : Z) :
    label e (side a (edge V univ z)) = side a (e z) := by
  rw [vertex_side]
  exact vertex_label (bounded c) (mem_univ _) a

end
end Voronoi.JointRows
