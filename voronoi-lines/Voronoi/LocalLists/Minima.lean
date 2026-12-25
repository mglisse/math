import Voronoi.LocalLists.Sampling

/-!
# Taking extrema over the selected edges and both ends
-/

namespace Voronoi.LocalLists

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

theorem extrema (f : Z → Fin n → Bool → ℝ) (nz : F.Nonempty) :
    ∃ (l r : Fin n → Z) (u v : Fin n → Bool),
      (∀ i, l i ∈ F) ∧ (∀ i, r i ∈ F) ∧
      ∀ e ∈ F, ∀ i o, f e i o ∈ Set.Icc (f (l i) i (u i)) (f (r i) i (v i)) := by
  let B := F ×ˢ (univ : Finset Bool)
  have w : B.Nonempty := nz.product (univ_nonempty (α:=Bool))
  choose x p low using fun i : Fin n => B.exists_min_image (fun z => f z.1 i z.2) w
  choose y q high using fun i : Fin n => B.exists_max_image (fun z => f z.1 i z.2) w
  refine ⟨fun i => (x i).1,fun i => (y i).1,fun i => (x i).2,fun i => (y i).2,
    fun i => (mem_product.mp (p i)).1,fun i => (mem_product.mp (q i)).1,?_⟩
  intro e m i o
  have a : (e,o) ∈ B := mem_product.mpr ⟨m,mem_univ _⟩
  exact ⟨low i _ a,high i _ a⟩

theorem err {K η x y : ℝ} (p : 0 ≤ x) (q : 1 ≤ η*K) (l : 0 ≤ K) (h : K*x ≤ y) :
    x ≤ η*y := by
  have a := mul_le_mul_of_nonneg_left h (pos_of_mul_pos_left (zero_lt_one.trans_le q) l).le
  rw [← mul_assoc] at a
  exact (le_mul_of_one_le_left p q).trans a

end
end Voronoi.LocalLists
