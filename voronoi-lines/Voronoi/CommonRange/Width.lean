import Voronoi.CommonRange.Sets

/-!
# A direct statement with no auxiliary width function
-/

namespace Voronoi.CommonRange

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}
variable {a t : Finset S.label → ℝ}

/-- Only upper bounds on distances of a contact to another recorded line
are needed in the hypothesis. There is one witness per set. -/
theorem contacts (K : ℝ) (p : 0 < K) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ H : ℝ, 0 < H → ∀ M : Finset (Finset α),
      (∀ i ∈ M, i.card = k+2 ∧ ∃ X, Exact A i X ∧
        let D := Metric.diam ((fun j => (A j).foot X) '' (i : Set α))
        D ≤ K*H ∧ ∀ x ∈ i, ∀ y ∈ i, H * ‖(A x).residual ((A y).foot X)‖ ≤ D^2) →
      M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := per_pair K p
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap H pos M h
  have one (i) (m : i ∈ M) : ∃ D u, (i.card = k+2 ∧ ∃ X, Exact A i X ∧
      D = Metric.diam ((fun j => (A j).foot X) '' (i : Set α)) ∧ Paths.Width A i X u) ∧
      D ≤ K*H ∧ H*u ≤ D^2 := by
    obtain ⟨s,X,w,z,t⟩ := h _ m
    have r := card_pos.mp (by omega : 0 < i.card)
    let f := fun y : α × α => ‖(A y.1).residual ((A y.2).foot X)‖
    obtain ⟨⟨x,y⟩,xy,b⟩ := exists_max_image (i ×ˢ i) f (r.product r)
    obtain ⟨u,v⟩ := mem_product.mp xy
    exact ⟨_,f (x,y),⟨s,X,w,rfl,⟨x,u,y,v,le_rfl⟩,fun i a j t =>
      b (i,j) (mem_product.mpr ⟨a,t⟩)⟩,z,t x u y v⟩
  choose! d w e using one
  exact c n a l A sk k pk cap d w M (fun _ m => (e _ m).1) H pos (fun _ m => (e _ m).2)

end
end Voronoi.CommonRange
