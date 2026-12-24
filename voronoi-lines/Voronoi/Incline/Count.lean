import Voronoi.Incline.Cluster

/-!
# Summing the graph bounds over the direction clusters
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

def cost (m : ℕ) := 2^Bundle.needed * frameCost m * coverCost

theorem count [LinearOrder ι] (I : Windows C H U l₀ z₀) (len : n = Bundle.needed)
    (pos : 0 < H) (top : H ≤ U) (cap : A ≤ 1/10) (gap : y ≤ U/100)
    (early : ∀ k, y ≤ C.ε*l₀ k)
    (sk : Nearest.Skew L) (size : V.card ≤ m) (ends : E ⊆ V ×ˢ V) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (first : ∀ e ∈ E, Step V L O N e.1 e.2 C.ε H x y)
    (last : ∀ e ∈ E, Step V L O N e.1 e.2 C.ε H U A)
    (obs : ∀ e ∈ E, ∀ k, Step V L O N e.1 e.2 C.ε H (l₀ k) (z₀ k)) :
    E.card ≤ cost m * V.card := by
  let P := fun i => code N U (L i).u
  let D := 20*C.ε*H
  let W := block V P D
  have pD : 0 < D := by unfold D; have := C.pos; positivity
  obtain ⟨F,sub,hit,total⟩ := cover P V (E.image Prod.fst) pD
  let R (z : Space) := E.filter (fun e => e ∈ W z ×ˢ W z)
  have cov : E ⊆ F.biUnion R := by
    intro e he
    obtain ⟨z,hz,d⟩ := hit _ (mem_image_of_mem Prod.fst he)
    obtain ⟨mi,mj⟩ := mem_product.mp (ends he)
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨he,mem_product.mpr ⟨mem_filter.mpr
      ⟨mi,Or.inl (by linarith only [d,pD])⟩,mem_filter.mpr ⟨mj,?_⟩⟩⟩⟩
    have q : ∀ u, dist (P e.1) u ≤ D → dist z u ≤ 2*D :=
      fun u s => by linarith only [d,s,dist_triangle z (P e.1) u]
    exact (endpoints C.pos pos (pos.trans_le top) (first e he) (last e he) cap gap).imp
      (q _) (q _)
  have estimate (z) (hz : z ∈ F) : (R z).card ≤ 2^Bundle.needed * frameCost m * (W z).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hz)
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    let S := oriented L N U D (P e.1)
    have eq (a : ι) : (L a).Same (S a) := same _ _ _ _ _ _
    have small : W (P e.1) ⊆ V := filter_subset _ _
    obtain ⟨f,north,b⟩ := cluster pos top (first e he) gap
    have sep : Separate (W (P e.1)) S := by
      intro i j _ _ h
      refine ⟨sk.different h (eq i) (eq j),?_⟩
      intro u v
      rw [(eq i).foot,(eq j).foot]
      exact sk.disjoint _ _ h _ _
    apply b.count (O:=O) I sep ((card_le_card small).trans size) (fun k => north.trans (early k)) len
      (fun _ m => (mem_filter.mp m).2) (fun _ m => ne _ (mem_filter.mp m).1)
    intro l ml k
    obtain ⟨X,u,r,θ,p,s⟩ := obs l (mem_filter.mp ml).1 k
    exact ⟨X,u,r,θ,p.same small eq,s⟩
  apply (card_le_card cov).trans
  apply (card_biUnion_le.trans (sum_le_sum estimate)).trans
  rw [← mul_sum,cost,mul_assoc _ coverCost]
  exact Nat.mul_le_mul_left _ total

end
end Voronoi.Incline
