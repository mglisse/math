import Voronoi.Exponent.Dyadic

/-!
# Finite meshes and the minimum and maximum on a block

For a fixed ball and desired accuracy, one code suffices for all
samples regardless of their number of labels. It is also convenient
to use a different code function on each incoming subfamily.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q b : ℕ} {K δ : ℝ}

theorem mesh (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (K : ℝ) (p : 0 < δ) :
    ∃ (m : ℕ) (c : E → Fin m), ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → c x = c y → ‖x-y‖ < δ := by
  obtain ⟨U,_,fin,cover⟩ := (isCompact_closedBall (0:E) K).finite_cover_balls
    (by positivity : 0 < δ/2)
  let A := insert 0 fin.toFinset
  have pick (x : E) : ∃ t : A, ‖x‖ ≤ K → dist x t.val < δ/2 := by
    by_cases h : ‖x‖ ≤ K
    · have mem : x ∈ Metric.closedBall (0:E) K := by rwa [Metric.mem_closedBall,dist_zero_right]
      obtain ⟨u,hu,near⟩ := Set.mem_iUnion₂.mp (cover mem)
      exact ⟨⟨u,mem_insert_of_mem (fin.mem_toFinset.mpr hu)⟩,fun _ => near⟩
    · exact ⟨⟨0,mem_insert_self _ _⟩,fun e => (h e).elim⟩
  choose t step using pick
  let e := Fintype.equivFin A
  refine ⟨_,fun x => e (t x),?_⟩
  intro x y a d eq
  have near := step x a
  rw [e.injective eq] at near
  rw [← dist_eq_norm]
  linarith only [near,step y d,dist_triangle_right x y (t y).val]

namespace Nearest

open Count

theorem Solved.mesh [ProperSpace E] {P Q : Sample E → Prop} (next : Solved Q q)
    (K : ℝ) (p : 0 < δ) (plan : ∀ S, P S → ∃ f : Finset S.label → E,
      (∀ i ∈ S.M, ‖f i‖ ≤ K) ∧
      ∀ U, ∀ h : U ⊆ S.M, (∀ i ∈ U, ∀ j ∈ U, ‖f i-f j‖ < δ) →
        Represents Q (S.within U h)) : Solved P q := by
  obtain ⟨m,c,t⟩ := Exponent.mesh E K p
  refine next.fixed_partition m ?_
  intro S s
  obtain ⟨f,bd,step⟩ := plan S s
  refine ⟨Fin m,c ∘ f,(card_le_univ _).trans_eq (Fintype.card_fin _),?_⟩
  intro i _
  have sub : (S.piece (c ∘ f) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  apply step _ sub
  intro j hj k hk
  exact t _ _ (bd j (sub hj)) (bd k (sub hk))
    ((mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm)

namespace Series

variable {S : Sample E χ} {f : Finset S.label → ℝ} (A : Series S f b K)

theorem extrema (g : Finset S.label → ℝ) :
    ∃ (m M : Fin b → Finset S.label), (∀ t, m t ∈ A.part t) ∧ (∀ t, M t ∈ A.part t) ∧
      ∀ t, ∀ i ∈ A.part t, g i ∈ Set.Icc (g (m t)) (g (M t)) := by
  choose m l low using fun t => exists_min_image (A.part t) g (A.full t)
  choose M h high using fun t => exists_max_image (A.part t) g (A.full t)
  exact ⟨m,M,l,h,fun t i hi => ⟨low t i hi,high t i hi⟩⟩

theorem bounds (pos : ∀ i ∈ S.M, 0 < f i) :
    ∃ (a z : Fin b → ℝ), (∀ t, 0 < a t) ∧ (∀ t, a t ≤ z t) ∧
      (∀ ⦃t u⦄, t < u → K*z t < a u) ∧
      ∀ t, ∀ i ∈ A.part t, f i ∈ Set.Icc (a t) (z t) := by
  obtain ⟨m,M,l,h,bnd⟩ := A.extrema f
  exact ⟨f ∘ m,f ∘ M,fun t => pos _ (A.sub t (l t)),fun t => (bnd t _ (h t)).1,
    fun _ _ e => A.gaps e _ (h _) _ (l _),bnd⟩

end Series
end Nearest
end Voronoi.Exponent
