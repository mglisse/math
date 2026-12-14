import Voronoi.Levels.Coordinates

/-!
# An interval of a level in a coordinate box
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f g : R3 → ℝ} {u w : R3} {P : Finset R3}

variable {W : Set R3}

theorem Box.injective (c : Box o x f g) :
    ∃ V ∈ 𝓝 x, Set.InjOn (chart o f g) V := by
  refine ⟨{y | c.solve (chart o f g y) = y},c.left,?_⟩
  intro y m z n e
  exact Eq.trans (Eq.symm m) ((congrArg c.solve e).trans n)

/-- After the first coordinate and height are fixed the last
coordinate parameterizes an interval inside any prescribed neighborhood. -/
theorem Box.window (c : Box o x f g) (h : W ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ b t : ℝ, ∀ y ∈ V, f y = b → H o y = t →
      ∃ (l r : ℝ) (Y : ℝ → R3), l ≤ r ∧ ContinuousOn Y (Set.Icc l r) ∧
        (∀ u ∈ Set.Icc l r, Y u ∈ W ∧ chart o f g (Y u) = (b,t,u)) ∧
        ∀ z ∈ V, f z = b → H o z = t → g z ∈ Set.Icc l r ∧ Y (g z) = z := by
  have p := c.right.self_of_nhds.2.tendsto
  rw [c.start] at p
  obtain ⟨r,pr,k⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (c.right.and (p.eventually (eventually_mem_set.mpr h)))
  let V := {y | c.solve (chart o f g y) = y ∧
    chart o f g y ∈ Metric.closedBall (chart o f g x) r}
  have m : V ∈ 𝓝 x := c.left.and (c.cont.continuousAt.eventually
    (eventually_mem_set.mpr (Metric.closedBall_mem_nhds _ pr)))
  refine ⟨V,m,?_⟩
  intro b t y a e d
  let I := Set.Icc (g x-r) (g x+r)
  let Z₀ (s : ℝ) : Z := (b,t,s)
  have f₀ : Continuous Z₀ := by unfold Z₀; fun_prop
  have q (u) (l : u ∈ I) : Z₀ u ∈ Metric.closedBall (chart o f g x) r := by
    have s := a.2
    simp only [chart,Metric.mem_closedBall,Prod.dist_eq,max_le_iff,e,d] at s
    simp only [Z₀,chart,Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
    refine ⟨s.1,s.2.1,?_⟩
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [l.1],by linarith only [l.2]⟩
  refine ⟨g x-r,g x+r,c.solve ∘ Z₀,by linarith,?_,?_,?_⟩
  · intro u l
    exact ((k (q u l)).1.2.comp (f:=Z₀) (x:=u) f₀.continuousAt).continuousWithinAt
  · intro u l
    exact ⟨(k (q u l)).2,(k (q u l)).1.1⟩
  · intro z hz z₁ z₂
    have h₀ := hz.2
    simp only [Metric.mem_closedBall,chart,Prod.dist_eq,max_le_iff] at h₀
    have h₁ := h₀.2.2
    rw [Real.dist_eq,abs_le] at h₁
    exact ⟨⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩,by
      change c.solve (b,t,g z) = z
      rw [← z₁,← z₂]
      exact hz.1⟩

end Voronoi.Levels
