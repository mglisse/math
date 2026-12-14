import Voronoi.Exponent.ArcScales

/-!
# The local close test for short arcs

This converts a uniform list of arc witnesses into all the required
test inputs for §5. It also covers a straight segment by W = 0.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} {S : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : Scale E} {f : Frame E} {O T U W X : E}
variable {v b c K δ σ ξ η ε r u : ℝ} {a : ℕ → ℝ} {n i : ℕ}

/-- The inner and outer witnesses for one list. -/
structure ArcWins (s : Scale E) (O U W : E) (S : α → Site E) (V : Finset α)
    (G : α → α → Prop) (n : ℕ) (σ : ℝ) (a : ℕ → ℝ) : Prop where
  innerWin : ∀ i ∈ V, ∀ j ∈ V, G i j →
    ∃ Y : E, ‖Y-O‖ ≤ σ ∧ PairWin s S V i j Y
  outer : ∀ m ∈ Finset.range n, ∀ i ∈ V, ∀ j ∈ V, G i j →
    ∃ Y : E, Arc O U W Y (a m) σ ∧ PairWin s S V i j Y

theorem Samples.center (h : Samples n ξ δ c K r σ a)
    (lo : c ≤ v) (hi : v ≤ K) (i : ℕ) :
    0 < a i*v ∧ Icc (a i*v-a i*v/2) (a i*v+a i*v/2) ⊆ span a v i ∧ 2*(a i*v) ≤ r := by
  have p := mul_pos (h.pos i) (h.pc.trans_le lo)
  exact ⟨p,Icc_subset_Icc (by linarith) (by linarith),
    by linarith only [mul_le_mul_of_nonneg_left hi (h.pos i).le,h.radius i]⟩

theorem ArcWins.trial (h : ArcWins s O U W S V G n σ a)
    (list : Samples n ξ δ c K r σ a) (limit : r ≤ 1) (lo : c ≤ v) (hi : v ≤ K)
    (line : U = v • T) (size : ‖W‖ ≤ K) (dir : Transverse f T u b)
    (target : 4*δ ≤ u*ξ) (idx : i ∈ Finset.range n) :
    Trial s f O T S V G ξ σ (span a v i) := by
  constructor
  · intro t ht
    obtain ⟨p,small,inner⟩ := list.bounds lo hi idx ht
    exact ⟨p,small.trans limit,inner⟩
  · intro j hj k hk g
    obtain ⟨Y,arc,win⟩ := h.outer _ idx _ hj _ hk g
    exact (list.along lo line size idx arc).hit (list.center lo hi i).1
      dir target list.tiny win

/-- Only geometric data at the base, uniform constants, the cuts
for one-variable selection and actual wins are required here. -/
theorem ArcWins.close (h : ArcWins s O U W S V G n σ a)
    (list : Samples n ξ δ c K r σ a) (limit : r ≤ 1) (lo : c ≤ v) (hi : v ≤ K)
    (line : U = v • T) (size : ‖W‖ ≤ K) (dir : Transverse f T u b) (unit : ‖T‖ = 1)
    (target : 4*δ ≤ u*ξ) (margin : 1 ≤ K*u)
    (width : 0 < η) (tiny : η ≤ 1) (small : ε ≤ 1/8) (axis : 4*ε ≤ ‖s.P f.e‖)
    (err : 2*(ξ+3*(1+K^2)*r) ≤ 1/(4*K^2))
    (acc : Accuracy K ξ η ε (η/32)) (narrow : ξ ≤ η/8)
    (bound : ∀ i ∈ V, ‖s.v (S i)‖ ≤ K)
    (aligned : ∀ i ∈ V, Aligned f.N (s.A (S i) O) K ξ)
    (skew : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      (S i).foot (s.physical O) ≠ (S j).foot (s.physical O))
    (angles : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      -1 < inner ℝ (S i).u (S j).u ∧ inner ℝ (S i).u (S j).u < 1)
    {C : Finset ℝ} (many : C.card+V.card^2 < n)
    (cuts : Cuts s f O T S V G ξ (Finset.range n) (span a v) C)
    (active : Layers.Active G V) :
    ∃ p : α → ℝ, InjOn p (V : Set α) ∧ NoAlternation G V p := by
  suffices trial : Trials s O dir S V G K σ ξ η ε (Finset.range n) (span a v) C from
    trial.order active
  refine ⟨unit,margin,width,tiny,small,axis,acc,narrow,bound,aligned,skew,angles,?_,
    list.candidates (list.pc.trans_le lo),by simpa,?_,
    fun i hi' => h.trial list limit lo hi line size dir target hi',cuts⟩
  · intro i hi'
    obtain ⟨j,hj,g⟩ := active _ hi'
    obtain ⟨Y,dist,win⟩ := h.innerWin _ hi' _ hj g
    refine ⟨Y-O,dist,?_⟩
    rw [add_sub_cancel]
    exact fun _ hk => win.left hk
  · intro i _
    obtain ⟨p,inc,z⟩ := list.center lo hi i
    refine ⟨a i*v,p,inc,?_⟩
    linarith only [err,mul_le_mul_of_nonneg_left
      (show a i*v ≤ r by linarith only [p,z]) (show 0 ≤ 1+K^2 by positivity)]

end Voronoi.Exponent.Local
