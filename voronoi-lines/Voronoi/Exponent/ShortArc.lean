import Voronoi.Exponent.ArcBudget

/-!
# Uniform short-arc test for separated contacts

The selection hypothesis is a one-variable cut bound. There are no
unspecified asymptotic tolerances in the reduction from the arc to
a leaf in every nonempty edge set.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {s : Scale E} {O Q R U W : E}
variable {K μ σ : ℝ} {a : ℕ → ℝ} {n D : ℕ}
variable {V : Finset ι} {l : ι → α} {m : ι → β}

def Uniform (K μ σ : ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ (r ξ δ η ε d : ℝ), Budget K μ σ n a r ξ δ η ε d

theorem uniform (n : ℕ) (big : 1 ≤ K) :
    ∃ (a : ℕ → ℝ) (μ σ : ℝ), 0 < μ ∧ 0 < σ ∧
      (∀ i, 0 < a i) ∧ (∀ i, a i ≤ 1) ∧ Uniform K μ σ n a := by
  obtain ⟨a,μ,σ,r,ξ,δ,η,ε,d,b⟩ := budget_exists n big
  exact ⟨a,μ,σ,b.pm,b.list.err,b.list.pos,b.list.unit,r,ξ,δ,η,ε,d,b⟩

/-- Only cuts where the one-dimensional truth values may change
are needed here. -/
def CutBound (s : Scale E) (A : α → Site E) (B : β → Site E) (V : Finset ι)
    (l : ι → α) (m : ι → β) (D : ℕ) : Prop :=
  ∀ (g : Frame E) (O : E) (n : ℕ) (a : ℕ → ℝ) (v η : ℝ),
    ∃ C : Finset ℝ, C.card ≤ D ∧ SliceCuts s g O A B V l m n a v η C

variable [Fintype α] [Fintype β]

theorem Uniform.leaf (budget : Uniform K μ σ n a) (seed : Frame E)
    {P T : E}
    (wins : BipartiteWins s O U W A B V l m n σ a)
    (left : Base s O A Q P (Frame.direction (Q-R)) K μ)
    (right : Base s O B R T (Frame.direction (Q-R)) K μ)
    (normal : 1/K ≤ ‖Q-R‖) (perp : inner ℝ (Q-R) U = 0)
    (low : 1/K ≤ ‖U‖) (high : ‖U‖ ≤ K) (size : ‖W‖ ≤ K)
    (cuts : CutBound s A B V l m D)
    (many : D + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z) := by
  obtain ⟨r,ξ,δ,η,ε,d,b⟩ := budget
  have pq := b.list.pc.trans_le normal
  have pu := b.list.pc.trans_le low
  have p : inner ℝ (Frame.direction (Q-R)) (Frame.direction U) = 0 := by
    rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
      perp,mul_zero,mul_zero]
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes (Frame.dir_unit pq) (Frame.dir_unit pu) p 0
  rw [← gn] at left right
  obtain ⟨f,ra⟩ := left.reference b
  obtain ⟨h,rb⟩ := right.reference b
  obtain ⟨C,count,cut⟩ := cuts g O n a ‖U‖ η
  have dir : U = ‖U‖ • g.T := by rw [gt,← Frame.dir_eq pu]
  have axis : Q-R = ‖Q-R‖ • g.N := by rw [gn,← Frame.dir_eq pq]
  exact wins.leaf ra rb b.list b.limit low high dir size b.target b.acc b.width b.tiny
    ((Nat.add_le_add_right count _).trans_lt many) cut pq axis
    (b.plane.trans (mul_le_mul_of_nonneg_right normal b.pe.le)) ne simple

end Voronoi.Exponent.Local
