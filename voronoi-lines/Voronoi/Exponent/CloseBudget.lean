import Voronoi.Exponent.ShortArc

/-!
# Choosing the close test before the short arc

The transverse coefficient of T is at least 1/K. The lower bound
for the physical projection of the last axis is γ.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} {S : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : Scale E} {f : Frame E} {O T U W X : E}
variable {K γ σ ξ δ η ε r u v b : ℝ} {a : ℕ → ℝ} {n D : ℕ}

structure CloseBudget (K γ ξ σ : ℝ) (n : ℕ) (a : ℕ → ℝ) (δ r η ε : ℝ) : Prop where
  big : 1 ≤ K
  list : Samples n ξ δ (1/K) K r σ a
  limit : r ≤ 1
  target : 4*δ ≤ (1/K)*ξ
  width : 0 < η
  tiny : η ≤ 1
  small : ε ≤ 1/8
  axis : 4*ε ≤ γ
  err : 2*(ξ+3*(1+K^2)*r) ≤ 1/(4*K^2)
  acc : Accuracy K ξ η ε (η/32)
  narrow : ξ ≤ η/8

def CloseUniform (K γ ξ σ : ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ (δ r η ε : ℝ), CloseBudget K γ ξ σ n a δ r η ε

theorem close_uniform (n : ℕ) (big : 1 ≤ K) (pg : 0 < γ) :
    ∃ (a : ℕ → ℝ) (ξ σ : ℝ), 0 < ξ ∧ 0 < σ ∧
      (∀ i, 0 < a i) ∧ (∀ i, a i ≤ 1) ∧ CloseUniform K γ ξ σ n a := by
  obtain ⟨ε,η,t,_,e,m,p,q,pt,b⟩ := close_constants big pg
  obtain ⟨acc,tiny,z⟩ := b t pt.le le_rfl
  have pk := zero_lt_one.trans_le big
  let δ := (1/K)*t/4
  let r := min t 1
  have pd : 0 < δ := by unfold δ; positivity
  have pr : 0 < r := by unfold r; positivity
  obtain ⟨a,σ,l⟩ := samples n pt acc.tiny pd (one_div_pos.mpr pk) pk pr
  exact ⟨a,t,σ,pt,l.err,l.pos,l.unit,δ,r,η,ε,big,l,min_le_right _ _,
    by unfold δ; linarith,p,q,e,m,z r (min_le_left _ _),acc,tiny⟩

def CloseCuts (s : Scale E) (S : α → Site E) (V : Finset α)
    (G : α → α → Prop) (D : ℕ) : Prop :=
  ∀ (f : Frame E) (O T : E) (n : ℕ) (a : ℕ → ℝ) (v ξ : ℝ),
    ∃ C : Finset ℝ, C.card ≤ D ∧ Cuts s f O T S V G ξ (Finset.range n) (span a v) C

theorem CloseUniform.order (budget : CloseUniform K γ ξ σ n a)
    (wins : ArcWins s O U W S V G n σ a)
    (lo : 1/K ≤ v) (hi : v ≤ K) (line : U = v • T) (size : ‖W‖ ≤ K)
    (dir : Transverse f T u b) (unit : ‖T‖ = 1)
    (margin : 1/K ≤ u) (axis : γ ≤ ‖s.P f.e‖)
    (bound : ∀ i ∈ V, ‖s.v (S i)‖ ≤ K)
    (aligned : ∀ i ∈ V, Aligned f.N (s.A (S i) O) K ξ)
    (skew : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      (S i).foot (s.physical O) ≠ (S j).foot (s.physical O))
    (angles : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      -1 < inner ℝ (S i).u (S j).u ∧ inner ℝ (S i).u (S j).u < 1)
    (cuts : CloseCuts s S V G D) (many : D+V.card^2 < n) (active : Layers.Active G V) :
    ∃ p : α → ℝ, InjOn p (V : Set α) ∧ NoAlternation G V p := by
  obtain ⟨δ,r,η,ε,b⟩ := budget
  obtain ⟨C,count,cut⟩ := cuts f O T n a v ξ
  have target := b.target.trans (mul_le_mul_of_nonneg_right margin b.list.px.le)
  have size' : 1 ≤ K*u := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans_le b.big)).mp margin
  exact wins.close b.list b.limit lo hi line size dir unit target size' b.width b.tiny
    b.small (b.axis.trans axis) b.err b.acc b.narrow bound aligned skew angles
    ((Nat.add_le_add_right count _).trans_lt many) cut active

end Voronoi.Exponent.Local
