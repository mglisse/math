import Voronoi.Chords.Table

/-!
# Separated contact norms in a table
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {W₀ : Table S n}

theorem moving_table (V : Motion χ) (q : ℕ) (need : V.need ≤ n) (p : 0 < r)
    (tiny : r ≤ 1) (g : Gaps S F W₀ R) (large : 20100 < r*R)
    (select : ∀ ⦃x y⦄, F x y → ∀ t, S.Hit (W₀ t x y) x y ∧
      LiftedSlice.Band S (W₀ t x y) x y (r*S.d (W₀ t x y)) (201*S.d (W₀ t x y))) :
    Sparse univ F q (V.price n (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y h => used ⟨x,y,h⟩
  obtain ⟨x,y,m⟩ := used
  have ne : (univ : Finset (Edges S F)).Nonempty := ⟨⟨(x,y),m⟩,mem_univ _⟩
  let d := fun t (e : Edges S F) => S.d (W₀ t e.val.1 e.val.2)
  have pd (t) (e : Edges S F) : 0 < d t e := S.positive_d _ (select e.property t).1.mem
  choose i _ lo using fun t => exists_min_image _ (d t) ne
  choose j _ hi using fun t => exists_max_image _ (d t) ne
  refine V.cover q need (a:=fun t => r*d t (i t)) (z:=fun t => 201*d t (j t))
    (fun t => (mul_pos p (pd _ _)).le) ?_ ?_ ?_
  · intro t
    linarith only [mul_le_mul_of_nonneg_right tiny (pd t (i t)).le,
      lo t (j t) (mem_univ _),pd t (j t)]
  · intro t u lt
    have e : R*d t (j t) ≤ d u (i u) := g (j t).property (i u).property lt
    linarith only [mul_lt_mul_of_pos_right large (pd t (j t)),mul_le_mul_of_nonneg_left e p.le]
  intro a b h t
  let e : Edges S F := ⟨(a,b),h⟩
  refine ⟨_,(select h t).1,fun v hv => ?_⟩
  have w := (select h t).2 v hv
  exact ⟨(mul_le_mul_of_nonneg_left (lo t e (mem_univ _)) p.le).trans w.1,
    w.2.trans (mul_le_mul_of_nonneg_left (hi t e (mem_univ _)) (by norm_num))⟩

theorem Run.moving (V : Motion χ) (q : ℕ) (need : V.need ≤ n) (p : 0 < a) (l : a ≤ c)
    (t₀ : Run S F W₀ c δ R) (large : 1000000 ≤ a*R)
    (out : ∀ ⦃x y⦄, F x y → ∀ t, a/10*S.d (W₀ t x y) ≤ ‖S.Q (W₀ t x y) x‖)
    (sc : c ≤ 1) : Sparse univ F q (V.price n (levels S.n)) := by
  refine moving_table V q need (r:=a/10) (div_pos p (by norm_num)) (by linarith only [l,sc])
    t₀.grow (by linarith only [large]) ?_
  intro x y g t
  have m := t₀.mixed g t
  refine ⟨m.hit,fun k h => ⟨?_,m.size _ (m.hit.mem_of h)⟩⟩
  rcases h with rfl|rfl
  · exact out g t
  linarith only [m.big,mul_le_mul_of_nonneg_right l m.pd.le,mul_pos p m.pd]

end
end Voronoi.Chords
