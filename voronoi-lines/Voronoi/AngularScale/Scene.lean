import Voronoi.Exponent.PolarCodes
import Voronoi.AngularCount.Ranks

/-!
# The consequences of one successful angular test on a small subgraph
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

def live (F : α → α → Prop) (i : α) := ∃ j, F i j ∨ F j i
def induced (G : α → α → Prop) (V : Finset α) (i j : α) := G i j ∧ i ∈ V ∧ j ∈ V

theorem fst (e : F a b) : live F a := ⟨_,.inl e⟩
theorem snd (e : F a b) : live F b := ⟨_,.inr e⟩

structure Center (F : α → α → Prop) (f : Frame E) (L : α → Site E)
    (ε θ : ℝ) (a b : α) (r x : ℝ) : Prop where
  pos : 0 < r
  width : |x| ≤ ε*θ
  off₁ : ‖(L a).p‖ ≤ ε*r*θ
  off₂ : ‖(L b).p‖ ≤ ε*r*θ
  tie : slice f (L b) r θ x = slice f (L a) r θ x
  wins : ∀ ⦃i⦄, live F i → slice f (L i) r θ x ≤ slice f (L a) r θ x

structure Scene (F : α → α → Prop) (f : Frame E) (L : α → Site E)
    (ε K θ : ℝ) (H X : α → α → ℝ) : Prop where
  pos : 0 < θ
  size : θ ≤ 1
  inj : ∀ ⦃i j⦄, live F i → live F j → statistic f L θ i = statistic f L θ j → i = j
  orient : ∀ ⦃a b⦄, F a b → statistic f L θ a < statistic f L θ b
  near : ∀ ⦃i⦄, live F i → Small f (L i) ε θ
  dir : ∀ ⦃i j⦄, live F i → live F j → f.Stable ((L i).u-(L j).u) θ
  off : ∀ ⦃i j⦄, live F i → live F j → f.Stable ((L i).p-(L j).p) θ
  center : ∀ ⦃a b⦄, F a b → Center F f L ε θ a b (H a b) (X a b)
  middle : ∀ ⦃a b i j c⦄, F a b → F i j → c = i ∨ c = j →
    statistic f L θ a < statistic f L θ c → statistic f L θ c < statistic f L θ b →
    ‖(L c).p‖ ≤ η*H a b*θ → H i j ≤ K*H a b
  apart : ∀ ⦃a b c d⦄, F a b → F c d → statistic f L θ a < statistic f L θ c →
    statistic f L θ c < statistic f L θ b → statistic f L θ b < statistic f L θ d →
    H c d ≤ K*H a b → H a b ≤ K*H c d → False

/-- The order on edges and the small tilts hold on all layers.
A bounded set of labels also has a good layer in any long sublist. -/
structure Run (G : α → α → Prop) (f : Frame E) (L : α → Site E)
    (ε K : ℝ) (T : Fin m → ℝ) (n : ℕ) : Prop where
  pos : ∀ k, 0 < T k
  size : ∀ k, T k ≤ 1
  inc : Monotone T
  near : ∀ k, ∀ ⦃i⦄, live G i → Small f (L i) ε (T k)
  orient : ∀ k, ∀ ⦃a b⦄, G a b → statistic f L (T k) a ≤ statistic f L (T k) b
  check : ∀ (s : Fin n ↪o Fin m) (V : Finset α), V.card ≤ 7 →
    ∃ k H X, Scene (induced G V) f L ε K (T (s k)) H X

end
end Voronoi.AngularScale
