import Voronoi.Windows.Layers
import Voronoi.Travel.Rules

/-!
# Two derived lengths with bounded decreases
-/

namespace Voronoi.Windows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def law (K : ℝ) : Rule where
  ok d h M := ∀ i ∈ M, ∀ j ∈ M, K*d i ≤ d j →
    h i ≤ K*h j ∧ d i^2/h i ≤ K*(d j^2/h j)
  sub f s := fun _ m _ l => f _ (s m) _ (s l)

theorem bound (pk : 2 ≤ K) : Guard.Bound (χ:=χ) (law K).applies := by
  refine Travel.Rules.reduce _ ?_
  intro V P c ε η J p e l tiny
  obtain ⟨f,s,h⟩ := qualified V P p e l pk tiny
  refine ⟨f,s,?_⟩
  rintro S ⟨a,t,m,⟨d,w,q,v⟩,cap⟩
  refine h S ⟨a,t,m,⟨?_⟩,cap⟩
  intro i mi j mj g
  obtain ⟨r,u,b⟩ := q _ mi
  obtain ⟨r',u',b'⟩ := q _ mj
  rw [← u,← u',← b,← b']
  exact v _ mi _ mj (by rwa [r,r'])

end
end Voronoi.Windows
