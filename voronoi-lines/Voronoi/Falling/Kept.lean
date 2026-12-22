import Voronoi.Falling.Distance
import Voronoi.Plateaus.Selection

/-!
# Separation across different assigned groups
-/

namespace Voronoi.Falling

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

structure Kept (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h g : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop
    extends Groups S c ε η J δ a t h g, Plateaus.Selection S η δ S.d g I root n

variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}

namespace Kept
variable (b : Kept S c ε η J δ a t h g I root n)
include b

theorem apart (mi : i ∈ I) (mj : j ∈ I) (e : g (root i) < g (root j))
    (band : Guard.band S i = Guard.band S j) (xi : x ∈ i) (xj : x ∈ j) :
    J*S.d (root i) ≤ ‖S.Q i x-S.Q j x‖ ∨
    J*(t (root i)/2) ≤ S.r i*‖normal S i x-normal S j x‖ := by
  exact b.toGroups.ordinary.apart b.toSelection mi mj e band xi xj

end Kept

theorem keep (b : Groups S c ε η J (unitCost η (levels S.n)) a t h g) :
    ∃ I root, S.M.card ≤ 2*I.card ∧
      Kept S c ε η J (unitCost η (levels S.n)) a t h g I root (levels S.n) := by
  obtain ⟨I,r,m,v⟩ := Plateaus.select S S.d g b.setup.ph
  exact ⟨I,r,m,b,v⟩

end
end Voronoi.Falling
