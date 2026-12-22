import Voronoi.Falling.Kept

/-!
# Using the maximum diameter in the group of a root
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

variable {r₀ : Finset S.label → Finset S.label}
variable {F₀ : Finset (Finset S.label)}

namespace Kept
variable (b : Kept S c ε η J δ a t h g I root n)
include b

theorem roots (l : F₀ ⊆ I) (fixed : ∀ i ∈ F₀, i = root i)
    (low : 100*c ≤ (P.atQ 0).δ) (size : Windows.Sized P S t g) :
    Roots P c ε η J (S.within F₀ (l.trans b.inside)) := by
  obtain ⟨r,v,high⟩ := Windows.extreme S g S.d
  have u := l.trans b.inside
  let w := S.d ∘ r
  have ord (i) (mi : i ∈ S.M) (j) (mj : j ∈ S.M) (e : 2*w i ≤ w j) : g i < g j :=
    b.toGroups.ordinary.group_order v mi mj e
  refine ⟨a,t,h,w,⟨b.toRows.sub u,fun _ m => high _ (u m),?_,?_,?_⟩,?_⟩
  · intro i mi j mj e
    exact b.big (v.mem _ (u mi)) (u mj) ((v.band _ (u mi)).trans_lt (ord _ (u mi) _ (u mj) e))
  · intro i mi j mj e
    exact b.jump (u mi) (u mj) (ord _ (u mi) _ (u mj) e)
  · intro i mi j mj e band x hx hy
    have d := b.apart (S:=S) (x:=x) (l mi) (l mj)
    rw [← fixed _ mi,← fixed _ mj] at d
    exact d (ord _ (u mi) _ (u mj) e) band hx hy
  exact b.toGroups.ordinary.terminal low size v high u

end Kept

end
end Voronoi.Falling
