import Voronoi.Clusters.Inside

/-!
# Counting oriented clusters in a common cap
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

theorem Chart.placed (b : Chart S D₀ a t K η δ B) :
    Placed S (cost K) (fun x y => D₀ x ∧ D₀ y) := by
  obtain ⟨X₀,f,p,q,h⟩ := b.tree b.setup.big
  refine ⟨X₀,f,p,q,fun i => (h i).low,?_,?_,?_⟩
  · intro i j e n m Z l r u v
    obtain ⟨x,y,d⟩ := mem_two.mp n
    obtain ⟨x',y',_⟩ := mem_two.mp m
    have s : S.Hit i.val e.1 e.2 := ⟨i.property,x,y,ne_of_lt d⟩
    have z : S.Hit j.val e.1 e.2 := ⟨j.property,x',y',ne_of_lt d⟩
    rcases b.one s with w|w
    · exact b.radius (h i) (h j) l r u v s z w
    exact b.radius (h i) (h j) l r u v s.symm z.symm w
  · exact fun i _ _ e l => ⟨_,(h i).low,le_rfl,((h i).bottom e l.1 l.2).1⟩
  exact fun i _ _ e _ => ⟨_,le_rfl,(h i).low,(h i).high e⟩

def Charts (K η δ B : ℝ) (S : Sample R3 χ) := ∃ D₀ a t, Chart S D₀ a t K η δ B

theorem charts (V : Motion χ) (d : Chords.Parameters P (1/20) B A J R)
    (b : Factor K B M η) (le : η ≤ (1/20)^2/10000) :
    Guard.Bound (χ:=χ) (Charts K η (P.atQ 0).δ B) := by
  refine TwoScales.count V d (cost_big b.pk) b.pos le (K:=K) ?_
  rintro S ⟨D₀,a,t,p⟩ U sub
  have g := p.sub sub
  exact ⟨a,t,fun x y => D₀ x ∧ D₀ y,g.setup,g.limits,g.placed,
    fun _ _ _ e => g.short e,fun _ _ _ e => g.long b d.room le e⟩

end
end Voronoi.Clusters
