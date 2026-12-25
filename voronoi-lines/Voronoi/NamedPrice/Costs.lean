import Voronoi.NamedPrice.Fields

/-!
# From an estimate on trapped observations to the single exponential bound
-/

namespace Voronoi.NamedPrice

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {D₀ : DiameterRows.Scheme d}
variable {P : Sample R3 (some d) → Prop} {γ : Type} {name : S.label → S.label → γ}

theorem price (D₀ : DiameterRows.Scheme d) (pg : 1 ≤ G) (pk : 0 < K)
    (sub : Hereditary P) (tall : ∀ S, P S → EqualBoxes.Tall D₀ S) (test : Trapped P K G) :
    Guard.Bound P (Rate .height 1) := by
  obtain ⟨L,h⟩ := NamedRings.price d EqualBoxes.Space
  obtain ⟨x,y,u,v,s⟩ := test L
  obtain ⟨H,z,w,a,b,c,pay⟩ := NamedRows.total D₀ pg L u v
  obtain ⟨f,r,cost⟩ := h a b c
  refine fields pk sub ⟨f,r,?_⟩
  rintro S ⟨p,κ,i,j,π₀,name,q,names,rank,t⟩
  obtain ⟨m,l⟩ := s (Budget.levels S.n)
  exact cost S names rank (pay (tall S p) m (l p t))

theorem Trapped.gap (p : Trapped P K G) (l : G ≤ H) : Trapped P K H := by
  intro L
  obtain ⟨x,y,u,v,t⟩ := p L
  exact ⟨x,y,u,v,fun h => ⟨(t h).1,fun {_} a {_} {_} k => NamedRows.Bound.gap ((t h).2 a k) l⟩⟩

theorem Trapped.mono {Q : Sample R3 (some d) → Prop} (p : Trapped P K G)
    (l : ∀ S, Q S → P S) : Trapped Q K G := by
  intro L
  obtain ⟨x,y,u,v,t⟩ := p L
  exact ⟨x,y,u,v,fun h => ⟨(t h).1,fun a => (t h).2 (l _ a)⟩⟩

end
end Voronoi.NamedPrice
