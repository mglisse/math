import Voronoi.Ratios.Valid

/-!
# Removing the frame by counting distant contacts
-/

namespace Voronoi.Ratios

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}

open Flight

theorem framed (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Setup c ε η J) :
    ∃ (B : ℕ) (u : ℕ → ℕ), Tier.Rate .height 2 u ∧ ∀ {Q : Sample R3 χ → Prop} {f}, Stable Q →
      Guard.Pays (Framed Q c J) f → Guard.Pays Q (fun l => 2*(B*f l + u l)) := by
  have pc := p.pos
  obtain ⟨B,r⟩ := narrow_cost (χ:=χ) p
  obtain ⟨u,b,s⟩ := Breadths.count pv pz (show 0 < c/64 by positivity)
  refine ⟨B,u,b,?_⟩
  intro Q f h v
  refine ((r h v).either (g:=u) s).layers (fun _ => 2) ?_
  intro S w
  obtain ⟨u,e⟩ := Precision.widths S
  obtain ⟨a,m,_⟩ := Paths.measurements (S:=S) (d₀:=S.d) (h₀:=u) (fun _ f => ⟨rfl,e _ f⟩)
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨Bool,k,(card_le_univ _).trans (by decide : Fintype.card Bool ≤ 2),?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · exact Or.inl ⟨h.sub w sub,a,_,m.sub sub,fun _ l =>
      of_decide_eq_true ((mem_fiber.mp l).2.trans z)⟩
  right
  intro j l
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp l).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub l)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub l)).le

end
end Voronoi.Ratios
