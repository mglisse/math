import Voronoi.Guard.Steps
import Voronoi.Guard.Large

/-!
# Removing marks with no protected contact
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

def Guarded (ρ : ℝ) (S : Sample R3 χ) (i : Finset S.label) :=
  ∃ x ∈ i, Protected S ρ i x

theorem Clash.guarded (p : Tuning P A H B K c M γ ρ) (w : Patch A H S)
    (e : Clash (S.inUnits O one_pos) (4*K) γ ρ i j) : Guarded ρ S j := by
  obtain ⟨x,hx,t⟩ := e.small
  have t := t.trans (mul_le_mul_of_nonneg_right p.short e.right.pd.le)
  exact ⟨x,hx,(protect p (w.shift O) e.toPair t).back⟩

/-- Absence persists under restriction, even though taking away
competing marks could make a previously exposed contact protected. -/
def Exposed (A H J γ ρ : ℝ) (S : Sample R3 χ) :=
  Patch A H S ∧ ∀ (O : R3) (i j : Finset S.label), ¬ Clash (S.inUnits O one_pos) J γ ρ i j

theorem exposed_count {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (p : Tuning P A H B K c M γ ρ) (V : Motion χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) :
    Feasible (χ:=χ) 0 (fun _ => Exposed A H (4*K) γ ρ) Λ := by
  let T (S : Sample R3 χ) := Patch A H S ∧ ∀ i j, ¬Clash S (4*K) γ ρ i j
  refine count_with_cost V P pv pz (U:=T) ?_ ?_
  · intro S w O F sub
    exact ⟨(w.1.shift O).sub sub,fun i j e => w.2 _ _ _ e.extend⟩
  obtain ⟨R,b,f,a,h⟩ := diameter_test p V pv pz
  refine ⟨R,b,f,a,?_⟩
  rintro q S ⟨g,w,r⟩ D
  exact h q _ (w.window g) D (fun _ _ _ _ _ _ _ => r _ _)

theorem exposed (p : Tuning P A H B K c M γ ρ) (w : Patch A H S)
    (h : F ⊆ S.M) (m : ∀ i ∈ F, ¬ Guarded ρ S i) :
    Exposed A H (4*K) γ ρ (S.within F h) := by
  refine ⟨w.sub h,?_⟩
  intro O i j e
  exact m j e.right.mem ((Clash.extend (S:=S.inUnits O one_pos) (h:=h) e).guarded p w)

end
end Voronoi.Guard
