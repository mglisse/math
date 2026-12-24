import Voronoi.Trials.Width

/-!
# Using the diameter itself as width
-/

namespace Voronoi.Trials

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry

theorem standard (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (keep : ∀ S, T S → ∀ i ∈ S.M, ∀ x ∈ i, ∀ F (m : F ⊆ S.M),
      U ((S.inUnits (S.Q i x) one_pos).within F m))
    (trial : Plain μ (fun S => Positioned S ∧ U S)) :
    Feasible 0 (fun _ => T) (Rate μ 2) := by
  obtain ⟨R,n,f,l,s,t⟩ := trial
  refine width R3 pv (Span.diameter pv pz) l s R ?_
  intro q S h
  refine ⟨id,S.d,ordinary S,?_,?_⟩
  · intro i hi x hx F m pos A
    let T := (S.inUnits (S.Q i x) one_pos).within F m
    have e : T.d = S.d := funext fun _ => div_one _
    have all : Positioned T := by
      intro j hj l hl
      rw [e]
      change ‖(S.inUnits (S.Q i x) one_pos).Q j l‖ ≤ 201*S.d j
      rw [Sample.shift]
      exact pos _ hj _ hl
    have a₀ := t (levels S.n) q T ⟨all,keep S h i hi x hx F m⟩
    rw [e] at a₀
    exact a₀ A
  intro _ _ _ _ F m b _
  exact represents (P:=fun T => OneBand T.M T.d) (S:=S.within F m) b

end
end Voronoi.Trials
