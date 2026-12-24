import Voronoi.Trials.Pass

/-!
# Summing alternative tests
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

theorem Rule.either (a : Rule μ J γ ρ T) (d : Rule μ J γ ρ U) :
    Rule μ J γ ρ (fun S => T S ∨ U S) := by
  obtain ⟨K,b,f,bs,fs,t⟩ := a
  obtain ⟨R,k,g,ks,gs,u⟩ := d
  refine ⟨max K R,_,fun h l => f h l + g h l,bs.add ks,fs.add gs,?_⟩
  rintro h q S (e|e) D s
  · have m := Nat.le_add_right (b h) (k h)
    have z := le_max_left K R
    exact ((t h q S e (D.take m z) (s.take m z)).mono fun _ _ i => i.take m z).grow (Nat.le_add_right ..)
  · have m := Nat.le_add_left (k h) (b h)
    have z := le_max_right K R
    exact ((u h q S e (D.take m z) (s.take m z)).mono fun _ _ i => i.take m z).grow (Nat.le_add_left ..)

end
end Voronoi.Trials
