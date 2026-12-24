import Voronoi.Turning.Both

/-!
# Patching together directions of the normals
-/

namespace Voronoi.Turning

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
open Nearby Guard
variable {D : ℕ}

theorem narrow_count (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Bound (χ:=χ) (fun S => Nearby.Turning A S ∧ ∀ i ∈ S.M, H*S.d i < S.r i) (Rate μ 2) := by
  obtain ⟨m,f,l⟩ := Exponent.mesh R3 1 (by norm_num : (0:ℝ) < 1/8)
  refine (both p pv pz).partition m ?_
  rintro S ⟨a,t⟩
  have high : 4000 ≤ H := by
    have big := p.high
    unfold spanC at big
    linarith only [big,p.one]
  obtain ⟨r,h⟩ := S.choose_role 0
  let c := fun j => f (ContactOrder.normal S j (r j))
  refine ⟨Fin m,c,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine patch (a.sub sub) high (fun _ m => t _ (sub m)) r (fun _ m => (h _ (sub m)).1) ?_
  intro j u k v
  exact (l _ _ (ContactOrder.norm_normal (sub u) (h _ (sub u)).1).le
    (ContactOrder.norm_normal (sub v) (h _ (sub v)).1).le
    ((mem_fiber.mp u).2.trans (mem_fiber.mp v).2.symm)).le

end
end Voronoi.Turning
