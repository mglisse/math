import Voronoi.Turning.Grids

/-!
# Grouping by a protected contact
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

theorem protected_count (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Bound (χ:=χ) (fun S => Patch A H S ∧ ∀ i ∈ S.M, Guarded ρ S i) (Rate μ 2) := by
  obtain ⟨m,high⟩ := pow_unbounded_of_one_lt (max 8 (16*K)) (by norm_num : (1:ℝ) < 2)
  refine (grids p pv pz).partition (m+1) ?_
  rintro S ⟨a,t⟩
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x h e using (show ∀ i ∈ S.M, ∃ x ∈ i, Protected S ρ i x from t)
  let f := Dyadic.color m ∘ S.r
  refine ⟨Fin (m+1),f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨a.sub sub,fun j => S.Q j (x j),fun j m => ⟨x j,h j (sub m),(e j (sub m)).sub sub,rfl⟩,?_⟩
  intro j u l v r
  have d : f l = f j := (mem_fiber.mp v).2.trans (mem_fiber.mp u).2.symm
  exact le_of_not_gt (fun b => r.not_gt (Dyadic.gap high.le (S.positive_r _ (sub v))
    (S.positive_r _ (sub u)) d b))

end
end Voronoi.Turning
