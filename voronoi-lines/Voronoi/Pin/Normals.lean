import Voronoi.Pin.Classes

/-!
# Partition into a bounded number of normal caps
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

open ContactOrder

def Tight (τ δ : ℝ) (S : Sample R3) := ∃ θ N, Cone τ θ N S ∧ 402*θ ≤ δ

theorem tight (V : Motion) (P : Angles) (a : Settings τ ρ c) :
    Guard.Bound (χ:=none) (Tight τ ((P.atQ 0).δ*c)) := by
  obtain ⟨m,f,l⟩ := Exponent.mesh R3 1 (by norm_num : (0:ℝ) < 1/8)
  refine (both V P a).partition m ?_
  rintro S ⟨θ,N,p,sm⟩
  obtain ⟨r,h⟩ := S.choose_role 0
  let c := fun j => f (normal S j (r j))
  refine ⟨Fin m,c,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨θ,N,p.sub sub,sm,?_⟩
  intro j u x hx k v y hy
  have t := (l _ _ (norm_normal (sub u) (h _ (sub u)).1).le
    (norm_normal (sub v) (h _ (sub v)).1).le
    ((mem_fiber.mp u).2.trans (mem_fiber.mp v).2.symm)).le
  have b (j) (m : j ∈ S.M) : 16*S.d j ≤ S.r j := by
    linarith only [p.length _ m,S.positive_d _ m]
  change ‖normal S j x-normal S k y‖ ≤ 1/4
  linarith only [t,Guard.normal_diff (sub u) hx (h j (sub u)).1 (b j (sub u)),
    Guard.normal_diff (sub v) (h k (sub v)).1 hy (b k (sub v)),
    norm_sub_le_norm_sub_add_norm_sub (normal S j x) (normal S j (r j)) (normal S k y),
    norm_sub_le_norm_sub_add_norm_sub (normal S j (r j)) (normal S k (r k)) (normal S k y)]

end
end Voronoi.Pin
