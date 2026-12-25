import Voronoi.PathLengths.Short

/-!
# Paying for all other contacts on a long edge
-/

namespace Voronoi.PathLengths

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows PathMoves
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {x₀ y₀ : S.label} {I₀ : Fin 5 → Finset S.label}

variable (p : Pinned T V E L (length S P₀) Y G) (m₀ : e ∈ E)
variable (tag : ¬P₀ (T.l e).1 (T.l e).2)
include p m₀ tag

theorem start (pg : 0 ≤ G) (i : Fin n) (x) (l : x ∈ T.C e) :
    G*‖S.Q (T.C e) x-Y e‖ ≤ S.d (T.X i e) := by
  have v := p.start _ m₀ i
  have q := p.base _ m₀
  rw [first tag,diam tag] at v
  rw [first tag,Table.Q,dist_eq_norm] at q
  have a : T.label e false ∈ T.C e := (p.core _ m₀).left
  have h : ‖S.Q (T.C e) x-Y e‖ ≤ 4*S.d (T.C e) := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q (T.C e) x)
      (S.Q (T.C e) (T.label e false)) (Y e),q,Aspect.span (p.core _ m₀).mem a l]
  linarith only [mul_le_mul_of_nonneg_left h pg,v]

theorem near (i : Fin n) (x) (l : x ∈ T.X i e) :
    ‖S.Q (T.X i e) x-Y e‖ ≤ 201*S.d (T.X i e) := by
  have q := p.near _ m₀ i false
  rw [diam tag,contact] at q
  have a : T.label e false ∈ T.X i e := (p.outer _ m₀ i).left
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q (T.X i e) x)
    (S.Q (T.X i e) (T.label e false)) (Y e),q,Aspect.span (p.outer _ m₀ i).mem a l,
    S.positive_d _ (p.outer _ m₀ i).mem]

end
end Voronoi.PathLengths
