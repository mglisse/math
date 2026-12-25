import Voronoi.RadialKeys.Degree

/-!
# A local test at a variable diameter
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

variable {x y : ℕ → ℕ}

theorem estimate (d L : ℕ) (a : 0 < η) (b : η ≤ 1) (g : 1 ≤ G)
    (u : Rate .height 0 x) (v : Rate .height 1 y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ f t, Rate .height 0 f ∧ Rate .height 1 t ∧
      ∀ h (S : Sample R3 (some d)) (w : Finset S.label → ℝ),
        (∀ i ∈ S.M, S.d i ≤ w i) → ShortTest S w h L (x h) (y h) G →
          ∃ p, Keys S w η (4000/η) p ∧ Test S.M p h L (f h) (t h) K := by
  obtain ⟨ε,cfg,r⟩ := RadialMoves.estimate
  obtain ⟨z,j,l,m,run⟩ := r d L
  let G' := max G (1/ε)
  have ug : G ≤ G' := le_max_left ..
  have gg := g.trans ug
  have large : 1 ≤ ε*G' := (div_le_iff₀' cfg).mp (le_max_right ..)
  have per : 1 ≤ 4000/η := (le_div_iff₀ a).mpr (by linarith only [b])
  have pk := (jump per le_rfl gg).2
  refine ⟨1000*(4000/η)*G',by linarith only [pk],_,_,(Rate.const 2).mul (poly u l),
    single u l v m,?_⟩
  intro h S w high check
  obtain ⟨p,key⟩ := keys high a b
  refine ⟨p,key,test key gg le_rfl large ?_ ?_⟩
  · intro Z β _ n T V E Y size q many
    exact check size (q.weaken ug) many
  intro Z β _ n T V E Y size q many
  exact run h size q many

end
end Voronoi.RadialKeys
