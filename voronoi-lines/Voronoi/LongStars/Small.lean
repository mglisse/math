import Voronoi.LongStars.Plan

/-!
# Choosing the direction cap last
-/

namespace Voronoi.LongStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {f : Frame R3}
variable {w : Finset S.label → ℝ} {code : Finset S.label → S.label → Bool}
variable {g : Chords.RayGrid} {P₀ : S.label × S.label → Prop}
variable {p : Setup d c R ε}
variable {a₀ t₁ : Finset S.label → ℝ}

theorem enough (p : Setup d c R ε) (b : PinnedRadii.Boost c B A K R D 1000000)
    (e : 0 < ε) (a : ε ≤ c^2/10000) :
    ∃ z : ℝ, 0 < z ∧ ∀ {ξ}, ξ ≤ z → Settings p B A K D ξ := by
  let z := min (min (1/1000000000) p.δ) (min (c/(20*B)) (c/804))
  have pos := p.pos
  have pc := b.pc
  have pb := b.pb
  refine ⟨z,by unfold z; positivity,?_⟩
  intro ξ h
  obtain ⟨⟨t,l⟩,s,v⟩ := show (ξ ≤ 1/1000000000 ∧ ξ ≤ p.δ) ∧ ξ ≤ c/(20*B) ∧ ξ ≤ c/804 by
    exact ⟨le_min_iff.mp (le_min_iff.mp h).1,le_min_iff.mp (le_min_iff.mp h).2⟩
  exact ⟨b,e,a,by linarith only [t],l,(le_div_iff₀' (by positivity : 0 < 20*B)).mp s,
    by linarith only [v]⟩

theorem isolated (s : Settings p B A K D ξ) (g₀ : Paths.Group S ξ 0 a₀ t₁)
    (u : ∀ ⦃i x y⦄, S.Hit i x y → 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) :
    Eligible S c B ε (fun _ => True) := by
  have m : Chords.Geometry c 1 B S := ⟨s.limits g₀,u⟩
  intro i x y h _ O
  exact ((s.inputs g₀).shift O).isolated (m.shift O) ⟨h.mem,h.left,h.right,h.ne⟩

end
end Voronoi.LongStars
