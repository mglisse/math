import Voronoi.TurnStars.Pivot

/-!
# A local graph test for monotone turns
-/

namespace Voronoi.TurnStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StarAnnuli
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin n → Z → ℝ}
variable {g : ℝ} {f : Fin b → Fin n} {k' : Fin n}

theorem sizes (a : 0 < g) (p : 0 < δ) (A : ℝ) :
    ∃ G K, Sizes g G K A δ := by
  let G := max 2 (4/(g*δ))
  let K := max 1 (max (A/g) (max (2/(g*δ)) (4/(g*g*δ))))
  have m : max (A/g) (max (2/(g*δ)) (4/(g*g*δ))) ≤ K := le_max_right ..
  have r := (le_max_right ..).trans m
  refine ⟨G,K,p,le_max_left ..,le_max_left ..,?_,
    (div_le_iff₀ a).mp ((le_max_left ..).trans m),?_,?_⟩
  · have h : 4/(g*δ) ≤ G := le_max_right ..
    linarith only [(div_le_iff₀ (mul_pos a p)).mp h]
  · have h : 2/(g*δ) ≤ K := (le_max_left ..).trans r
    linarith only [(div_le_iff₀ (mul_pos a p)).mp h]
  have h : 4/(g*g*δ) ≤ K := (le_max_right ..).trans r
  linarith only [(div_le_iff₀ (mul_pos (mul_pos a a) p)).mp h]

def Test (d b J : ℕ) (g G δ : ℝ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
    {L n : ℕ} {T : Table S Z n} {w : Finset S.label → ℝ} {s : Fin n → Z → ℝ},
    Run T V E L w s g G δ → b ≤ n → ThinAt V E (J*L)

/-- Decrease of one scalar on incident edges suffices. The rows can
have arbitrary diameters, and the second contacts need no pinning. -/
theorem graph :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ g : ℝ}, 0 < δ → δ ≤ δ₀ → 0 < g →
      ∃ G : ℝ, 2 ≤ G ∧ ∀ d, ∃ b J, 0 < b ∧ Test d b J g G δ := by
  obtain ⟨c,u,v⟩ := AngularRows.pivot
  refine ⟨c/10,by positivity,?_⟩
  intro δ g p h a
  obtain ⟨A,_,test⟩ := v (10*δ) (by positivity) (by linarith only [h])
  obtain ⟨G,K,t⟩ := sizes a p A
  refine ⟨G,t.high,?_⟩
  intro d
  obtain ⟨b,J,_,r⟩ := test d
  obtain ⟨m,C,l,reduce⟩ := StarAnnuli.cover b t.large
  refine ⟨m,C*J,l,?_⟩
  intro S Z β E V L n T w s q many
  rw [mul_assoc]
  apply reduce q.falling many
  intro F sub i j f good
  exact r le_rfl le_rfl ((q.sub sub).pivot t good)

end
end Voronoi.TurnStars
