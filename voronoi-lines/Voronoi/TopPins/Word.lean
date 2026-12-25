import Voronoi.TopPins.Flip

/-!
# The endpoint and the sign of the preceding normal
-/

namespace Voronoi.TopPins

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

def Word (T : Table S Z n) (w : Finset S.label → S.label → S.label → ℝ)
    (P₀ : Stations.Data S.label) (Y : Z → R3) (H : ℝ)
    (e : Z) (i : Fin n) (u : Bool × Bool) :=
  (∀ j, H*dist (contact T i e u.1) (Y e) ≤ assigned T w j e) ∧
  P₀.code (T.X i e) (T.label e u.1) = u.2

theorem present (p : Tight T V E L D₁ w Y H) (P₀ : Stations.Data S.label)
    (m : e ∈ E) (i) : ∃ a, Word T w P₀ Y H e i a := by
  obtain ⟨a,q⟩ := p.stays e m i
  exact ⟨(a,P₀.code (T.X i e) (T.label e a)),fun j => by rw [dist_eq_norm]; exact q j,rfl⟩

theorem word_swap (sym : ∀ i x y, w i x y = w i y x)
    (h : Word T w P₀ Y H e i (true,τ)) :
    Word (swap T) w P₀ Y H e i (false,τ) :=
  ⟨fun j => (h.1 j).trans_eq (assigned_swap sym).symm,h.2⟩

theorem pick {v : Bool × Bool} {j : Fin b} (h : Word T w P₀ Y H e (t j) v) :
    Word (T.pick t) w P₀ Y H e j v := ⟨fun i => h.1 (t i),h.2⟩

end
end Voronoi.TopPins
