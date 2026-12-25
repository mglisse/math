import Voronoi.TurnStars.Second

/-!
# The turn resolves both contacts and every local shift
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

namespace Run

variable (p : Run T V E L w s g G δ)
include p

theorem resolves (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i)
    (v : dist (contact T (f i) e false) O ≤ 3*error T δ e (f i) l) :
    BoxAngles.Resolves S (T.X l e) (T.X (f i) e) (T.l e).1 (T.l e).2 O (10*δ) := by
  intro x u
  have b : dist (S.Q (T.X (f i) e) x) O ≤ 10*error T δ e (f i) l := by
    rcases u with rfl|rfl
    · change dist (contact T (f i) e false) O ≤ _
      linarith only [v,p.error_pos h m r i]
    change dist (contact T (f i) e true) O ≤ _
    apply (dist_triangle _ (contact T (f i) e false) _).trans
    linarith only [v,p.error_pos h m r i,p.chord h m r i]
  apply (inv_mul_le_iff₀ (p.rad m (f i))).mpr
  unfold error at b
  change _ ≤ radius T (f i) e * (10*δ*change T e (f i) l)
  linarith only [b]

theorem pivot (h : Sizes g G K A δ) (r : ∀ e ∈ E, Ranges s V E e K l k' f) :
    AngularRows.Pivot (SmallTurns.traced T l f) V E L A (10*δ) := by
  refine ⟨⟨p.copies,fun _ m => p.outer _ m l,fun _ m i => p.outer _ m (f i)⟩,?_,?_,?_,?_,?_⟩
  · intro e m i
    refine ⟨p.outer _ m l,p.outer _ m (f i),p.positive m (r _ m) i,?_⟩
    exact (p.cap _ m _ _).trans (by linarith only [h.pos])
  · intro a e m z u eq i
    exact p.poles h m u eq (r _ m) i
  · intro a e m z u eq i j lt
    exact p.later h m u eq (r _ m) lt
  · intro e m i
    exact p.resolves h m (r _ m) i (p.own h m (r _ m) i)
  intro e m
  refine ⟨T.C e,p.core _ m,p.short _ m,?_⟩
  intro a z u eq i
  exact p.resolves h u (r _ u) i (p.inward h u m eq.symm (r _ u) i)

end Run

end
end Voronoi.TurnStars
