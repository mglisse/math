import Voronoi.Tandem.Rate

/-!
# A transverse test with a spatial test in each final group
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

variable [MetricSpace E] [MetricSpace F]

structure Plan (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ)
    (F : Type) [MetricSpace F] (a b m : ℕ) (R J : ℝ) (f : ℕ → ℕ) (L : ℕ) : Prop where
  task : Tasks S T w (fun _ => True) (levels S.n) a f R
  leaf : ∀ I (u : I ⊆ S.M) (Z : R3), OneBand I w →
    (∀ i ∈ I, ∀ x ∈ i, dist (T (S.Q i x)) (T Z) ≤ 2*w i) →
    Draw F b J L m (S.within I u)

theorem Plan.sub (p : Plan S T w F a b m R J f L) {I} (u : I ⊆ S.M) :
    Plan (S.within I u) T w F a b m R J f L :=
  ⟨p.task.sub u,fun _ e => p.leaf _ (e.trans u)⟩

def gap (R : ℝ) := 4000*max 1 R+1

theorem large (R : ℝ) : 2 ≤ gap R := by
  unfold gap
  linarith only [le_max_left 1 R]

end
end Voronoi.Tandem
