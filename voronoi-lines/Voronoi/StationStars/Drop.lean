import Voronoi.StationStars.Local

/-!
# Dropping the exceptions before sampling
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

variable {T' : Table S Z (n*9+1)}

def sample (n : ℕ) : Fin n ↪o Fin (n*9+1) :=
  OrderEmbedding.ofStrictMono Stations.Series.start fun _ _ h =>
    (Stations.Series.first _).trans_le
      ((Stations.Series.test _).monotone (show (0:Fin 8) ≤ 7 by decide) |>.trans
        (Stations.Series.last h).le)

def Clear (T : Table S Z (n*9+1)) (V : Bool → Z → β) (E : Finset Z) (f : Frame R3) :=
  ∀ r, ∀ e ∈ E, ∀ z ∈ E, V true e = V true z →
    read T f (Stations.Series.test r 7) z ≤ read T f (Stations.Series.test r 0) e

theorem drop (q : Seen T' V E L)
    (test : ∀ i, Around (T'.pick (Stations.Series.test i)) V E L f)
    (pay : ∀ F ⊆ E, Clear T' V F f → ThinAt V F (J*L)) :
    ThinAt V E ((n+1)*((J+1)*L)) := by
  let P (i) := Bad (T'.pick (Stations.Series.test i)) V E f
  let Q : Option (Fin n) → Z → Prop
    | none => fun e => ∀ i, ¬P i e
    | some i => P i
  let U (i) := E.filter (Q i)
  have sub (i) : U i ⊆ E := filter_subset _ _
  have mem (i e) : e ∈ U i ↔ e ∈ E ∧ Q i e := mem_filter
  have size : (univ : Finset (Option (Fin n))).card = n+1 := by simp
  rw [← size]
  refine Thin.cover U (fun i _ => sub i) ?_ ?_
  · intro e m
    by_cases h : ∃ i, P i e
    · obtain ⟨i,u⟩ := h
      exact ⟨some i,mem_univ _,mem_filter.mpr ⟨m,u⟩⟩
    exact ⟨none,mem_univ _,(mem none e).mpr ⟨m,not_exists.mp h⟩⟩
  intro i _
  cases i with
  | none =>
    apply Thin.mono (pay _ (sub none) ?_) (Nat.mul_le_mul_right _ (Nat.le_succ J))
    intro r e m z u h
    exact le_of_not_gt fun t =>
      ((mem none z).mp u).2 r ⟨e,((mem none e).mp m).1,h.symm,t⟩
  | some i =>
    exact Thin.mono ((test i).paid (q.pick _)) (by rw [add_mul,one_mul]; omega)

end
end Voronoi.StationStars
