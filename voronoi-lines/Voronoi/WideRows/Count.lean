import Voronoi.WideRows.Price

/-!
# Large relative diameter costs one exponential per supporting pair
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

open Towers

/-- At each witness the diameter of all the contacts is at least a
fixed fraction of the radius. The radii, locations and directions at
different witnesses may vary arbitrarily. -/
theorem per_pair (H : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ M : Finset (Finset α),
      (∀ i ∈ M, i.card = k+2 ∧ ∃ X, Exact A i X ∧ ∃ x ∈ i,
        ‖X-(A x).foot X‖ ≤ H*Metric.diam ((fun j => (A j).foot X) '' (i : Set α))) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := DiameterBand.count (samples none H)
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap M t
  refine c n a l A sk k pk cap M ?_
  let Q := fun i : Finset α => fun X : R3 => fun d : ℝ => ∃ x ∈ i, ‖X-(A x).foot X‖ ≤ H*d
  have h (i) (m : i ∈ M) : i.card = k+2 ∧ ∃ X r d, Mark A i X r d ∧ Q i X d := by
    obtain ⟨s,X,b,x,hx,v⟩ := t i m
    obtain ⟨r,d,g⟩ := Leads.mark (χ:=none) b (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    rw [Aspect.diameter g] at v
    exact ⟨s,X,r,d,g,x,hx,v⟩
  obtain ⟨U,sub,many,y,w⟩ := Short.color_marks (Q:=Q) sk cap h
  refine ⟨U,sub,many,y,?_⟩
  intro i m
  obtain ⟨x,hx,v⟩ := w _ m
  exact ((y.mark i m).radius _ hx).symm.le.trans v

end
end Voronoi.WideRows
