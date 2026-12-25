import Voronoi.CoreTable.Relations

/-!
# Converting the annular test to actual travel lengths
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}

variable {R : Z → Annuli n (16*K)} {f : Z → Edge S}
variable {u₀ : Z → Time S} {X : Fin n → Z → Time S}

def witness (f : Z → Edge S) (u₀ : Z → Time S) (X : Fin n → Z → Time S) : Table S Z n :=
  ⟨labels ∘ f,mark S ∘ u₀,fun i => mark S ∘ X i⟩

structure Chosen (R : Z → Annuli n (16*K)) (f : Z → Edge S)
    (u₀ : Z → Time S) (X : Fin n → Z → Time S) : Prop where
  core : ∀ e, u₀ e ∈ pairs S (labels (f e))
  step : ∀ e i, X i e ∈ pairs S (labels (f e))
  near : ∀ e a, lengthAt (position S) (f e) (u₀ e) a ≤ (R e).core
  inside : ∀ e i a, lengthAt (position S) (f e) (X i e) a ∈
    Set.Icc ((R e).lo i) ((R e).hi i)

theorem choices (w : ∀ e : Z, Witnessed (position S) (pairs S) (R e) (f e)) :
    ∃ u₀ X, Chosen R f u₀ X := by
  choose v h l using fun e => (w e).1
  choose x u m using fun i e => (w e).2 i
  exact ⟨v,x,h,fun e i => u i e,l,fun e i => m i e⟩

theorem point_eq (f : Z → Edge S) (u₀ : Z → Time S) (X : Fin n → Z → Time S)
    (e : Z) (a : Bool) :
    (witness f u₀ X).data e a = point S (site (f e) a) (mark S (u₀ e)) := by
  cases a <;> rfl

theorem Chosen.close (w : Chosen R f u₀ X) (e : Z) (a : Bool) :
    dist ((witness f u₀ X).data e a) (refAt (f e) a) ≤ (R e).core := by
  rw [point_eq,← measured_at (w.core e)]
  exact w.near _ _

theorem Chosen.length (w : Chosen R f u₀ X) (s : ContactOrder.band S) (p : 1 ≤ K)
    (e : Z) (i : Fin n) (a : Bool) :
    (witness f u₀ X).t e i a ∈ Set.Icc ((R e).lo i/2) (6*(R e).hi i) := by
  have v := w.inside e i a
  rw [measured_at (w.step e i)] at v
  have sm : 2*(R e).core ≤ (R e).lo i := by
    linarith only [(R e).near i,(R e).core_pos,mul_le_mul_of_nonneg_right p (R e).core_pos.le]
  let P := point S (site (f e) a) (mark S (X i e))
  let Q := point S (site (f e) a) (mark S (u₀ e))
  let D := refAt (f e) a
  have l : dist Q D ≤ (R e).core := by
    have d := w.close e a
    rwa [point_eq] at d
  change dist P D ∈ _ at v
  obtain ⟨x,y⟩ := measured (real_pair (w.core e)) (real_pair (w.step e i)) (site (f e) a) s
  have r : (witness f u₀ X).label e a = site (f e) a := by cases a <;> rfl
  unfold Table.t Table.M
  rw [r]
  refine ⟨le_trans ?_ x,y.trans ?_⟩
  · change (R e).lo i/2 ≤ dist P Q
    linarith only [l,v.1,sm,dist_triangle P Q D]
  change 3*dist P Q ≤ 6*(R e).hi i
  linarith only [l,v.2,sm,(R e).valid i,(R e).core_pos,dist_triangle_right P Q D]

end
end Voronoi.CoreTable
