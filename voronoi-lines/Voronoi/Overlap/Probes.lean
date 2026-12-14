import Voronoi.Overlap.Five

/-!
# Reversing the tests or exchanging the two endpoint classes
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop} {u : ι → Group h}

/-- The drawing may change when the test set changes. Only the
windows and comparison tournament are shared across tests. -/
def Probes (M : ι → Measure β h) (P : ι → α → α → Prop) (v w : α → β)
    (E : Finset α) (W : Finset ι) (k : ℕ) :=
  ∀ S ⊆ E, S.card ≤ 6 → ∀ U ⊆ W, k < U.card →
    ∃ i ∈ U, ∃ T z, Fit (M i) v w S T z ∧
      ∀ e ∈ S, ∀ f ∈ S, P i e f → z e < z f

theorem Probes.mono (a : Probes M P v w E W k) (s : F ⊆ E) (l : U ⊆ W) :
    Probes M P v w F U k :=
  fun _ r n _ t => a _ (r.trans s) n _ (t.trans l)

theorem Probes.swap (a : Probes M P v w E W k) :
    Probes (fun i => (M i).swap) P w v E W k := by
  intro S s small U l big
  obtain ⟨i,m,T,z,p,r⟩ := a _ s small _ l big
  exact ⟨i,m,T,z,p.swap,r⟩

theorem Probes.rev (a : Probes M P v w E W k) :
    Probes (fun i => (M i).rev) (fun i e f => P i f e) v w E W k := by
  intro S s small U l big
  obtain ⟨i,m,T,z,p,r⟩ := a _ s small _ l big
  exact ⟨i,m,T,_,p.rev,fun e he f hf c => neg_lt_neg (r f hf e he c)⟩

theorem restricted (s : SimplePair v w E) (sub : S ⊆ E) : SimplePair v w S :=
  fun _ _ he hf => s (sub he) (sub hf)

theorem reverse (t : Tournament P) : Tournament (fun i e f => P i f e) where
  diff i e f u := (t.diff i f e u).symm
  reverse i e f d := t.reverse i f e d.symm

theorem Probes.same (p : Probes M P v w E U k) (s : SimplePair v w E)
    (big : k < U.card) (through : ∀ e ∈ E, ∀ i ∈ U,
      ((M i).L (v e)).within ((M i).R (w e))) (me : e ∈ E) (mf : f ∈ E)
    (eq : v e = v f) : e = f := by
  have sub : ({e,f} : Finset α) ⊆ E :=
    insert_subset me (singleton_subset_iff.mpr mf)
  obtain ⟨i,m,T,z,b,_⟩ := p _ sub (card_le_two.trans (by decide)) _ Subset.rfl big
  exact b.same (restricted s sub) (by simp) (by simp) eq
    (through _ me i m) (through _ mf i m)

def Earlier (P : ι → α → α → Prop) (w : α → β) (E : Finset α) (e : α) (U : Finset ι) :=
  ∃ x ∈ E, w x = w e ∧ ∀ i ∈ U, P i x e

/-- Order three edges only after choosing the common layer. -/
theorem sort_three (z : α → ℝ) (ne : z e ≠ z f) (nf : z e ≠ z g) (ng : z f ≠ z g) :
    ∃ a b c, a ∈ ({e,f,g} : Finset α) ∧ b ∈ ({e,f,g} : Finset α) ∧
      c ∈ ({e,f,g} : Finset α) ∧ z a < z b ∧ z b < z c := by
  by_cases ef : z e < z f
  · by_cases fg : z f < z g
    · exact ⟨e,f,g,by simp,by simp,by simp,ef,fg⟩
    by_cases eg : z e < z g
    · exact ⟨e,g,f,by simp,by simp,by simp,eg,lt_of_le_of_ne (not_lt.mp fg) ng.symm⟩
    exact ⟨g,e,f,by simp,by simp,by simp,lt_of_le_of_ne (not_lt.mp eg) nf.symm,ef⟩
  have fe := lt_of_le_of_ne (not_lt.mp ef) ne.symm
  by_cases eg : z e < z g
  · exact ⟨f,e,g,by simp,by simp,by simp,fe,eg⟩
  have ge := lt_of_le_of_ne (not_lt.mp eg) nf.symm
  by_cases fg : z f < z g
  · exact ⟨f,g,e,by simp,by simp,by simp,fg,ge⟩
  exact ⟨g,f,e,by simp,by simp,by simp,lt_of_le_of_ne (not_lt.mp fg) ng.symm,fe⟩

end
end Voronoi.Log.Cut.Overlap
