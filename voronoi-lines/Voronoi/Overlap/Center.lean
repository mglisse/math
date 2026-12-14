import Voronoi.Overlap.Windows

/-!
# Choosing positions consistently on one fixed test
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop}
variable {D : Data α ι h}

/-- Keep each point strictly inside its interval whenever that interval
has nonempty interior. The alternatives let us detect a forced tie. -/
theorem center (L R : Finset ℝ) (sep : ∀ a ∈ L, ∀ b ∈ R, a ≤ b) :
    ∃ x : ℝ, (∀ a ∈ L, a ≤ x) ∧ (∀ b ∈ R, x ≤ b) ∧
      (∀ a ∈ L, x = a → x ∈ R) ∧ ∀ b ∈ R, x = b → x ∈ L := by
  by_cases l : L.Nonempty
  · let a := L.max' l
    have la : ∀ t ∈ L, t ≤ a := fun _ h => le_max' _ _ h
    by_cases r : R.Nonempty
    · let b := R.min' r
      have rb : ∀ t ∈ R, b ≤ t := fun _ h => min'_le _ _ h
      have ab : a ≤ b := sep _ (max'_mem _ l) _ (min'_mem _ r)
      refine ⟨(a+b)/2,fun t m => ?_,fun t m => ?_,fun t m e => ?_,fun t m e => ?_⟩
      · linarith only [la t m,ab]
      · linarith only [rb t m,ab]
      · rw [show (a+b)/2 = b by linarith only [la t m,ab,e]]
        exact min'_mem R r
      · rw [show (a+b)/2 = a by linarith only [rb t m,ab,e]]
        exact max'_mem L l
    refine ⟨a+1,fun t m => (la t m).trans (by linarith),fun _ m => (r ⟨_,m⟩).elim,
      fun t m h => ?_,fun _ m => (r ⟨_,m⟩).elim⟩
    linarith only [la t m,h]
  by_cases r : R.Nonempty
  · let b := R.min' r
    have rb : ∀ t ∈ R, b ≤ t := fun _ h => min'_le _ _ h
    refine ⟨b-1,fun _ m => (l ⟨_,m⟩).elim,fun t m => le_trans (by linarith) (rb t m),
      fun _ m => (l ⟨_,m⟩).elim,fun t m h => ?_⟩
    linarith only [rb t m,h]
  rw [not_nonempty_iff_eq_empty.mp l,not_nonempty_iff_eq_empty.mp r]
  exact ⟨0,by simp⟩

/-- All tests of at most four edges on this layer succeed. -/
def Local (D : Data α ι h) (v w : α → β) (T : Finset α) (i : ι) :=
  ∀ S ⊆ T, S.card ≤ 4 → ∃ z, Realizes D S i z ∧ Nested v S z ∧ Nested w S z

theorem Local.four (p : Local D v w T i) {a b c d : α}
    (ma : a ∈ T) (mb : b ∈ T) (mc : c ∈ T) (md : d ∈ T) :
    ∃ S : Finset α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
    ∃ z, Realizes D S i z ∧ Nested v S z ∧ Nested w S z := by
  let r : Four α := ((a,b),(c,d))
  exact ⟨r.list,r.mem.1,r.mem.2.1,r.mem.2.2.1,r.mem.2.2.2,
    p _ (r.sub ⟨ma,mb,mc,md⟩) r.card⟩

def lower (D : Data α ι h) (T : Finset α) (i : ι) (e : α) : Finset ℝ :=
  (T.filter (fun a => D.P i a e)).image (fun a => D.p i (a,e))

def upper (D : Data α ι h) (T : Finset α) (i : ι) (e : α) : Finset ℝ :=
  (T.filter (fun b => D.P i e b)).image (fun b => D.p i (e,b))

theorem Local.gap (p : Local D v w T i) (me : e ∈ T) :
    ∀ x ∈ lower D T i e, ∀ y ∈ upper D T i e, x ≤ y := by
  intro x hx y hy
  obtain ⟨a,l,rfl⟩ := mem_image.mp hx
  obtain ⟨ma,ae⟩ := mem_filter.mp l
  obtain ⟨b,r,rfl⟩ := mem_image.mp hy
  obtain ⟨mb,eb⟩ := mem_filter.mp r
  obtain ⟨S,la,m,rb,_,z,d,_⟩ := p.four ma me mb me
  exact (d.between la m ae).2.trans (d.between m rb eb).1

end
end Voronoi.Log.Cut.Overlap
