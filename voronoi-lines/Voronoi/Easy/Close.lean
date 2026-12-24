import Voronoi.Easy.Criterion

/-!
# Failure of the ruling test produces an easy face
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

omit [LinearOrder α] [Fintype α] in
theorem small_chords (i j k : α)
    (b : ¬Strong (L i) (L j) (L k) Y) (v : l = i ∨ l = j ∨ l = k) :
    chord L Y i l ≤ 5*max (chord L Y i j) ‖(L k).residual ((L i).foot Y)‖ := by
  let h := ‖(L k).residual ((L i).foot Y)‖
  let p := chord L Y i j
  have n : 0 ≤ p := dist_nonneg
  have left := le_max_left p h
  have right := le_max_right p h
  have x : |(L k).station ((L i).residual Y)| ≤ 4*p := by
    unfold p chord
    rw [dist_eq_norm]
    exact not_lt.mp b
  change _ ≤ 5*max p h
  rcases v with rfl|rfl|rfl
  · rw [chord,dist_self]; linarith
  · change p ≤ _
    linarith
  · exact (station _ _ _).trans (by change h + _ ≤ _; linarith)

def good (L : α → Site R3) (M : Finset (Finset α)) (X : Finset α → R3) :=
  (triples M).filter fun T => ∃ W ∈ M, T ⊆ W ∧ Simple L T (X W)

omit [Fintype α] in
theorem failure (w : W ∈ M) (l : e ∈ two W) (p : Few L W (X W) e.1 e.2)
    (b : ¬Ready L W e (X W)) : ∃ T ∈ good L M X, T ⊆ W := by
  unfold Ready at b
  push Not at b
  obtain ⟨k,h,a,c,v⟩ := b
  obtain ⟨i,j,z⟩ := mem_two.mp l
  let T : Finset α := {k,e.1,e.2}
  have sub : T ⊆ W := insert_subset h (insert_subset i (singleton_subset_iff.mpr j))
  have g : T ∈ triples M := mem_triples.mpr ⟨W,w,sub,by simp [T,a,c,z.ne]⟩
  have m : Few L T (X W) e.1 e.2 := fun _ x _ y ne => p _ (sub x) _ (sub y) ne
  refine ⟨T,mem_filter.mpr ⟨g,W,w,sub,near (k:=k) (by simp [T]) (by simp [T]) m ?_⟩,sub⟩
  intro l ml
  apply small_chords _ _ _ v
  simp only [T,mem_insert,mem_singleton] at ml
  tauto

end
end Voronoi.Easy
