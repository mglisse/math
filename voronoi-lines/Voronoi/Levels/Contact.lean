import Voronoi.Arbitrary.Noncontinuing

/-!
# A larger winning set along an equality curve
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α]

/-- At the end of an interval of exact victory, some other label also wins. -/
theorem contact {D : Set ℝ} {Y : ℝ → R3} (ne : U.Nonempty) (conn : IsPreconnected D)
    (c : ContinuousOn Y D) (tie : ∀ t ∈ D, Y t ∈ ties L U) (l : s ∈ D) (r : t ∈ D)
    (win : Exact L U (Y s)) (loss : ¬ Weak L U (Y t)) :
    ∃ a ∈ D, U ⊂ winners L (Y a) := by
  by_contra! h
  let P (a : ℝ) := Weak L U (Y a)
  have f (a) (ha : a ∈ D) : ∀ᶠ b in 𝓝[D] a, P a ↔ P b := by
    by_cases w : Weak L U (Y a)
    · have eq : U = winners L (Y a) := by
        by_contra v
        exact h a ha (Finset.ssubset_iff_subset_ne.mpr ⟨w.subset (exact_winners _ _),v⟩)
      have e : Exact L U (Y a) := eq.symm ▸ exact_winners L (Y a)
      filter_upwards [self_mem_nhdsWithin,(c a ha).eventually (outside_near e)] with b m g
      exact iff_of_true w (Exact.of_ties ne (tie b m) g).weak
    · have m := w
      unfold Weak at m
      push Not at m
      obtain ⟨i,hi,j,e⟩ := m
      filter_upwards [(c a ha).eventually ((score_cont (L i)).continuousAt.eventually_lt
        (score_cont (L j)).continuousAt e)] with b g
      exact iff_of_false w (fun v => g.not_ge (v i hi j))
  exact loss ((conn.induction₂ (fun a b => P a ↔ P b) f
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) l r).mp win.weak)

/-- Keep track of the three prescribed labels. The fourth label at
the new vertex can be any other member of the retained sample. -/
def Reached (B : α → Site R3) (V U : Finset α) (W : Set R3) :=
  ∃ z ∈ W, inside V U ⊂ winners (sample B V) z

omit [Fintype α] in
theorem reach_contact {W : Set R3} {Y : ℝ → R3} (ne : U.Nonempty)
    (eq : V ∩ S = U) (l : s ∈ Set.Icc (-r) r) (r₀ : (0:ℝ) ∈ Set.Icc (-r) r)
    (h : ∀ u ∈ Set.Icc (-r) r, Y u ∈ ties B U ∧ Y u ∈ W ∧ ContinuousAt Y u)
    (win : Outside B S (Y s)) (hi : i ∈ V) (hj : j ∈ U) (loss : diff B i j (Y 0) < 0) :
    Reached B V U W := by
  have sub : U ⊆ V := eq ▸ inter_subset_left
  have e := sample_exact ne eq (h _ l).1 win
  have z : ¬ Weak (sample B V) (inside V U) (Y 0) := by
    intro w
    have g : (B i).score (Y 0) ≤ (B j).score (Y 0) :=
      w ⟨j,sub hj⟩ (inside_mem.mpr hj) ⟨i,hi⟩
    simp only [diff,Site.sqDist,Site.distance] at loss
    linarith only [g,loss]
  have p (u) (m : u ∈ Set.Icc (-r) r) : Y u ∈ ties (sample B V) (inside V U) :=
    fun a ha b hb => (h u m).1 _ (inside_mem.mp ha) _ (inside_mem.mp hb)
  obtain ⟨u,hu,b⟩ := contact ⟨⟨j,sub hj⟩,inside_mem.mpr hj⟩ isPreconnected_Icc
    (fun u m => (h u m).2.2.continuousWithinAt) p l r₀ e z
  exact ⟨_,(h u hu).2.1,b⟩

end Voronoi.Levels
