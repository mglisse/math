import Voronoi.Arbitrary.Crossing

/-!
# Counting simultaneous quartet witnesses in disjoint neighborhoods
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

/-- Pairwise disjoint neighborhoods for any finite list of centers. -/
def patch (A : Finset R3) (x : R3) :=
  {z | ‖z‖ ≤ ‖x‖+1 ∧ ∀ y ∈ A, x ≠ y → dist z x < dist z y}

theorem patch_near (A : Finset R3) (x : R3) : patch A x ∈ 𝓝 x := by
  apply eventually_mem_set.mp
  unfold patch
  simp only [Set.mem_setOf_eq]
  refine Eventually.and ?_ (A.eventually_all.mpr fun y _ => ?_)
  · exact (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one ‖x‖)).mono fun _ e => e.le
  by_cases b : x = y
  · exact Eventually.of_forall fun _ h => (h b).elim
  have f : dist x x < dist x y := by simpa using dist_pos.mpr b
  exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt
    (continuous_id.dist continuous_const).continuousAt f).mono fun _ e _ => e

theorem patch_eq {A : Finset R3} (a : x ∈ A) (b : y ∈ A)
    (h : z ∈ patch A x) (g : z ∈ patch A y) : x = y := by
  by_contra e
  exact (h.2 y b e).not_ge (g.2 x a (Ne.symm e)).le

def Quartet (L : α → Site R3) (V : Finset α) (W : Set R3) (w : α → R3) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L w t),
    ∃ S : Finset V, S.card = 4 ∧ ∃ y ∈ W, Exact (sample B V) S y

theorem Cross.quartet {W : Set R3} {a : Fin 7} {w : α → R3} (h : Cross L T U W i a)
    (n : U.card = 3) (m : i ∉ U) (e : V ∩ T = insert i U) (f : ∀ j ∈ U, w j = 0)
    (g : w i = drive a) : Quartet L V W w := by
  have sub : insert i U ⊆ V := e ▸ inter_subset_left
  filter_upwards [h w f g] with t b
  filter_upwards [b] with B v
  obtain ⟨y,hy,q,o⟩ := v
  exact ⟨inside V (insert i U),by rw [inside_card sub,card_insert_of_notMem m,n],y,hy,
    sample_exact (insert_nonempty _ _) e q o⟩

/-- A preliminary motion tending to the input is allowed. -/
theorem NearCost.after (c : NearCost L d) (V : Finset α) (R : ℝ)
    {w : α → R3} {P : (α → Site R3) → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L w t), P B) :
    ∃ B, Generic (sample B V) ∧ P B ∧
      (V.Nonempty → Inside (sample B V) R (d * V.card^2)) := by
  have a := c (ι:=↥V) ⟨Subtype.val,Subtype.val_injective⟩ R
  obtain ⟨_,u,v⟩ := (h.and ((travel_near L w).eventually a.eventually_nhds)).exists
  obtain ⟨B,g,b,z⟩ := sample_generic V (u.and v)
  refine ⟨B,g,b,fun p => ?_⟩
  simpa only [Fintype.card_coe] using z (by simpa using card_pos.mpr p) g

theorem NearCost.quartets {A P : Finset R3} {w : α → R3} (c : NearCost L d)
    (sub : A ⊆ P)
    (h : ∀ x ∈ A, Quartet L V (patch P x) w) : A.card ≤ d * V.card^2 := by
  have joint : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L w t),
      ∀ x ∈ A, ∃ S : Finset V, S.card = 4 ∧ ∃ y ∈ patch P x, Exact (sample B V) S y := by
    simp_rw [A.eventually_all]
    exact h
  obtain ⟨B,g,e,v⟩ := c.after V (extent P) joint
  by_cases a : A.Nonempty
  · obtain ⟨x,hx⟩ := a
    obtain ⟨S,hS,_⟩ := e x hx
    have ne : V.Nonempty := by
      have m := card_le_univ S
      rw [Fintype.card_coe] at m
      exact card_pos.mp (by omega)
    have has (x) (m : x ∈ A) : ∃ C : Cell (sample B V),
        C.labels.card = 4 ∧ ∃ y ∈ patch P x, y ∈ C.part := by
      obtain ⟨_,b,y,hy,f⟩ := e x m
      exact ⟨Cell.of_win f,b,y,hy,f.mem⟩
    haveI : Nonempty (Cell (sample B V)) := ⟨(has x hx).choose⟩
    choose! C size hit using has
    refine le_trans (Finset.card_le_card_of_injOn C ?_ ?_) (v ne).four
    · intro z hz
      obtain ⟨y,u,m⟩ := hit z hz
      exact mem_filter.mpr ⟨mem_univ _,size z hz,y,m,u.1.trans (extent_le (sub hz))⟩
    intro i hi j hj eq
    obtain ⟨y,hy,q⟩ := hit i hi
    obtain ⟨z,hz,r⟩ := hit j hj
    rw [← eq] at r
    exact patch_eq (sub hi) (sub hj) hy ((Cell.generic_four g (size _ hi) q r) ▸ hz)
  · simp [Finset.not_nonempty_iff_eq_empty.mp a]

end Voronoi.Arbitrary
