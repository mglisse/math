import Voronoi.Arbitrary.Signed

/-!
# Incidence multiplicity of a fixed pair away from the listed points
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem Common.blend (h : Common L T x) (sub : S ⊆ T) (ne : S.Nonempty)
    (a : Exact L S y) (b : Exact L S z)
    (same : ∀ i ∈ S, side (inner ℝ (L i).u (y-x)) = side (inner ℝ (L i).u (z-x)))
    (m : p ∈ segment ℝ y z) (out : Outside L T p) : Exact L S p := by
  obtain ⟨s,t,ps,pt,u,rfl⟩ := m
  have f (i) : inner ℝ (L i).u (s • y + t • z - x) =
      s * inner ℝ (L i).u (y-x) + t * inner ℝ (L i).u (z-x) := by
    have e : s • y + t • z - x = s • (y-x) + t • (z-x) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,u,one_smul]
    rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  apply Exact.of_ties ne
  · intro i hi j hj
    apply (foot_tie (h i (sub hi) j (sub hj))).mpr
    rw [f,f,signed_combo ps pt (same i hi),signed_combo ps pt (same j hj),
      (foot_tie (h i (sub hi) j (sub hj))).mp (a.tie hi hj),
      (foot_tie (h i (sub hi) j (sub hj))).mp (b.tie hi hj)]
  · intro i hi j hj
    by_cases q : j ∈ T
    · have e := h i (sub hi) j q
      rw [foot_compare e,f,f]
      exact projection_combo ps pt u (same i hi)
        ((foot_compare e).mp (a.strict hi hj)) ((foot_compare e).mp (b.strict hi hj))
    · exact out i (sub hi) j q

variable [Fintype α] {A : Finset (Cell L)}

theorem Common.cost (h : Common L T x) (e : Exact L T x)
    (sub : S ⊆ T) (ne : S.Nonempty)
    (g : ∀ C ∈ A, C.labels = S ∧ x ∈ closure C.part) : A.card ≤ 2^S.card := by
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (outside_near e)
  choose z m using fun C : A => mem_closure_iff_nhds.mp (g _ C.property).2 _
    (Metric.ball_mem_nhds x p)
  let code (C : A) (i : S) := side (inner ℝ (L i).u (z C - x))
  have w (C : A) : Exact L S (z C) := by
    rw [← (g _ C.property).1]
    exact C.val.exact_at (m C).2
  have inj : Function.Injective code := by
    intro C D u
    have f (i) (hi : i ∈ S) : side (inner ℝ (L i).u (z C - x)) =
        side (inner ℝ (L i).u (z D - x)) := congrFun u ⟨i,hi⟩
    have l := (convex_ball x r).segment_subset (m C).1 (m D).1
    have j := C.val.move (m C).2 (convex_segment (𝕜:=ℝ) (z C) (z D)).isPreconnected
      (left_mem_segment _ _ _) (by
        intro y my
        rw [(g _ C.property).1]
        exact h.blend sub ne (w C) (w D) f my (b (l my)))
    exact Subtype.ext (Cell.common (j (right_mem_segment _ _ _)) (m D).2)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using
    Fintype.card_le_of_injective code inj

omit [Fintype α] in
theorem Incident.cost (h : Incident L S x)
    (g : ∀ C ∈ A, C.labels = S ∧ x ∈ closure C.part) : A.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro C hc D hd
  obtain ⟨e,a⟩ := g C hc
  obtain ⟨f,b⟩ := g D hd
  exact Cell.common_limit a b (e.trans f.symm) (by rwa [e])

theorem pair_cost (n : S.card = 2) (sub : S ⊆ winners L x)
    (l : 3 ≤ mult L x) (u : ¬ Listed L x)
    (g : ∀ C ∈ A, C.labels = S ∧ x ∈ closure C.part) : A.card ≤ 4 := by
  rcases unlisted u l with h|⟨a,c⟩
  · have f := h.cost (exact_winners _ _) sub (card_pos.mp (by omega)) g
    rwa [n] at f
  · obtain ⟨i,j,d,e⟩ := card_eq_two.mp n
    have hi : i ∈ S := by rw [e]; simp
    have hj : j ∈ S := by rw [e]; simp
    obtain ⟨k,hk,q⟩ := Finset.not_subset.mp (show ¬ winners L x ⊆ S by
      intro b
      have m := Finset.card_le_card b
      unfold mult at l
      omega)
    have f : Incident L S x := by
      rw [e]
      exact pair_incident c (exact_winners _ _) (sub hi) (sub hj) d hk
        (fun z => q (z ▸ hi)) (fun z => q (z ▸ hj)) (a i (sub hi)) (a j (sub hj))
    exact (f.cost g).trans (by decide)

end Voronoi.Arbitrary
