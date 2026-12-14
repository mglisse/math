import Voronoi.Arbitrary.Arcs

/-!
# A plane drawing for any finite set of incidences
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Frame

theorem avoid_planes (A : Finset R3) (nz : ∀ a ∈ A, a ≠ 0) :
    ∃ v : R3, v ≠ 0 ∧ ∀ a ∈ A, inner ℝ v a ≠ 0 := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨Frame.euclidean.N,norm_ne_zero_iff.mp (Frame.euclidean.normN.trans_ne one_ne_zero),
      by simp⟩
  | @insert a A _ ih =>
    obtain ⟨v,q,h⟩ := ih (fun z hz => nz _ (mem_insert_of_mem hz))
    by_cases b : inner ℝ v a = 0
    · have e : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ A, inner ℝ (v+t • a) z ≠ 0 := by
        refine A.eventually_all.mpr ?_
        intro z hz
        have c : Continuous (fun t : ℝ => inner ℝ (v+t • a) z) := by fun_prop
        exact (c.continuousAt (x:=0)).eventually (isOpen_ne.eventually_mem
          (by simpa only [zero_smul,add_zero] using h z hz))
      obtain ⟨t,g,p⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
      have u : inner ℝ (v+t • a) a ≠ 0 := by
        rw [inner_add_left,b,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq]
        exact mul_ne_zero (show 0 < t from p).ne'
          (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz _ (mem_insert_self _ _))))
      refine ⟨v+t • a,fun f => u (by rw [f,inner_zero_left]),?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact u
      · exact g z m
    · refine ⟨v,q,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact b
      · exact h z m

theorem avoid_chords {β : Type} (A : Finset β) (w z : β → R3) :
    ∃ f : Frame R3, ∀ i ∈ A, ∀ s : ℝ, direction (chord (w i) (z i) s) ≠ f.N := by
  choose v q a b using fun i => common_normal (w i) (z i)
  obtain ⟨u,n,h⟩ := avoid_planes (A.image v) (by
    rintro _ m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact q i)
  obtain ⟨f,e⟩ := Frame.euclidean.vertical (dir_unit (norm_pos_iff.mpr n))
  refine ⟨f,?_⟩
  intro i hi s r
  have g : inner ℝ (direction u) (v i) ≠ 0 := by
    rw [direction,real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr n)) (h _ (mem_image_of_mem v hi))
  apply g
  rw [← e,← r,direction,chord,real_inner_smul_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,a,b]
  ring

variable [Fintype α] {Z : Rep α → R3} {Y : Finset R3}

structure Drawing (L : α → Site R3) (x : R3) (t : ℝ) (Y : Finset R3) where
  place : Rep α → ℂ
  hub : R3 → ℂ
  arc : R3 → α → Set ℂ
  path : ∀ y ∈ Y, ∀ i, Spoke L x t y i → JoinedIn (arc y i) (hub y) (place (key L x y i))
  apart : ∀ y ∈ Y, ∀ z ∈ Y, ∀ i j, Spoke L x t y i → Spoke L x t z j →
    y ≠ z → key L x y i ≠ key L x z j → Disjoint (arc y i) (arc z j)

theorem Link.drawing [Nonempty α] (l : Link L x t Z) (Y : Finset R3) :
    Nonempty (Drawing L x t Y) := by
  let A := Y ×ˢ (Finset.univ : Finset α)
  obtain ⟨f,e⟩ := avoid_chords A (fun p => direction (p.1-x)) (fun p => Z (key L x p.1 p.2))
  let F := Complex.equivRealProdCLM.symm ∘ f.stereo
  have sub (y) (hy : y ∈ Y) (i) (m : Spoke L x t y i) :
      trace L x Z y i ⊆ {v | ‖v‖ = 1 ∧ v ≠ f.N} := by
    rintro _ ⟨s,a,rfl⟩
    exact ⟨m.sphere_ray l a,e (y,i) (mem_product.mpr ⟨hy,mem_univ _⟩) s⟩
  refine ⟨F ∘ Z,fun y => F (direction (y-x)),fun y i => F '' trace L x Z y i,?_,?_⟩
  · intro y hy i m
    exact (m.path l).map_continuousOn (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (f.stereo_cont.mono (sub y hy i m)))
  · intro y hy z hz i j a b n u
    apply Set.disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,q⟩
    have r := sub y hy i a hv
    have s := sub z hz j b hw
    have wv := f.stereo_inj s.1 s.2 r.1 r.2 (Complex.equivRealProdCLM.symm.injective q)
    exact Set.disjoint_left.mp (a.apart l b n u) hv (wv ▸ hw)

theorem links (c : Allowance (Fintype.card α) d G) (lines : Distinct L) (x : R3) :
    ∃ t Z, Link L x t Z := by
  obtain ⟨t,u,Z,v⟩ := ((slices c lines x).and (aims (exact_winners L x).tied lines)).exists
  exact ⟨t,Z,u,v⟩

end Voronoi.Arbitrary
