import Voronoi.Arbitrary.Tags

/-!
# Isolated ties and full rank at four winners
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

def Isolated (W : Set R3) (x : R3) := ∀ᶠ y in 𝓝 x, y ∈ W → y = x

variable {W A : Set R3}

theorem Isolated.eq_of_pre (h : Isolated W x) (pre : IsPreconnected A)
    (sub : A ⊆ W) (hx : x ∈ A) (hy : y ∈ A) : y = x := by
  have g (z) (_ : z ∈ A) : ∀ᶠ u in 𝓝[A] z, z = x ↔ u = x := by
    by_cases b : z = x
    · subst z
      apply eventually_nhdsWithin_iff.mpr
      exact h.mono fun _ e m => iff_of_true rfl (e (sub m))
    · have l : ∀ᶠ u in 𝓝 z, u ≠ x := isOpen_ne.mem_nhds b
      exact (l.filter_mono nhdsWithin_le_nhds).mono fun _ e => iff_of_false b e
  exact (pre.induction₂ (fun z u => z = x ↔ u = x) g (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy).mp rfl

theorem Isolated.eq_of_joined (h : Isolated W x) (j : JoinedIn W x y) : y = x := by
  refine h.eq_of_pre (isPreconnected_range j.somePath.continuous) ?_
    ⟨0,j.somePath.source⟩ ⟨1,j.somePath.target⟩
  rintro _ ⟨t,rfl⟩
  exact j.somePath_mem t

theorem Isolated.card_le (e : Taggable d W) {Y : Finset R3}
    (h : ∀ x ∈ Y, x ∈ W ∧ Isolated W x) : Y.card ≤ d := by
  obtain ⟨f,g⟩ := e
  have l : Set.InjOn f Y := by
    intro x hx y hy k
    exact ((h x hx).2.eq_of_joined (g x y (h x hx).1 (h y hy).1 k)).symm
  simpa using Finset.card_le_card_of_injOn f (s:=Y) (t:=Finset.univ)
    (fun _ _ => mem_univ _) l

theorem regular_four (q : Regular L T x) (n : T.card = 4)
    (h : ∀ i ∈ T, ∀ j ∈ T, inner ℝ ((L i).foot x - (L j).foot x) v = 0) : v = 0 := by
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,onto,f⟩ := q.affine_map ne
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod,n]) (f:=A)).mpr onto
  obtain ⟨i,hi⟩ := ne
  have m : A (v,-inner ℝ ((L i).foot x) v) = A 0 := by
    funext j
    rw [f,map_zero]
    simpa [inner_sub_left,← sub_eq_add_neg] using h j j.property i hi
  exact congrArg Prod.fst (inj m)

theorem isolated_four (q : Regular L T x) (e : x ∈ ties L T) (n : T.card = 4) :
    Isolated (ties L T) x := by
  obtain ⟨f,h,c⟩ := q.chart
  filter_upwards [f.open_source.mem_nhds h] with y m g
  apply f.injOn m h
  apply sub_eq_zero.mp
  apply regular_four q n
  intro i hi j hj
  rw [inner_sub_right,← c _ hi _ hj,← c _ hi _ hj,g _ hi _ hj,e _ hi _ hj]
  ring

theorem Cell.generic_four {C : Cell L} (g : Generic L) (n : C.labels.card = 4)
    (h : x ∈ C.part) (q : y ∈ C.part) : y = x :=
  (isolated_four (g.regular (C.exact_at h)) (C.exact_at h).tied n).eq_of_pre C.pre
    (fun _ m => (C.exact_at m).tied) h q

end Voronoi.Arbitrary
