import Voronoi.Cubics.Triples

/-!
# No escape from a sample interval
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m} {p : R3}

theorem weak_tests (pe : 0 < ε) (h : Weak (family m P ε) (group j i) p) :
    point ε (j.val+1/2) (p 2) (ordinate ε p) = p ∧
    test (P i) (j.val+1/2) ε (p 2) (ordinate ε p) = 0 ∧
    ∀ k, 0 ≤ test (P k) (j.val+1/2) ε (p 2) (ordinate ε p) := by
  have u := h (.inl j.castSucc) (by simp [group])
  have v := h (.inl j.succ) (by simp [group])
  have w := h (.inr i) (by simp [group])
  have tie := le_antisymm (v (.inl j.castSucc)) (u (.inl j.succ))
  rw [family_left, family_right] at tie
  have e := on_plane pe tie
  have g (k : α) : 2*((family m P ε (.inl j.castSucc)).score p -
      (family m P ε (.inr k)).score p) =
      ε * test (P k) (j.val+1/2) ε (p 2) (ordinate ε p) := by
    simpa only [e,family_left,family_extra] using
      (test_identity (P:=P k) (ε:=ε) (t:=j.val) (z:=p 2) (u:=ordinate ε p))
  refine ⟨e,?_,?_⟩
  · have eq := le_antisymm (w (.inl j.castSucc)) (u (.inr i))
    have f := (g i).symm
    rw [eq,sub_self,mul_zero] at f
    exact (mul_eq_zero.mp f).resolve_left pe.ne'
  · intro k
    apply nonneg_of_mul_nonneg_right _ pe
    rw [← g]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (u (.inr k)))

theorem inside_box (pe : 0 < ε)
    (s : Sides P (j.val+1/2) ε R a b)
    (left : Slice P (j.val+1/2) ε R a k) (dk : i ≠ k)
    (right : Slice P (j.val+1/2) ε R b l) (dl : i ≠ l)
    (inb : p ∈ closedBox ε j.val R a b)
    (h : Weak (family m P ε) (group j i) p) :
    p ∈ box ε j.val R a b := by
  obtain ⟨e,f,g⟩ := weak_tests pe h
  have hu : ordinate ε p ∈ Ioo (-R) R := by
    obtain ⟨hl,hr⟩ := s i (p 2) inb.2.2
    exact ⟨lt_of_le_of_ne inb.2.1.1 (by intro a; rw [a,f] at hl; exact lt_irrefl _ hl),
      lt_of_le_of_ne inb.2.1.2 (by intro a; rw [← a,f] at hr; exact lt_irrefl _ hr)⟩
  have hz : p 2 ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne inb.2.2.1 ?_,lt_of_le_of_ne inb.2.2.2 ?_⟩
    · intro w
      rw [w] at left
      exact (left i dk _ inb.2.1).not_ge (f ▸ g k)
    · intro w
      rw [← w] at right
      exact (right i dl _ inb.2.1).not_ge (f ▸ g l)
  exact e ▸ point_in (t:=(j.val:ℝ)) pe hu hz

variable [Fintype α]

theorem protect (deg : ∀ i, (P i).natDegree ≤ 3) (bd : Bounds P R a b)
    (ha : LeastAt P k a) (hz : LeastAt P i z) (hb : LeastAt P l b)
    (az : a < z) (zb : z < b) (dk : i ≠ k) (dl : i ≠ l) (j : Fin m) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Protected (family m P ε) (group j i) (box ε j.val R a b) := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ),
      0 < ε → Protected (family m P ε) (group j i) (box ε j.val R a b) := by
    let r : ℝ := j.val+1/2
    filter_upwards [sides_at deg bd r,slice_at deg ha r R,slice_at deg hz r R,
      slice_at deg hb r R,feet_tilted j.val (P i),feet_tilted (j.val+1) (P i)]
      with ε s left mid right vert vert' pe
    obtain ⟨u,hu,root⟩ := s.root bd.1 (z:=z) ⟨az.le,zb.le⟩ i
    have e := exact_at (j:=j) pe (Ioo_subset_Icc_self hu) mid root
    exact ⟨box_open,⟨_,point_in pe hu ⟨az,zb⟩,e,sharp_at pe vert vert' e⟩,
      ⟨_,closedBox_compact pe,box_subset,fun _ => inside_box (j:=j) pe s left dk right dl⟩⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε e p
  exact e p

end
end Voronoi.Cubics
