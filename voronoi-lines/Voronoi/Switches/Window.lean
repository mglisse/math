import Voronoi.Switches.Last
import Voronoi.Switches.Upright
import Voronoi.Switches.Roots

/-!
# Forcing a fourth nearest line in every copy of a switch
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

theorem within (pe : 0 < ε) (s : Sides P (j.val+1/2) ε R a b)
    (right : Slice P (j.val+1/2) ε R b l) (d : i ≠ l)
    (hp : p ∈ closedBox ε j.val R a b) (w : Weak (family m P ε) (group j i) p) :
    p ∈ box ε j.val R (a-1) b := by
  obtain ⟨q,f,e⟩ := weak_tests pe w
  have hu : ordinate ε p ∈ Ioo (-R) R := by
    obtain ⟨hl,hr⟩ := s i (p 2) hp.2.2
    exact ⟨lt_of_le_of_ne hp.2.1.1 (by intro a; rw [a,f] at hl; exact lt_irrefl _ hl),
      lt_of_le_of_ne hp.2.1.2 (by intro a; rw [← a,f] at hr; exact lt_irrefl _ hr)⟩
  have hz : p 2 ∈ Ioo (a-1) b := by
    refine ⟨by linarith [hp.2.2.1],lt_of_le_of_ne hp.2.2.2 ?_⟩
    intro g
    rw [← g] at right
    exact (right i d _ hp.2.1).not_ge (f ▸ e l)
  exact q ▸ point_in (t:=(j.val:ℝ)) pe hu hz

/-- An event somewhere strictly between the two sample levels, inside
the strip of an adjacent pair. -/
def Event (B : Label m α → Site R3) (P : α → Polynomial ℝ)
    (j : Fin m) (i : α) (a b : ℝ) :=
  ∃ k, Meets P i k a b ∧ ∃ p : R3, p 2 ∈ Ioo a b ∧
    Exact B (insert (Sum.inr k) (group j i)) p

variable [Fintype α]
variable (deg : ∀ i, (P i).natDegree ≤ 3)

include deg in
theorem switch (bd : Bounds P R a b) (left : LeastAt P i a) (right : LeastAt P l b)
    (lt : a < b) (d : i ≠ l) (j : Fin m) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (family m P ε),
      Generic B → Event B P j i a b := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < ε → ∀ᶠ B in 𝓝 (family m P ε),
      Generic B → Event B P j i a b := by
    let r : ℝ := j.val+1/2
    filter_upwards [sides_at deg bd r,slice_at deg left r R,slice_at deg right r R,
      feet_tilted j.val (P i),feet_tilted (j.val+1) (P i),
      upright P j i,allowed deg left right d j R] with ε s first second vl vr reg ok pe
    have clear : Clear (family m P ε) (order j i) (closedBox ε j.val R a b)
        (box ε j.val R (a-1) b) (Admissible P i a b) :=
      fun p hp w => ⟨within pe s second d hp w,reg pe p w,ok pe p hp w⟩
    obtain ⟨u,hu,root⟩ := s.root bd.1 (z:=a) ⟨le_rfl,lt.le⟩ i
    have ex := exact_at (j:=j) pe (Ioo_subset_Icc_self hu) first root
    have tr := sharp_at pe vl vr ex
    have mem := point_in (t:=(j.val:ℝ)) pe hu
      (show a ∈ Ioo (a-1) b from ⟨by linarith,lt⟩)
    have near := stay tr (reg pe _ ex.weak) ex (box_open.mem_nhds mem)
    filter_upwards [near,clear.near (closedBox_compact pe) box_open] with B hit safe g
    have cap : ∀ p ∈ box ε j.val R (a-1) b, a ≤ p 2 → p ∈ closedBox ε j.val R a b :=
      fun _ hp e => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,e,hp.2.2.2.le⟩
    obtain ⟨p,hp,start,k,_,⟨l,rfl,rL⟩,w⟩ := last g safe (closedBox_compact pe) box_open cap hit
    refine ⟨l,rL,p,⟨start,hp.2.2.2⟩,?_⟩
    convert w using 1
    ext; simp
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε e p
  exact e p

end
end Voronoi.Switches
