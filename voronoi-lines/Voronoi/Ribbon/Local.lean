import Voronoi.Ribbon.Join

/-!
# The local part of the order of groups
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C H K M R T ρ κ : ℝ}
variable {n q D l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

def Trial (P : Angles χ) (c ε b : ℝ) (n : ℕ) (R : ℝ) (q : ℕ) (f : ℕ → ℕ) :=
  ∀ (S : Sample R3 χ) h θ, SiteData P S c ε b h θ → Positioned S →
    (∀ i ∈ S.M, 4000*S.d i < S.r i) →
    ∀ A : Series S S.d n R, Ahead A ε b → Sparse univ A.record q (f (levels S.n))

theorem widths (d : Guard.Table S z g ε b₀ T E) (a : Sites P S N Z c ε b θ h z)
    (u : Joined S z 𝒢 ε g)
    (test : Trial P c ε b n R q f) (huge : 1000000 ≤ ε*R)
    (pos : 1 ≤ R) (gap : 100*R < T*(ε/100)) (r : Fin n → Fin b₀) (mono : StrictMono r) :
    Sparse univ (fun x y => ∀ t, Guard.side d true (r t) x y) q (f (levels S.n)) := by
  let G := fun x y => ∀ t, Guard.side d true (r t) x y
  by_cases ne : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => ne ⟨x,y,h⟩
  let O := z d.center
  let W := S.inUnits O one_pos
  let F := S.M.filter fun i => dist (place S z i) (place S z d.center) ≤ 100*S.d i
  have sub : F ⊆ W.M := filter_subset _ _
  let Y := W.within F sub
  have eq (i) : W.d i = S.d i := div_one _
  have fit : Positioned Y := by
    intro i hi x hx
    change ‖(S.inUnits O one_pos).Q i x‖ ≤ 201*W.d i
    rw [Sample.shift,eq]
    obtain ⟨m,c⟩ := mem_filter.mp hi
    change dist (S.Q i x) (z d.center) ≤ _
    linarith only [a.spread m hx,dist_triangle (S.Q i x) (z i) (z d.center),
      limit_pos (S:=S) (i:=i) (j:=d.center) (X₀:=z),c,S.positive_d _ m]
  let part := fun t => univ.image (d.obs (r t))
  obtain ⟨C,ss,rec₀⟩ := keep_subseries (S:=W) (z:=W.d) (K:=R) sub part ne (by
    intro x y g t
    obtain ⟨e,h,c⟩ := g t
    exact ⟨_,mem_image_of_mem _ (mem_univ e),mem_filter.mpr ⟨h.mem,of_decide_eq_true c⟩,
      h.mem,h.left,h.right,h.ne⟩)
    (by
      intro t v lt i hi _ j hj m
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      rw [eq,eq]
      have ag := mul_lt_mul_of_pos_right gap ((d.A.lo_pos (r t).succ).trans_le (d.A.valid (r t).succ))
      have low := (d.range (r v) k).1.trans (mem_filter.mp m).2
      have pv := mul_le_mul_of_nonneg_left (d.near (r t) e) (by linarith only [pos] : 0 ≤ R)
      have bound := (d.A.gaps (Fin.succ_lt_succ_iff.mpr (mono lt))).trans low
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ ε/100 from (div_pos a.tune.pe (by norm_num)).le)
      linarith only [ag,pv,mul_le_mul_of_nonneg_right bound a.tune.pe.le])
  have body : Body P Y N (Z-O) c ε b θ h := (a.shift O).sub sub
  have b₀ : 4*θ*dist (stretch N θ 0) (stretch N θ (Z-O)) ≤ h := by
    obtain ⟨x,hx,t⟩ := a.contact _ d.atCenter
    unfold O
    rw [t]
    exact a.origin d.atCenter hx
  have sep : Ahead C ε b := by
    intro t v lt i hi j hj x hx near
    have pi := distant fit (C.sub _ hi) (by norm_num : (201:ℝ) ≤ 4000)
      (body.length _ (C.sub _ hi))
    have pi₀ : Pose W i := ⟨sub pi.mem,pi.length,pi.size⟩
    have qj := distant fit (C.sub _ hj) (by norm_num : (201:ℝ) ≤ 4000)
      (body.length _ (C.sub _ hj))
    have tj : Pose W j := ⟨sub qj.mem,qj.length,qj.size⟩
    refine ahead (S:=S) (i:=i) (j:=j) (O:=O) (x:=x) a u pi₀ tj hx near ?_ ?_
    · have l := C.gaps lt _ hi _ hj
      change R*W.d i < W.d j at l
      rw [eq,eq] at l
      linarith only [mul_le_mul_of_nonneg_right huge (S.positive_d _ (sub pi.mem)).le,
        mul_lt_mul_of_pos_left l a.tune.pe]
    obtain ⟨e,_,rfl⟩ := mem_image.mp (ss t hi)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (ss v hj)
    exact d.diff _ _ (mono lt) e k
  exact (test Y h θ (a.data O sub b₀) fit body.length C sep).mono rec₀

end
end Voronoi.Ribbon

