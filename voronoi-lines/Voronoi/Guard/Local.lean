import Voronoi.Guard.Distant

/-!
# Separated diameter steps drawn from different groups
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem widths (d : Table S z g ρ b T E) (w : Patch A H S) (a : Sites K ρ S z)
    (u : Joined S z 𝒢 ρ g)
    (test : ∀ S : Sample R3 χ, Nearby.Window A H S → ∀ D : Series S S.d n R,
      Separate (4*K) γ ρ D → Sparse univ D.record q (f (levels S.n)))
    (pos : 1 ≤ R) (gap : 100*R < T*(ρ/100)) (r : Fin n → Fin b) (mono : StrictMono r) :
    Sparse univ (fun x y => ∀ t, side d true (r t) x y) q (f (levels S.n)) := by
  let G := fun x y => ∀ t, side d true (r t) x y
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
  obtain ⟨C,ss,h⟩ := keep_subseries (S:=W) (z:=W.d) (K:=R) sub part ne (by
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
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ ρ/100 from (div_pos p.pos (by norm_num)).le)
      linarith only [ag,pv,mul_le_mul_of_nonneg_right bound p.pos.le])
  have sep : Separate (4*K) γ ρ C := by
    intro t v lt i hi j hj conflict
    obtain ⟨e,_,rfl⟩ := mem_image.mp (ss t hi)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (ss v hj)
    exact d.diff _ _ (mono lt) e k (merge p w a u (O:=O) (Clash.extend (h:=sub) conflict))
  exact (test Y (((w.shift O).sub sub).window fit) C sep).mono h

end
end Voronoi.Guard
