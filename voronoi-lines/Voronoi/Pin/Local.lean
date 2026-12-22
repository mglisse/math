import Voronoi.Pin.Annuli

/-!
# The graph in annuli near the distinguished contact
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

def Trial (τ ρ δ R : ℝ) (n : ℕ) (f : ℕ → ℕ) :=
  ∀ q S N θ, Cone τ θ N S → 402*θ ≤ δ → Fits S N θ →
    ∀ A : Series S S.d n R, Free N θ ρ A → Sparse univ A.record q (f (levels S.n))

theorem widths (d : Table S N θ ρ z g b T E) (a : Sites τ θ ρ N S z)
    (u : Joined S N θ ρ z 𝒢 g) (sm : 402*θ ≤ δ) (test : Trial τ ρ δ R n f)
    (pos : 1 ≤ R) (huge : 100000 ≤ ρ*R) (gap : 100*R < T*(ρ/100))
    (r : Fin n → Fin b) (mono : StrictMono r) :
    Sparse univ (fun x y => ∀ t, side d true (r t) x y) q (f (levels S.n)) := by
  let G := fun x y => ∀ t, side d true (r t) x y
  by_cases ne : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => ne ⟨x,y,h⟩
  let O := z d.center
  let W := S.inUnits O one_pos
  let L := stretch N θ
  let P := plot L S.d z
  let F := S.M.filter fun i => dist (P i) (P d.center) ≤ 100*S.d i
  have sub : F ⊆ W.M := filter_subset _ _
  let Y := W.within F sub
  have eq (i) : W.d i = S.d i := div_one _
  have fit : Fits Y N θ := by
    intro i hi x hx
    change dist (stretch N θ ((S.inUnits O one_pos).Q i x)) (stretch N θ 0) ≤ 201*W.d i
    rw [origin a.pt,eq]
    obtain ⟨m,c⟩ := mem_filter.mp hi
    linarith only [a.spread m hx,dist_triangle (L (S.Q i x)) (L (z i)) (L (z d.center)),
      plot_pos (S:=S) (i:=i) (j:=d.center) (X₀:=z) (w:=S.d) (T:=L),c,S.positive_d _ m]
  let part := fun t => univ.image (d.obs (r t))
  have pr := a.size.pr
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
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ ρ/100 from (div_pos pr (by norm_num)).le)
      linarith only [ag,pv,mul_le_mul_of_nonneg_right bound pr.le])
  have free : Free N θ ρ C := by
    intro t v lt i hi j hj x h₁ h₂
    have move := C.gaps lt i hi j hj
    rw [eq,eq] at move
    have diff : g i ≠ g j := by
      obtain ⟨e,_,rfl⟩ := mem_image.mp (ss t hi)
      obtain ⟨k,_,rfl⟩ := mem_image.mp (ss v hj)
      exact d.diff _ _ (mono lt) e k
    change ρ*W.d i ≤ dist ((S.inUnits O one_pos).Q j x) ((S.inUnits O one_pos).Q i x)
    rw [eq,translated_foot,translated_foot,dist_sub_right]
    refine advance a u (Close.back (S:=S) (O:=O) a.pt sub h₁)
      (Close.back (S:=S) (O:=O) a.pt sub h₂) ?_ diff
    linarith only [mul_lt_mul_of_pos_left move pr,
      mul_le_mul_of_nonneg_right huge (S.positive_d i (sub (C.sub t hi))).le]
  exact (test q Y N θ ((a.toCone.shift O).sub sub) sm fit C free).mono h

end
end Voronoi.Pin
