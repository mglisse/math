import Voronoi.Nearby.Parameters

/-!
# Growth in center distance forces growth in diameter
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

def centerLength (S : Sample R3 χ) (i : Finset S.label) := ‖S.X i‖

/-- After the split all records have a short projection. -/
structure Cluster (A H γ : ℝ) (S : Sample R3 χ) : Prop extends Window A H S where
  foot : SomeSmall S γ

theorem Cluster.sub (h : Cluster A H γ S) (f : F ⊆ S.M) : Cluster A H γ (S.within F f) :=
  ⟨h.toWindow.sub f,h.foot.sub f⟩

/-- A common center at the angular precision required by the near-axis test. -/
def CloseViews (c : ℝ) (S : Sample R3 χ) :=
  ∀ i ∈ S.M, ∀ j ∈ S.M, ‖view S i-view S j‖ ≤ c/2*(aperture S i+aperture S j)

namespace Tuning
variable (p : Tuning P A H B K c M γ ρ)
include p

theorem axis (w : Window A H S) (ne : S.M.Nonempty) (h : CloseViews c S) :
    ∃ N, Axis S N (spanC B) ∧ CloseAxis S N c := by
  obtain ⟨N,unit,t⟩ := center w (half_pos p.pc).le ne h
  have b (i) (hi : i ∈ S.M) : ‖view S i-N‖ ≤ c*aperture S i := by
    linarith only [t i hi]
  exact ⟨N,scene w p.pb p.wide unit (fun i hi => (b i hi).trans
    (mul_le_mul_of_nonneg_right (by linarith only [p.tiny,p.one]) (w.good _ hi).ap.le)),
    fun i hi => horiz (w.good i hi) unit (b i hi)⟩

theorem length_pair (w : Cluster A H γ S)
    (hi : i ∈ S.M) (hj : j ∈ S.M)
    (order : 2*M*centerLength S i ≤ centerLength S j)
    (close : ‖view S i-view S j‖ ≤ c/2*(aperture S i+aperture S j)) :
    M*S.d i < S.d j := by
  let U := ({i,j} : Finset (Finset S.label))
  have sub : U ⊆ S.M := insert_subset hi (singleton_subset_iff.mpr hj)
  have mi : i ∈ U := mem_insert_self _ _
  have mj : j ∈ U := mem_insert_of_mem (mem_singleton_self _)
  have small : CloseViews c (S.within U sub) := by
    intro x hx y hy
    change ‖view S x-view S y‖ ≤ c/2*(aperture S x+aperture S y)
    change x ∈ U at hx
    change y ∈ U at hy
    simp only [U,mem_insert,mem_singleton] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy]
    · rw [sub_self,norm_zero]
      exact mul_nonneg (half_pos p.pc).le (add_pos (w.good _ hi).ap (w.good _ hi).ap).le
    · exact close
    · rwa [norm_sub_rev,add_comm]
    · rw [sub_self,norm_zero]
      exact mul_nonneg (half_pos p.pc).le (add_pos (w.good _ hj).ap (w.good _ hj).ap).le
  have a := w.toWindow.sub sub
  obtain ⟨N,z,near⟩ := p.axis a ⟨i,mi⟩ small
  refine z.grow near p.tiny (w.foot.sub sub) (by linarith only [p.large]) p.small mi mj ?_
  have t := mul_le_mul_of_nonneg_left (level_le z i) p.pm.le
  have s := level_hi a p.big p.high z mj
  change 2*M*‖(S.within U sub).X i‖ ≤ ‖(S.within U sub).X j‖ at order
  linarith only [t,order,s]

theorem growth (w : Cluster A H γ S) (t : Tracks ρ (c/2) S)
    (hi : i ∈ S.M) (hj : j ∈ S.M)
    (order : 2*M*centerLength S i ≤ centerLength S j) :
    M*S.d i < S.d j := by
  by_contra! h
  obtain ⟨y,hy,r⟩ := w.foot _ hj
  have low := ((S.L y).sizes (S.X j)).1.trans r
  have a := (w.good _ hi).length
  unfold centerLength at order
  have b : ‖S.X i‖ ≤ 8*‖S.X j‖ := by
    linarith only [a,order,mul_le_mul_of_nonneg_right p.large a.le]
  have z := t i hi j hj b y hy (low.trans (by
    linarith only [mul_le_mul_of_nonneg_left h p.pg.le,
      mul_le_mul_of_nonneg_right p.scale (S.positive_d _ hi).le]))
    (r.trans (mul_le_mul_of_nonneg_right p.short (S.positive_d _ hj).le))
  exact (p.length_pair w hi hj order z).not_ge h

end Tuning

end
end Voronoi.Nearby
