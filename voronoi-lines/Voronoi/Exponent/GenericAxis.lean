import Voronoi.Exponent.TallTerminal

/-!
# A nearby axis giving distinct horizontal coordinates

For finitely many distinct centers one can tilt any given unit
axis as little as desired to separate all the projections.
-/

open scoped InnerProductSpace

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

/-- Choose a positive number strictly smaller than every positive entry. -/
theorem smaller {ι : Type} (V : Finset ι) (g : ι → ℝ) (p : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ ∀ i ∈ V, 0 < g i → t < g i := by
  let U := insert ε ((V.image g).filter (0 < ·))
  obtain ⟨m,h,l⟩ := exists_min_image U id (insert_nonempty _ _)
  have a : 0 < m := (mem_insert.mp h).elim (fun e => e.symm ▸ p)
    fun w => (mem_filter.mp w).2
  exact ⟨m/2,half_pos a,(half_lt_self a).trans_le (l _ (mem_insert_self _ _)),
    fun i hi e => (half_lt_self a).trans_le
      (l _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem g hi,e⟩)))⟩

theorem normalized (unit : ‖N‖ = 1) (p : 0 < ‖X‖) (pr : 0 ≤ r) :
    ‖X‖*‖Frame.direction X-N‖ ≤ 2*‖X-r • N‖ := by
  have a := abs_norm_sub_norm_le X (r • N)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pr,unit,mul_one] at a
  rw [← Real.norm_of_nonneg p.le,← norm_smul,smul_sub,← Frame.dir_eq p]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (r • N) _).trans ?_
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one,abs_sub_comm]
  linarith only [a]

theorem slopes (f : Frame E) (t : ℝ) (ne : X ≠ Y)
    (eq : h (Frame.direction (f.N+t • f.T)) X = h (Frame.direction (f.N+t • f.T)) Y) :
    inner ℝ (X-Y) f.T / inner ℝ (X-Y) f.N = t := by
  let V := f.N+t • f.T
  let D := X-Y
  let c := z (Frame.direction V) D * ‖V‖⁻¹
  have flat : h (Frame.direction V) D = 0 := by rw [show D = X-Y from rfl,map_sub]; exact sub_eq_zero.mpr eq
  have line : D = c • V := by
    rw [← split (Frame.direction V) D,flat,zero_add,Frame.direction,smul_smul]
    rfl
  have pc : c ≠ 0 := by
    intro e
    rw [e,zero_smul] at line
    exact ne (sub_eq_zero.mp line)
  change inner ℝ D f.T / inner ℝ D f.N = _
  rw [line,real_inner_smul_left,real_inner_smul_left]
  simp only [V,inner_add_left,real_inner_smul_left,f.NT,f.TN,f.TT,f.NN,mul_one,
    mul_zero,zero_add,add_zero]
  rw [mul_comm c t,mul_div_cancel_right₀ _ pc]

theorem generic (seed : Frame E) (S : Sample E χ) (unit : ‖N‖ = 1) (p : 0 < ε) :
    ∃ M, ‖M‖ = 1 ∧ ‖M-N‖ ≤ ε ∧ ∀ ⦃i⦄, i ∈ S.M → ∀ ⦃j⦄, j ∈ S.M →
      S.W M i = S.W M j → S.X i = S.X j := by
  let f := seed.map (ℝ ∙ (seed.N-N))ᗮ.reflection
  have eq : f.N = N := Submodule.reflection_sub (seed.normN.trans unit.symm)
  let a (b : Finset S.label × Finset S.label) :=
    inner ℝ (S.X b.1-S.X b.2) f.T / inner ℝ (S.X b.1-S.X b.2) f.N
  obtain ⟨t,pt,lt,avoid⟩ := smaller (S.M ×ˢ S.M) a (half_pos p)
  let V := f.N+t • f.T
  have low : 1 ≤ ‖V‖ := by
    have l := Local.axis_bound f.normN V
    simpa only [V,inner_add_left,real_inner_smul_left,f.TN,f.NN,mul_zero,add_zero,abs_one] using l
  have pos := zero_lt_one.trans_le low
  refine ⟨Frame.direction V,Frame.dir_unit pos,?_,?_⟩
  · rw [← eq]
    have w := normalized f.normN pos (show (0:ℝ) ≤ 1 by norm_num)
    rw [one_smul,show V-f.N = t • f.T by simp [V],norm_smul,Real.norm_eq_abs,
      abs_of_pos pt,f.normT,mul_one] at w
    linarith only [lt,w,mul_le_mul_of_nonneg_right low (norm_nonneg (Frame.direction V-f.N))]
  · intro i hi j hj same
    by_contra ne
    have v : a (i,j) = t := slopes f t ne same
    have ul := avoid (i,j) (mem_product.mpr ⟨hi,hj⟩) (v.symm ▸ pt)
    exact lt_irrefl _ (ul.trans_eq v)

end Voronoi.Exponent.NearFoot
