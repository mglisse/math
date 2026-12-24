import Voronoi.Flip.Match

/-!
# Adding a second copy, preserving the old crossings and creating new ones
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

theorem shifted (h : x < 0) (v w : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 10*w < |v+s+x*s⁻¹| ∧ 10*w < |v-s-x*s⁻¹| := by
  have p := durable (g:=fun s => s*(10*w)) (h:=fun s => s*(v+s)+x)
    (by fun_prop) (by fun_prop) (by simpa using abs_pos.mpr h.ne)
  have q := durable (g:=fun s => s*(10*w)) (h:=fun s => s*(v-s)-x)
    (by fun_prop) (by fun_prop) (by simpa using abs_pos.mpr h.ne)
  filter_upwards [self_mem_nhdsWithin,p,q] with s hs a b
  change 0 < s at hs
  constructor <;> apply (mul_lt_mul_iff_right₀ hs).mp <;>
    rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs]
  · rwa [mul_add s (v+s),mul_left_comm s x,mul_inv_cancel₀ hs.ne',mul_one]
  · rwa [mul_sub s (v-s),mul_left_comm s x,mul_inv_cancel₀ hs.ne',mul_one]

theorem Hit.copy [Fintype ι] (u : Hit ε a b i j x w) (d : Bool) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Hit ε (bits a s) (bits b s⁻¹) (i,d) (j,d) x w := by
  have p : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k,
      10*w < |a k+x*b k-(a i+x*b i)+s+x*s⁻¹| ∧
      10*w < |a k+x*b k-(a i+x*b i)-s-x*s⁻¹| :=
    eventually_all.mpr fun k => shifted u.neg _ _
  filter_upwards [p] with s all
  refine ⟨u.neg,u.pos,by simpa [bits] using u.rise,by simpa [bits] using u.small,?_,?_⟩
  · simp only [bits]
    linarith only [u.eq]
  rintro ⟨k,e⟩ ne nf
  by_cases same : e = d
  · subst e
    convert u.gap k (by rintro rfl; exact ne rfl) (by rintro rfl; exact nf rfl) using 2
    simp only [bits]
    ring
  cases d <;> cases e <;> try contradiction
  · convert (all k).1 using 2
    simp only [bits,if_true,Bool.false_eq_true,if_false]
    ring
  · convert (all k).2 using 2
    simp only [bits,if_true,Bool.false_eq_true,if_false]
    ring

theorem shifted_new [Fintype ι] (pe : 0 < ε) (inj : Function.Injective a) (b : ι → ℝ)
    (i : ι) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    Hit ε (bits a s) (bits b s⁻¹) (i,false) (i,true) (-(s^2)) (200*s/ε) := by
  have p : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k, k ≠ i →
      10*(200*s/ε) < |a k-s^2*b k-(a i-s^2*b i)| := by
    refine eventually_all.mpr fun k => ?_
    by_cases h : k = i
    · exact Eventually.of_forall fun _ g => (g h).elim
    exact (durable (g:=fun s => 10*(200*s/ε))
      (h:=fun s => a k-s^2*b k-(a i-s^2*b i)) (by fun_prop) (by fun_prop)
      (by simpa using abs_pos.mpr (sub_ne_zero.mpr (inj.ne h)))).mono fun _ q _ => q
  filter_upwards [self_mem_nhdsWithin,p] with s hs l
  change 0 < s at hs
  have eq (k : ι) (d : Bool) :
      bits a s (k,d) + -(s^2)*bits b s⁻¹ (k,d) = a k-s^2*b k := by
    cases d <;> simp [bits]
    · ring
    · field_simp
      ring
  refine ⟨by simpa using neg_neg_of_pos (sq_pos_of_pos hs),by positivity,by simpa [bits],?_,
    (eq i _).trans (eq i _).symm,?_⟩
  · simp only [bits,if_true,Bool.false_eq_true,if_false,add_zero,add_sub_cancel_left]
    field_simp
    linarith
  rintro ⟨k,e⟩ ne nf
  rw [eq,eq]
  exact l k (by rintro rfl; cases e; exact ne rfl; exact nf rfl)

end
end Voronoi.Flip
