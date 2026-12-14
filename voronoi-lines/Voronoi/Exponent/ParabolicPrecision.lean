import Voronoi.Exponent.ParabolicTest

/-!
# Choosing the error before the mixed witnesses

The precision depends only on fixed margins, the number of short-arc
samples and the upper bounds in (48)–(49). It is uniform in the lines
and the actual scales of the blocks.
-/

namespace Voronoi.Exponent

open Filter Topology

theorem small_error {b : ℝ} (pos : 0 < b) (f : ℝ → ℝ)
    (cont : Continuous f) (zero : f 0 = 0) : ∀ᶠ x in 𝓝 0, f x ≤ b := by
  have t : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [zero] using cont.tendsto 0
  exact (t.eventually_lt_const pos).mono fun _ h => h.le

theorem uniform_error {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, 0 ≤ x → x ≤ r → P x := by
  obtain ⟨r,pr,b⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,half_pos pr,fun x px hx => b ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg px]
  linarith

namespace Mixed

open Local

variable {c K J ξ μ σ : ℝ} {a : ℕ → ℝ} {n : ℕ}

structure Precision (c K J μ σ ξ : ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop where
  margins : Margins c K J
  budget : Uniform J μ σ n a
  small : ξ ≤ 1
  tiny : (K+2)*ξ ≤ 1
  base : (K+6)*ξ+2*scoreErr K ξ/c+(1+K)*ξ^2 ≤ μ
  curve : 2*ξ+4*heightErr c K (scoreErr K ξ) ≤ σ
  error : heightErr c K (scoreErr K ξ) ≤ c

theorem precision (pc : 0 < c) (pk : 1 ≤ K) (n : ℕ) :
    ∃ (J μ σ : ℝ) (a : ℕ → ℝ) (r : ℝ), 0 < r ∧
      ∀ ξ, 0 ≤ ξ → ξ ≤ r → Precision c K J μ σ ξ n a := by
  obtain ⟨J,g⟩ := margins_exist pc pk
  obtain ⟨a,μ,σ,u,v,_,_,b⟩ := uniform n (show 1 ≤ J by linarith only [g.two])
  refine ⟨J,μ,σ,a,uniform_error ?_⟩
  have e := small_error zero_lt_one (fun x : ℝ => x) continuous_id rfl
  have t := small_error zero_lt_one (fun x : ℝ => (K+2)*x) (by fun_prop) (by simp)
  have f := small_error u (fun x => (K+6)*x+2*scoreErr K x/c+(1+K)*x^2)
    (by unfold scoreErr; fun_prop) (by simp [scoreErr])
  have d := small_error v (fun x => 2*x+4*heightErr c K (scoreErr K x))
    (by unfold heightErr scoreErr; fun_prop) (by simp [scoreErr,heightErr])
  have h := small_error pc (fun x => heightErr c K (scoreErr K x))
    (by unfold heightErr scoreErr; fun_prop) (by simp [scoreErr,heightErr])
  filter_upwards [e,t,f,d,h] with x ex tx fx dx hx
  exact ⟨g,b,ex,tx,fx,dx,hx⟩

end Mixed
end Voronoi.Exponent
