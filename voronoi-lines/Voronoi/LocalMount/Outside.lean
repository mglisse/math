import Voronoi.LocalMount.Inside

/-!
# The outer graph has one measured distance at either endpoint
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

theorem Ordered.outside (r : Ordered p A V E L K) (s : 1 ≤ K)
    (large : ∀ e ∈ E, ∀ i, p.R ≤ A.rad p e i false) :
    Gaps S.M p.key A.data V E L K := by
  have eq (e) (m : e ∈ E) (i) : A.rad p e i false = A.data.rad p.key e i :=
    p.large (large _ m i)
  refine ⟨⟨r.copies,fun _ m =>
    mem_occurrences.mpr ⟨real_pair (r.core _ m),mem_pairs.mp (r.core _ m)⟩,
    fun _ m i => mem_occurrences.mpr ⟨real_pair (r.step _ m i),mem_pairs.mp (r.step _ m i)⟩⟩,
    fun _ m i => (r.pos _ m i false).trans_eq (eq _ m i),?_,?_⟩
  · intro a e m z y g i
    have d := r.close a e m z y g i false
    rw [←eq _ m]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) (zero_le_one.trans s)).trans d
  intro a e m z y g i j lt
  rw [←eq _ m,←eq _ y]
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans s) (by norm_num : (1:ℝ) ≤ 3)) (r.pos _ m i _).le).trans
      (r.later a _ m _ y g i j lt false false)

theorem Ordered.terminal {A : Sheet S Z (b+m)} (r : Ordered p A V E L K) (s : 1 ≤ K)
    (y : e ∈ E) (l : ¬ ∀ i, A.rad p e (LocalKeys.first b m i) false < p.R) (j : Fin m) :
    p.R ≤ A.rad p e (LocalKeys.last b m j) false := by
  push Not at l
  obtain ⟨i,d⟩ := l
  have t : 1 ≤ 3*K := by linarith only [s]
  exact d.trans ((le_mul_of_one_le_left (r.pos _ y _ false).le t).trans
    (r.later false _ y _ y rfl _ _ (before i j) false false))

end
end Voronoi.LocalMount
