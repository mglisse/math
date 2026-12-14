import Voronoi.Exponent.TallGraph
import Voronoi.Exponent.MixedTest

/-!
# Diameter bands at arbitrary heights

As soon as a label recurs at the reserved height, its earlier
horizontal residual is large. Thus all early graphs in height
order are handled by a single test.
-/

namespace Voronoi.Exponent

open Nearest Finset Count

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {q m D : ℕ} {K : ℝ}

theorem Tall.solve (seed : Frame E) (cuts : Tall.Cuts E q m D)
    (next : Solved (Tall.Terminal K) q (E:=E)) : Solved (Tall.AllHeights K) q (E:=E) := by
  obtain ⟨ξ,px,prec⟩ := Tall.precision K (by norm_num : (0:ℝ) < 1/8) (Tall.count q D)
  obtain ⟨M,R,r⟩ := Tall.ratios K px
  obtain ⟨b,code,close⟩ := mesh E K (half_pos px)
  let γ := Fin b × Fin b × Fin b
  let size := Fintype.card γ*(m+1+1)+1
  refine next.bands (M*R) size (Series.price γ size) ?_
  rintro S ⟨N,d⟩
  refine ⟨S.Z N,fun _ hi => d.pos hi,?_,fun _ h band => represents ⟨N,d.sub h,band⟩⟩
  intro B
  have a := B.coded (Tall.tag S N code) (F:=fun _ _ => True) (q:=q)
    (n:=m+1+1) (Nat.lt_succ_self _)
    (fun _ _ _ z => d.exclude seed cuts (prec ξ le_rfl) r close z)
  exact (a.mono (fun _ _ t => ⟨trivial,t⟩)).grow
    (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))

theorem Tall.test (seed : Frame E) (cuts : Tall.Cuts E q m D)
    (next : ∀ K, 1 ≤ K → Solved (Tall.Terminal K) q (E:=E)) : UniformDiameter E q := by
  intro C big
  refine ⟨8*C,fun H ht => (Tall.solve seed cuts
    (next (2*C) (by linarith only [big]))).normalize ?_⟩
  exact fun _ s => Tall.normalize big ht s

theorem Nearest.tests_of_bands (seed : Frame E)
    (components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N)
    (angular : ∀ q : ℕ, 0 < q → Nonempty (Angular.Decomposition E q))
    (mixed : ∀ q : ℕ, 0 < q → ∃ m D, Mixed.Cuts E q m D)
    (high : ∀ q : ℕ, 0 < q → ∃ m D, Tall.Cuts E q m D)
    (bounded : ∀ q : ℕ, 0 < q → ∀ H : ℝ, 1 ≤ H → Solved (BoundedBand H) q (E:=E))
    (both : ∀ q : ℕ, 0 < q → ∀ K : ℝ, 1 ≤ K → Solved (Tall.Terminal K) q (E:=E))
    (ht : ∀ q : ℕ, 0 < q → UniformHeight E q) : Tests E := by
  refine tests_of_terminal seed components angular bounded ?_ ht ?_
  · intro q p
    obtain ⟨_,_,u⟩ := high q p
    exact Tall.test seed u (both q p)
  · intro q p
    obtain ⟨_,_,u⟩ := mixed q p
    exact Mixed.test seed u

end Voronoi.Exponent
