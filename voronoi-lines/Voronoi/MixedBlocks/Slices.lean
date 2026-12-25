import Voronoi.MixedBlocks.Transfer

/-!
# Angular clusters can be checked after fixing the graph
-/

namespace Voronoi.MixedBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Local Height Mixed Log
open scoped Classical
noncomputable section

open Exposure Log.Arc Exposure.Parabolic
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3}
variable {v e e₁ e₂ : R3} {p t w C c η l u J μ σ : ℝ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}
variable {x y : S.label}
variable {L U : Fin (n+1) → ℝ}

theorem slices (d : Mixed.Context G N r ξ) (sep : Separation r ξ R)
    {A : Series S (S.rad N) (n+1+2) (2*R)}
    (w : Series.Windows A 2 R L U)
    (pin : Has G x y) (peak : ∀ f, difference N G f ≤ gap N (S.L x) (S.L y))
    (left : Cluster G.A ξ) (right : Cluster G.B ξ)
    (z : Series.Choices A G (fun _ _ _ => ()))
    (tagged : ∀ k f, ‖S.T N (z.take k f)-v‖ ≤ ξ) :
    Slices G N v (direction N ξ (S.L x)) (direction N ξ (S.L y)) (gap N (S.L x) (S.L y))
      (Height.z N (S.L x).p) r ξ L U := by
  have region (k) (t) (ht : t ∈ Icc (L k) (U k)) : Interior G N ξ R t := by
    refine d.interior sep ((w.pos k).trans_le ht.1)
      (fun e => ⟨_,z.hit 0 e,(w.past _ _ (z.inside 0 e)).trans ht.1⟩) ?_
    intro e
    have pr := (by linarith only [sep.two] : 0 ≤ R)
    exact ⟨_,z.hit (Fin.last (n+1+1)) e,
      (mul_le_mul_of_nonneg_left ht.2 pr).trans (w.future _ _ (z.inside _ _))⟩
  have inside (k) (e) := w.within k _ (z.inside (Series.middle k) e)
  obtain ⟨e,rfl,rfl⟩ := pin
  obtain ⟨comp,cap,shift,left,right⟩ := families d e peak sep left right
    (fun e => ⟨_,z.hit (Series.middle 0) e,region _ _ (inside _ _)⟩)
  have first (k) : Interior G N ξ R (L k) :=
    region _ _ ⟨le_rfl,by linarith only [w.pos k,w.long k]⟩
  refine ⟨comp,fun i => cap _ (first i),fun i => shift _ (first i),
    fun i => left.subset (fun _ ht => region i _ ht),
    fun i => right.subset (fun _ ht => region i _ ht),?_⟩
  intro k f
  have h := z.hit (Series.middle k) f
  exact ⟨_,h,inside k f,d.polar h.mem comp.pos,tagged _ f,
    d.heights comp ⟨h,(region _ _ (inside k f)).short d.fine.pos⟩⟩

end
end Voronoi.MixedBlocks
