import Voronoi.Precision.Count

/-!
# From oriented charges to unordered pairs of affine lines
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}

def pair {ι : Type} [DecidableEq ι] (e : ι × ι) : Finset ι := {e.1,e.2}

theorem mem_pair [LinearOrder ι] {i : Finset ι} {e : ι × ι} (h : e ∈ two i) :
    pair e ∈ i.powersetCard 2 := by
  obtain ⟨x,y,t⟩ := mem_two.mp h
  exact mem_powersetCard.mpr
    ⟨insert_subset x (singleton_subset_iff.mpr y),by simp [pair,t.ne]⟩

theorem charges [LinearOrder ι] {A T : Finset (Finset ι)} (p : Finset ι → ℕ) (s : A ⊆ M₀)
    (ok : ∀ i ∈ M₀, ∀ e ∈ i.powersetCard 2, e ∈ T) :
    ∑ e ∈ Count.support A, (p (pair e)+3) ≤
      ∑ J ∈ T, (p J+3) := by
  have d {e} (m : e ∈ Count.support A) : e.1 < e.2 := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact (mem_two.mp h).2.2
  have inj : Set.InjOn pair (Count.support A : Set (ι × ι)) := by
    intro e m w n eq
    have a : e.1 ∈ pair w := eq ▸ (by simp [pair] : e.1 ∈ pair e)
    have b : e.2 ∈ pair w := eq ▸ (by simp [pair] : e.2 ∈ pair e)
    simp only [pair,mem_insert,mem_singleton] at a b
    rcases a with r|r <;> rcases b with l|l
    · exact ((d m).ne (r.trans l.symm)).elim
    · exact Prod.ext r l
    · have h := d m
      rw [r,l] at h
      exact (d n).not_gt h |>.elim
    exact ((d m).ne (r.trans l.symm)).elim
  rw [← sum_image (f:=fun J => p J+3) inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; omega)
  intro j hj
  obtain ⟨e,m,rfl⟩ := mem_image.mp hj
  obtain ⟨i,mi,t⟩ := mem_biUnion.mp m
  exact ok _ (s mi) _ (mem_pair t)

open Lines
variable {L₀ : Finset (AffineSubspace ℝ R3)} {A₀ : ↥L₀ → Site R3}

theorem in_direction (h : ∀ i : L₀, Set.range (A₀ i).atStation = (i.val : Set R3)) (i : L₀) :
    (A₀ i).u ∈ i.val.direction := by
  have e : affine (A₀ i) = i.val := SetLike.coe_injective ((affine_range _).symm.trans (h i))
  rw [← e,affine,AffineSubspace.direction_mk']
  exact Submodule.subset_span (by simp)

theorem precise (h : ∀ i : L₀, Set.range (A₀ i).atStation = (i.val : Set R3))
    {i j : L₀} (a : X ∈ i.val.direction) (b : Y ∈ j.val.direction) (m : ‖X‖ = 1) (n : ‖Y‖ = 1)
    (u : 1 ≤ ceiling q*min ‖X-Y‖ ‖X+Y‖) :
    1 ≤ ceiling q*Bundle.gap (A₀ i).u (A₀ j).u := by
  rw [← Bundle.gap_change m n (A₀ i).unit (A₀ j).unit (Guard.gap_iff h a b m n),
    Bundle.gap,dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
  exact u

end
end Voronoi.Precision
