import Voronoi.Guard.All
import Voronoi.ContactOrder.Affine
import Voronoi.ContactOrder.SupportPairs

/-!
# The absolute direction gap is independent of the chosen unit vectors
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

open Lines
variable {L₀ : Finset (AffineSubspace ℝ R3)} {A₀ : ↥L₀ → Site R3}

theorem gap_iff (h : ∀ i : L₀, Set.range (A₀ i).atStation = (i.val : Set R3))
    {i j : L₀} (a : X ∈ i.val.direction) (b : Y ∈ j.val.direction) (m : ‖X‖ = 1) (n : ‖Y‖ = 1) :
    |inner ℝ X Y| = |inner ℝ (A₀ i).u (A₀ j).u| := by
  have rep (i : L₀) (x : R3) (mem : x ∈ i.val.direction) (u : ‖x‖ = 1) :
      ∃ s : ℝ, |s| = 1 ∧ s • (A₀ i).u = x := by
    have eq : affine (A₀ i) = i.val :=
      SetLike.coe_injective ((affine_range _).symm.trans (h i))
    rw [← eq,affine,AffineSubspace.direction_mk',Submodule.mem_span_singleton] at mem
    obtain ⟨s,rfl⟩ := mem
    rw [norm_smul,Real.norm_eq_abs,(A₀ i).unit,mul_one] at u
    exact ⟨s,u,rfl⟩
  obtain ⟨s,v,rfl⟩ := rep _ _ a m
  obtain ⟨t,w,rfl⟩ := rep _ _ b n
  rw [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,v,w,one_mul,one_mul]

def eligible (A : ↥L₀ → Site R3) (τ : ℝ) (k : ℕ) (I : Finset ↥L₀) :=
  (I.card = k+2 ∧ ∃ x, Exact A I x) ∧
  ∃ i ∈ I, ∃ j ∈ I, |inner ℝ (A i).u (A j).u| ≤ 1-τ

theorem eligible_of (h : ∀ i : L₀, Set.range (A₀ i).atStation = (i.val : Set R3))
    {I : Finset ↥L₀} (q : I.card = k+2) (x : R3)
    (win : ∀ i : L₀, i ∈ I ↔ i.val ∈ nearestLines L₀ x)
    (p : ∃ i ∈ I, ∃ j ∈ I, ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction,
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ |inner ℝ u v| ≤ 1-τ) : eligible A₀ τ k I := by
  refine ⟨⟨q,x,fun i => (win i).trans ((nearest_iff h i).trans (exact_winners A₀ x i))⟩,?_⟩
  obtain ⟨i,m,j,n,u,v,s,t,a,b,f⟩ := p
  exact ⟨i,m,j,n,(gap_iff h v t a b).ge.trans f⟩

end
end Voronoi.Guard
