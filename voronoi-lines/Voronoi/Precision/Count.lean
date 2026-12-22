import Voronoi.Precision.Bands

/-!
# The angular charge on exact triples and quartets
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

theorem counts :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι], 1 ≤ Fintype.card ι →
    ∀ (L : ι → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ M : Finset (Finset ι), Family L M k → ∀ u, (∀ i ∈ M, Allowed L u i) →
      M.card ≤ (∑ e ∈ Count.support M, (u e+3))*f (levels (Fintype.card ι)) := by
  obtain ⟨f,p,c⟩ := charged (χ:=none)
  refine ⟨_,(Repetition.Small.const 256).mul p,?_⟩
  intro ι _ _ n L sk k pk cap M h u t
  obtain ⟨U,sub,many,⟨s⟩⟩ := h.retain sk cap
  let S : Sample R3 := ⟨ι,n,L,sk,k,pk,cap,U,s⟩
  have b := c S u (fun i m => t i (sub m))
  have g : (∑ e ∈ Count.support U, (u e+3)) ≤ ∑ e ∈ Count.support M, (u e+3) :=
    sum_le_sum_of_subset_of_nonneg (support_mono sub) (by intros; omega)
  refine many.trans (Nat.mul_le_mul_left 256 (b.trans (Nat.mul_le_mul_right _ g)) |>.trans_eq ?_)
  change 256 * (_ * f (levels (Fintype.card ι))) = _ * (256*f (levels (Fintype.card ι)))
  ring

theorem estimate :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι], 1 ≤ Fintype.card ι →
    ∀ (L : ι → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ M : Finset (Finset ι), Family L M k → ∀ u, (∀ i ∈ M, Allowed L u i) →
      (M.card:ℝ) ≤ C * ((∑ e ∈ Count.support M, (u e+3):ℕ):ℝ) *
        (1+Real.log (1+Real.log (Fintype.card ι:ℝ)))^r := by
  obtain ⟨f,p,c⟩ := counts
  obtain ⟨j,v⟩ := p.bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro ι _ _ n L sk k pk cap M h u t
  have y := (c n L sk k pk cap M h u t).trans
    (Nat.mul_le_mul_left _ (v _))
  rw [mul_comm] at y
  simpa only [pow_zero,mul_one] using Repetition.convert_count (d:=0) (X:=1) (k:=j)
    (m:=∑ e ∈ Count.support M, (u e+3)) (Y:=M.card) n (by simpa using y)

end
end Voronoi.Precision
