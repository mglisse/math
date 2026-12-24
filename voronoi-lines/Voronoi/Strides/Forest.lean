import Voronoi.Strides.Extract

/-!
# Counting pairs with a different scale on each branch
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Tickets may cover many nodes. Each ticket follows a single
branch and always pays for the same pair. The node incidences of labels
can also be bounded independently of the tickets. -/
theorem forest (P : Angles) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ)
    (tiny : 100000000*c ≤ 1) :
    ∃ (f : ℕ → ℕ), Slow f ∧
    ∀ (S : Sample R3) {ι κ₀ : Type} [Fintype ι] [PartialOrder ι]
      {ε η J : ℝ} {a t : Finset S.label → ℝ}
      {E₀ : ι → Finset (S.label × S.label)} {V₀ : ι → Finset S.label}
      {T₀ : Finset κ₀} {pair : κ₀ → S.label × S.label} {nodes : κ₀ → Finset ι},
    Setup c ε η J → Group S c J a t → Branch S ε t E₀ →
    Heavy.Forest ι → Fintype.card ι ≤ 2^levels S.n →
    Heavy.Ends E₀ V₀ → Heavy.Cover E₀ T₀ pair nodes →
    ∑ v, (E₀ v).card ≤ f (levels S.n) * (T₀.card + ∑ v, (V₀ v).card) := by
  obtain ⟨l,w,f,u⟩ := graph P pc high tiny
  refine ⟨_,(Heavy.slow (l+1+1)).mul ((Slow.const 1).add f.density),?_⟩
  intro S ι κ₀ _ _ ε η J a t E₀ V₀ T₀ pair nodes p g b τ size ends cover
  have k : Heavy.Test E₀ (l+1+1) (Orders.density (w (levels S.n))) := by
    intro F r h chain cmp
    rcases F.eq_empty_or_nonempty with z|ne
    · subst F
      intro
      simp
    obtain ⟨e₀,a₀⟩ := Branch.root r ne chain
    obtain ⟨O,s,A₀,rows⟩ := b.extract r h cmp e₀ a₀
    exact Orders.cheap (u (levels S.n) (S.inUnits O one_pos) p (translate g O) rows) S.rank_size
      (fun _ m => m)
  refine (Heavy.count τ size k ends cover).trans ?_
  dsimp only
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  ring_nf
  omega

end
end Voronoi.Strides
