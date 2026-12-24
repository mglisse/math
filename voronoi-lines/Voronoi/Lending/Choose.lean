import Voronoi.Lending.Colors

/-!
# A bounded partition for every sample of triples or quartets
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths Stations
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}


/-- The palette is absolute. The gap hypothesis of Ordinary uses
only the fixed parameter δ, with no bound on the number of marks. -/
theorem partition : ∃ C : ℕ, ∀ {χ : Option ℕ} (S : Sample R3 χ) {c ε η J δ a t g},
    Falling.Ordinary S c ε η J δ a t g →
    ∃ (r : Finset S.label → Finset S.label) (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ C ∧ ∀ u ∈ S.M, Kept S c ε η J δ a t g (S.piece z u).M r := by
  obtain ⟨n,k⟩ := Spatial.packing (R3 × R3) 8
  obtain ⟨D,s⟩ := Spatial.packing (R3 × R3) (1+6)
  refine ⟨Fintype.card (Hue n D)^4,?_⟩
  intro χ S c ε η J δ a t g b
  obtain ⟨w,r₀⟩ := layout b
  obtain ⟨r,l,u,v⟩ := r₀.bands k s (Guard.band S)
  obtain ⟨z,e⟩ := tags S l
  refine ⟨r,_,z,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fintype.card_pos) (Nat.add_le_add_right S.small 2)
  intro j _
  have sub : (S.piece z j).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨b,sub,fun m => (u _ (sub m)).1,fun m => (u _ (sub m)).2.2.2,?_,?_⟩
  · intro i x m hx
    obtain ⟨r,b,f,_⟩ := u i (sub m)
    exact near_root (sub m) r b f hx
  intro i k x mi mk rise band hi hk
  have eq : z i = z k := (mem_fiber.mp mi).2.trans (mem_fiber.mp mk).2.symm
  have col := (e _ (sub mi) x hi).symm.trans ((congrFun eq (S.color x)).trans (e _ (sub mk) x hk))
  exact apart b (sub mi) (u _ (sub mi)).1 band
    (v _ (sub mi) _ (sub mk) band rise _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hk) col)

end
end Voronoi.Lending
