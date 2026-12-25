import Voronoi.WideStars.Lists

/-!
# Using the two local exclusions whenever there is growth
-/

namespace Voronoi.WideStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression SmallStars ThinCodes
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {M M₀ θ : ℝ} {g : ℕ} {u₀ : R3 → Fin g} {w₀ : Alphabet g}

def Check (d n : ℕ) (K η τ M θ : ℝ) :=
  ∀ {S : Sample R3 (some d)} {H : Finset (Edge S)} {P : ListData S n K} (a : Bool),
    Coded P H 6 η → roles H → transverse P H η a →
    (∀ e ∈ H, P.D e ≤ τ) → one_large P H M ∧ ContactOrder.few P H M θ

def Both (P : ListData S n K) (f : Z → Edge S) (V : Bool → Z → β) (F : Finset Z)
    (D : Z → ℝ) (M M₀ θ : ℝ) :=
  ∀ a, ∀ e ∈ F, More V F a (Large D M₀) e →
    one_large P (F.image f) M ∧ ContactOrder.few P (F.image f) M θ

theorem both (p : Limits η M M₀) (w : Model T V F P f) (q : Coded P (F.image f) 6 η)
    (c : Colors T F r s) (h : ∀ e ∈ F, T.D e ≤ τ) (g : Check d n K η τ M θ) :
    Both P f V F T.D M M₀ θ := by
  intro a e m l
  refine g a q (w.roles c) (crossing p w q m l) ?_
  intro x i
  obtain ⟨x,j,rfl⟩ := mem_image.mp i
  rw [w.chord j]
  exact h _ j

theorem one (p : Limits η M M₀) (w : Model T V F P f) (q : Far P (F.image f) 6 η)
    (u : Both P f V F T.D M M₀ θ) : One V F (Large T.D M₀) :=
  fun _ m l r => (u _ _ m l).1 _ (mem_image_of_mem f m)
    (bigger p w q m l) (bigger p w q m r)

end
end Voronoi.WideStars
