import Voronoi.WideStars.Endpoints

/-!
# Testing the exclusions on arbitrary small subsets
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

theorem local_checks (q : Ready T V E L K η) (p : Limits η M M₀) (h : 0 < n)
    (t : ChartCodes.Fine u₀ η) (v : Same T E u₀ w₀) (c : Colors T E r s)
    (b : ∀ e ∈ E, T.D e ≤ τ) (g : Check d n K η τ M θ)
    (l : F ⊆ E) (m : Small V F) :
    One V F (Large T.D M₀) ∧ ∀ a, Few V F a (Close T.D θ) (Large T.D M₀) := by
  obtain ⟨P,f,w,y⟩ := lists q p.good p.small h l m
  have r := both p w (coded w y t (v.sub l)) (r:=r) (s:=s)
    (fun _ i => c _ (l i)) (fun _ i => b _ (l i)) g
  exact ⟨one p w y r,few p w y r (q.sub l)⟩

theorem checks (q : Ready T V E L K η) (p : Limits η M M₀) (h : 0 < n)
    (t : ChartCodes.Fine u₀ η) (v : Same T E u₀ w₀) (c : Colors T E r s)
    (b : ∀ e ∈ E, T.D e ≤ τ) (g : Check d n K η τ M θ) :
    One V E (Large T.D M₀) ∧ ∀ a, Few V E a (Close T.D θ) (Large T.D M₀) := by
  have z := fun {F} (l : F ⊆ E) (m : Small V F) => local_checks q p h t v c b g l m
  exact ⟨SmallStars.one fun _ l m => (z l m).1,
    fun a => SmallStars.few fun _ l m => (z l m).2 a⟩

end
end Voronoi.WideStars
