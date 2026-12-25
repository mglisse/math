import Voronoi.ShortCore.Cuts

/-!
# It suffices to count a graph on which every core chord is long
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

open Log.Cut.Overlap (mass_mono Thin)

theorem split (Y : Z → Prop)
    (p : ∀ F ⊆ E, (∀ e ∈ F, Y e) → ThinAt V F J)
    (q : ∀ F ⊆ E, (∀ e ∈ F, ¬Y e) → ThinAt V F M) :
    ThinAt V E (J+M) := by
  have j := p (E.filter Y) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
  have l := q (E.filter (fun x => ¬Y x)) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
  unfold ThinAt Thin at *
  rw [add_mul]
  exact (card_filter_add_card_filter_not (s:=E) Y).symm.le.trans (Nat.add_le_add
    (j.trans (Nat.mul_le_mul_left J (mass_mono _ _ (filter_subset _ _))))
    (l.trans (Nat.mul_le_mul_left M (mass_mono _ _ (filter_subset _ _)))))

theorem count [Fintype Z] (P : Plan d η G) (size : Sized S Z h)
    (q : Valid T V E L K) (l : G ≤ K) (many : b+k+P.steps h ≤ n)
    (test : ∀ F ⊆ E, ∀ U : Table S Z b, Valid U V F L K → Long U F k → ThinAt V F J) :
    ThinAt V E (J+(L+1)^2 * P.cost h) := by
  obtain ⟨t,w,z⟩ := cuts many
  refine split (LongAt (T.pick t) k) (fun F s => test _ s _ ((q.sub s).pick t)) ?_
  intro F s x
  exact P.test size l le_rfl ((q.sub s).pick w)
    (fun e m => after P q l z (s m) (x e m))

end
end Voronoi.ShortCore
