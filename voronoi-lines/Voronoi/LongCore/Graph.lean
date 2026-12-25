import Voronoi.LongCore.Words

/-!
# A constant number of steps for all edges with long chords
-/

namespace Voronoi.LongCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression WideStars Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

/-- The gap and the number of steps are absolute for fixed exposure.
Each repeated partner costs at most a quadratic factor. -/
theorem graph (d : ℕ) :
    ∃ b k J : ℕ, 0 < b ∧
    ∀ {S : Sample R3 (some d)} {Z β : Type} {L n : ℕ} {V : Bool → Z → β} {E : Finset Z}
      {T : Table S Z n}, b ≤ n → Valid T V E L (2^k) →
      ShortCore.Long T E k → ThinAt V E ((L+1)^2 * J) := by
  obtain ⟨m,J,R,η,_,_,p,y⟩ := words d
  obtain ⟨k,w⟩ := pow_unbounded_of_one_lt (max R (1/η)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨big,high⟩ := max_le_iff.mp w.le
  have tiny : 1 ≤ η*2^k := by rw [mul_comm]; exact (div_le_iff₀ p).mp high
  refine ⟨LocalLists.length m,k,J,Nat.succ_pos _,?_⟩
  intro S Z β L n V E T size q l
  refine GraphCopies.classes q.copies ?_
  intro F s t
  obtain ⟨f,x⟩ := LocalLists.ready (q.sub s) (fun _ i => l _ (s i)) t tiny size
  exact y big x

end
end Voronoi.LongCore
