import Voronoi.NormalRows.Fees

/-!
# Choosing the constants before the sample and copy bound
-/

namespace Voronoi.NormalRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

theorem build (d : ℕ) (W : ℝ) :
    ∃ M c K : ℝ, W ≤ M ∧ Nonempty (Scheme d M c K) := by
  obtain ⟨c₀,v,a⟩ := AngularRows.graph
  let c := min c₀ 1
  have pc := lt_min v zero_lt_one
  obtain ⟨G,_,s⟩ := a c pc (min_le_left _ _)
  obtain ⟨b,J,_,u⟩ := s d
  obtain ⟨P⟩ := OpposedRows.plan d
  let M := max W (10000/c)
  let K := max (100000000000000000000*M) (4*G)
  have f : 10000 ≤ c*M := by
    rw [mul_comm]
    exact (div_le_iff₀ pc).mp (le_max_right _ _)
  have g : G ≤ K/4 := by
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 4)]
    exact le_max_right _ _
  exact ⟨M,c,K,le_max_left _ _,
    ⟨⟨⟨pc,min_le_right _ _,f,le_max_left _ _⟩,P,b,J,fun l => u l g⟩⟩⟩

end
end Voronoi.NormalRows
