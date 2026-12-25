import Voronoi.StationWalks.Walk
import Voronoi.ShortCore.Sampling

/-!
# Sampling the sequence along short walks
-/

namespace Voronoi.StationWalks

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}

def span (b k : ℕ) := ShortCore.span b (2*k)

theorem sample (h : span b k ≤ n) : ∃ t : Fin b ↪o Fin n, (∀ i, 0 < (t i).val) ∧
    ∀ ⦃i j⦄, i < j → (t i).val+2*k+1 < (t j).val := by
  obtain ⟨t,a,l⟩ := ShortCore.sample (b:=b) (k:=2*k)
  exact ⟨t.trans (Fin.castLEOrderEmb h),fun i => (Nat.zero_le _).trans_lt (a i),l⟩

theorem Signed.order (p : Signed T V E L σ) (w : Travel.Cap S U) (h : span b k ≤ n) :
    ∃ t : Fin b ↪o Fin n, Ordered (T.pick t) V E U σ k ∧
      ∀ ⦃i j⦄, i < j → (t i).val+2*k+1 < (t j).val := by
  obtain ⟨t,a,l⟩ := sample h
  exact ⟨t,fun _ _ g i j lt => p.walk (dir w) (i:=t i) (j:=t j) g (a i) (l lt),l⟩

theorem Ordered.same (p : Ordered T V E U σ k) (s : σ true = σ false) :
    Separated T V E (axis U (σ false)) k := by
  intro x y g i j lt b c
  rw [coord,coord]
  have eq : σ c = σ false := by cases c <;> first | rfl | exact s
  rw [← eq]
  exact p g lt b c

end
end Voronoi.StationWalks
