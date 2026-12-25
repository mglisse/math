import Voronoi.MovingPairs.Exponents

/-!
# A weighted estimate for every moving graph of skew lines
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

open Tier Towers

variable {f g : ℕ → ℕ} {n₀ m₀ n m d b : ℕ}

open Movers (meets)

theorem weighted :
    ∃ C : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α]
      {A : α → Site R3} {left : α → Prop} {E : Finset (α × α)} {b : ℕ} {L R : Fin b → ℝ},
      Skew A → (∀ e ∈ E, left e.1 ∧ ¬left e.2) →
      power C (Fintype.card α) ≤ b →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ R t) → (∀ ⦃t u⦄, t < u → 100*R t < L u) →
      (∀ e ∈ E, ∀ t, meets A e.1 e.2 (L t) (R t)) →
      Timeline.Cheap E (2^power C (Fintype.card α)) := by
  obtain ⟨d,g,ax⟩ := axes
  obtain ⟨n,p⟩ := finite_paths
  obtain ⟨m,c⟩ := Log.Gate.codes
  obtain ⟨n₀,m₀,_,s⟩ := PlaneCuts.uniform
  obtain ⟨C,t⟩ := exponents n₀ m₀ n m d
  refine ⟨C,?_⟩
  intro α _ _ A left E b L R sk lr big pos cap gaps w
  let N := Fintype.card α
  let u : Fin (steps n₀ n m N) ↪o Fin b := Fin.castLEOrderEmb ((t N).1.trans big)
  have size : N^4 ≤ 2^(N^4) := Nat.lt_two_pow_self.le
  have z := moving (F:=fun i j => (i,j) ∈ E) (q:=N^4) (left:=left)
    (J:=depth N) (L:=L ∘ u) (R:=R ∘ u) ax s p c sk size (enough N)
    (le_refl _) (fun _ _ h => lr _ h) (fun i => pos (u i)) (fun i => cap (u i))
    (fun _ _ h => gaps (u.strictMono h)) (fun _ _ h i => w _ h (u i))
  have many : (univ : Finset α).card ≤ 2^(N^4) := by
    rw [card_univ]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size
  intro f
  exact (Orders.cheap z many (E:=E) (fun _ m => m) f).trans (Nat.mul_le_mul_right _ (t N).2)

end
end Voronoi.MovingPairs
