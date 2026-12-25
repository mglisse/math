import Voronoi.CourseRows.Rule

/-!
# A constant size test with two kinds of gaps
-/

namespace Voronoi.CourseRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Breadth
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

def length (q b : ℕ) := q*b+1

def cost (q b J L : ℕ) := LocalTilt.price (length q b) q (J*L)

theorem graph (cfg : Plan d b J c ε η R H) (p : Nearby T V E L w H)
    (r : Course S c ε η R w tag val φ) (tall : ∀ i ∈ S.M, S.d i ≤ S.r i)
    (s : Spaced T V E w η R) (many : length q b ≤ n) : ThinAt V E (cost q b J L) := by
  let f := Fin.castLEOrderEmb many
  have v : Fintype.card (Fin q)*b < length q b := by rw [Fintype.card_fin]; exact Nat.lt_succ_self _
  have eq : cost q b J L = LocalTilt.price (length q b) (Fintype.card (Fin q)) (J*L) := by
    rw [Fintype.card_fin]; rfl
  rw [eq]
  refine LocalTilt.layers (fun e i a => code T tag e (f i) = a)
    (fun _ _ _ => ⟨_,rfl⟩) cfg.pos v ?_
  intro F sub t a fit
  have g : Spaced (T.pick (t.trans f)) V F w η R :=
    fun _ _ m _ u eq _ _ l => s _ _ (sub m) _ (sub u) eq _ _ (f.strictMono (t.strictMono l))
  exact cfg.test (run (j₀:=a) cfg (p.restrict sub (t.trans f)) r tall g fit) le_rfl

end
end Voronoi.CourseRows
