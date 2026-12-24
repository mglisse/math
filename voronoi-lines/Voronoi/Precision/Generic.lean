import Voronoi.Precision.Inside
import Voronoi.Exposure.Payment

/-!
# A common bound for generic perturbations and tested quartets
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}
open Arbitrary Filter
open scoped Topology
variable {B₀ : ι → Site R3} {j₀ : Type} {v₀ : j₀ ↪ ι}

def budget (k q n : ℕ) := (q+4)*(Nat.log 2 (levels n)+2)^k

theorem positive (k q n : ℕ) : 1 ≤ budget k q n :=
  Nat.mul_pos (by omega) (pow_pos (by omega) _)

theorem restricted_budget {f : ℕ → ℕ} (a : ∀ l, f l ≤ (Nat.log 2 l+2)^k₀)
    (h : m ≤ n) : (q+1+3)*f (levels m) ≤ budget k₀ q n := by
  have b : levels m ≤ levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left h 4))
  exact Nat.mul_le_mul_left (q+4) ((a _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.log_mono_right b) 2) _))

/-- Only one more angular band is needed, uniformly over all restrictions.
For the tested quartets we use the original input itself. -/
theorem nearby :
    ∃ k : ℕ, ∀ {ι : Type} [Fintype ι] (L : ι → Site R3) (q : ℕ),
      Distinct L → DistinctDirections L q →
      NearCost L (budget k q (Fintype.card ι)) ∧ Germ.Records L (budget k q (Fintype.card ι)) := by
  obtain ⟨f,s,h⟩ := snapshot
  obtain ⟨g,u,t⟩ := restricted (χ:=some Germ.limit)
  obtain ⟨k,w⟩ := (s.add u).bound
  refine ⟨k,?_⟩
  intro ι _ L q d ang
  constructor
  · intro α _ e R
    have z := restricted_budget (f:=f) (k₀:=k) (q:=q)
      (fun l => (Nat.le_add_right (f l) (g l)).trans (w l)) (Fintype.card_le_of_injective e e.injective)
    filter_upwards [ang.near d R] with B v pos gen
    have b := h pos _ gen _ _ (v.restrict e)
    have c := Nat.mul_le_mul_right (Fintype.card α ^ 2) z
    exact ⟨fun M a => (b.three M a).trans c,b.four.trans c⟩
  intro α _ _ e pos dist M X c r _
  obtain ⟨a⟩ := Exposure.data r
  let S : Sample R3 (some Germ.limit) := ⟨α,pos,L ∘ e,dist,2,by decide,le_rfl,M,a⟩
  let R := extent (S.M.image S.X)
  have z := restricted_budget (f:=g) (k₀:=k) (q:=q)
    (fun l => (Nat.le_add_left (g l) (f l)).trans (w l)) (Fintype.card_le_of_injective e e.injective)
  refine (t S _ _ ((ang.near d R).self_of_nhds.restrict e) ?_).trans (Nat.mul_le_mul_right _ z)
  intro i mi
  exact (le_add_of_nonneg_right zero_le_one).trans (extent_le (mem_image_of_mem S.X mi))

end
end Voronoi.Precision
