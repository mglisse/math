import Voronoi.Sectors.Change

/-!
# One perturbation works for all the local tests
-/

namespace Voronoi.Sectors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Polar Facing
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ} {p : Parameters R3 q} {l₁ l₂ : ℝ}

open Exposure Filter
open scoped Topology
variable {d₁ : ℕ} {S : Sample R3 (some d₁)} {F : S.label → S.label → Prop}
variable {i : Finset S.label} {x y : S.label} {Y : Layout S} {row : Rows S F n}


/-- The data requested later may depend on the perturbed family.
Both direction choices work and the original centers remain available. -/
def Uniform (Y : Layout S) (p : Parameters R3 q) (c : ℝ) (n b : ℕ) :=
  ∀ (F : S.label → S.label → Prop) (row : Rows S F n), Nonempty (Bundle p c row b) →
    ∀ o, Nonempty (Prepared Y p row b o)

theorem close (S : Sample R3 (some d₁)) :
    ∀ᶠ Y in 𝓝 (start S), ∀ x, ‖(Y.1 x).u-(S.L x).u‖ ≤ 1/4 := by
  refine eventually_all.mpr fun x => ?_
  have h : Continuous (fun Y : Layout S => ‖(Y.1 x).u-(S.L x).u‖) := by fun_prop
  exact ((h.continuousAt (x:=start S)).eventually_lt_const
    (by change ‖(S.L x).u-(S.L x).u‖ < 1/4; norm_num : _ < (1:ℝ)/4)).mono fun _ e => e.le

theorem uniform (S : Sample R3 (some d₁)) (p : Parameters R3 q)
    (a : Setup c ε η J) (n b : ℕ) :
    ∀ᶠ Y in 𝓝 (start S), Uniform Y p c n b := by
  unfold Uniform
  refine eventually_all.mpr fun F => eventually_all.mpr fun row => ?_
  by_cases ne : Nonempty (Bundle p c row b)
  · obtain ⟨u⟩ := ne
    have d : ∀ᶠ Y in 𝓝 (start S), ∀ i e,
        Kept Y p u.f (u.A i) (u.C i) (row (u.step i) e) e.val.1 e.val.2 :=
      eventually_all.mpr fun i => eventually_all.mpr fun e => (u.sees i e).persists
    filter_upwards [d,close S] with Y g h _
    exact u.orient a g h
  exact Eventually.of_forall fun _ h => (ne h).elim

theorem realize (S : Sample R3 (some d₁)) (p : Parameters R3 q)
    (a : Setup c ε η J) (n b : ℕ) :
    ∃ Y, Uniform (S:=S) Y p c n b ∧ Good Y (fun _ _ _ _ _ => True) :=
  Exposure.realize (uniform S p a n b)

end
end Voronoi.Sectors
