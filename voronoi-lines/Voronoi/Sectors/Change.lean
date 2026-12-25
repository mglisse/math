import Voronoi.Sectors.Group

/-!
# Orienting the lines before the local frames are known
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


/-- The direction convention is global. Its choice may depend on the
sign class of edges. -/
def directed {α : Type} (D : α → Site R3) (o : Bool) (x : α) : Site R3 :=
  if o then D x else (D x).rev

theorem same {α : Type} (D : α → Site R3) (o : Bool) (x : α) :
    (D x).Same (directed D o x) := by
  cases o
  · exact ⟨rfl,.inr rfl⟩
  exact ⟨rfl,.inl rfl⟩

theorem station {α : Type} (D : α → Site R3) (o : Bool) (x : α) :
    (directed D o x).p = (D x).p := (same D o x).1

structure Prepared (Y : Layout S) (p : Parameters R3 q) (row : Rows S F n)
    (b : ℕ) (o : Bool) where
  f : Frame R3
  A : Fin b → ℝ
  C : Fin b → ℝ
  step : Fin b → Fin n
  seq : Intervals p A C
  sees : ∀ i e, Sight S p f (A i) (C i) (row (step i) e) e.val.1 e.val.2
  kept : ∀ i e, Kept Y p f (A i) (C i) (row (step i) e) e.val.1 e.val.2
  front : ∀ i ∈ S.M, ∀ x ∈ i, 0 ≤ inner ℝ (directed Y.1 o x).u f.e

theorem Bundle.orient (u : Bundle p c row b₀) (a : Setup c ε η J)
    (g : ∀ i e, Kept Y p u.f (u.A i) (u.C i) (row (u.step i) e) e.val.1 e.val.2)
    (near : ∀ x, ‖(Y.1 x).u-(S.L x).u‖ ≤ 1/4) (o : Bool) :
    Nonempty (Prepared Y p row b₀ o) := by
  refine ⟨Angular.axes u.f o,u.A,u.C,u.step,u.seq,?_,?_,?_⟩
  · intro i e
    cases o <;> exact ⟨(u.sees i e).sees,(u.sees i e).range,(u.sees i e).ray⟩
  · intro i e V
    cases o <;> exact ⟨(g i e V).1,(g i e V).2⟩
  · intro i hi x hx
    have d := (facing a (u.dir i hi x hx) (near x)).le
    cases o
    · change 0 ≤ inner ℝ (-(Y.1 x).u) (-u.f.e)
      rwa [inner_neg_left,inner_neg_right,neg_neg]
    exact d

end
end Voronoi.Sectors
