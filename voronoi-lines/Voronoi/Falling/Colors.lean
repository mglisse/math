import Voronoi.Falling.Change

/-!
# Reusing the residual colors in every width band
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def Close (S : Sample R3 χ) (ε : ℝ) (h : Finset S.label → ℝ) (tag : Keys S n) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j, ∀ u ∈ i, u ∈ j →
    h i = h j → tag i x = tag j y →
    ‖Height.h (S.L u).u (S.Q j y-S.Q i x)‖ ≤ ε/100*h i

def Coloring (ε : ℝ) (n : ℕ) :=
  ∀ (S : Sample R3 χ) (h : Finset S.label → ℝ), (∀ i ∈ S.M, 0 < h i) →
    (∀ i ∈ S.M, ∀ u ∈ i, ∀ x ∈ i, ‖(S.L u).residual (S.Q i x)‖ ≤ 2*h i) →
    ∃ tag : Keys S n, Close S ε h tag

theorem coloring (pe : 0 < ε) : ∃ n, Coloring (χ:=χ) ε n := by
  obtain ⟨n,col⟩ := FixedWidth.colors pe
  refine ⟨n,?_⟩
  intro S h ph width
  let code := fun i => if k : 0 < h i then (⟨h i,k⟩ : {r : ℝ // 0 < r}) else ⟨1,one_pos⟩
  have eq {i} (m : i ∈ S.M) : (code i).val = h i := by simp [code,ph _ m]
  let I := fun H : {r : ℝ // 0 < r} => S.M.filter fun i => h i = H.val
  have sub (H) : I H ⊆ S.M := filter_subset _ _
  have bound (H) (i) (mi : i ∈ I H) (u) (hu : u ∈ i) (x) (hx : x ∈ i) :
      ‖(S.L u).residual (S.Q i x)‖ ≤ 2*H.val := by
    rw [← (mem_filter.mp mi).2]
    exact width _ (sub _ mi) _ hu _ hx
  choose b read using fun H => col (S.within (I H) (sub H)) H.val H.property (bound H)
  refine ⟨fun i x => b (code i) i x,?_⟩
  intro i mi x hx j mj y hy u hu hv same tags
  have e : code i = code j := Subtype.ext ((eq mi).trans (same.trans (eq mj).symm))
  change b (code i) i x = b (code j) j y at tags
  rw [← e] at tags
  have r : i ∈ I (code i) := mem_filter.mpr ⟨mi,(eq mi).symm⟩
  have s : j ∈ I (code i) := mem_filter.mpr ⟨mj,same.symm.trans (eq mi).symm⟩
  rw [← eq mi]
  exact read (code i) _ r _ hx _ s _ hy _ hu hv tags

/-- Add one bit to the residual color. It chooses the sign in the
fixed frame. This lets two observations compare either role. -/
theorem signed_colors (r : Close S ε h tag) (W : R3) (e : ‖W‖ = 1)
    (V : Finset S.label → S.label → R3) :
    ∃ (l : Keys S (Fintype.card (Fin n × Bool))) (a : Fin (Fintype.card (Fin n × Bool)) → R3),
    Close S ε h l ∧ (∀ t, ‖a t‖ = 1) ∧ (∀ t u, a t = a u ∨ a t = -a u) ∧
    ∀ i x, a (l i x) = orient W (V i x) := by
  let enc := Fintype.equivFin (Fin n × Bool)
  let a := fun k => if (enc.symm k).2 then W else -W
  let l := fun i x => enc (tag i x,decide (0 ≤ inner ℝ (V i x) W))
  refine ⟨l,a,?_,?_,?_,?_⟩
  · intro i mi x hx j mj y hy u hu hv eq d
    exact r _ mi _ hx _ mj _ hy _ hu hv eq (congrArg Prod.fst (enc.injective d))
  · intro t
    unfold a
    split <;> simp [e]
  · intro i j
    unfold a
    split <;> split <;> simp
  intro i x
  simp [a,l,orient]

end
end Voronoi.Falling
