import Voronoi.Stations.Divide

/-!
# Fixing the pinned role and the two predicted signs
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
variable {u₀ v₀ : Bool} {B : Data S.label}

abbrev Letters := Bool × Bool × Bool
abbrev count (m : ℕ) := Fintype.card Letters*m
def loss (m : ℕ) (f : ℕ → ℕ) := fun j => Fintype.card Letters^(count m+1)*(16*f j)

theorem loss_slow (m : ℕ) (s : Slow f) : Slow (loss m f) :=
  (Slow.const _).mul ((Slow.const _).mul s)

abbrev PinAt (S : Sample R3 χ) (B : Data S.label) (ε s : ℝ)
    (i : Finset S.label) (x y z : S.label) :=
  Pin S (ε/100000) s (B.size i) i x y z

/-- Retain any symmetric condition on the mark chosen for an edge,
even when the two roles of that edge are exchanged. -/
theorem extract_if (U : Fin (count m+1) → Finset S.label → S.label → S.label → Prop)
    (swap : ∀ ⦃r i x y⦄, U r i x y → U r i y x)
    (cover : ∀ x y, F x y → ∀ r, ∃ i, U r i x y ∧ ∃ z, PinAt S B ε s i x y z)
    (test : ∀ (r : Fin (m+1) ↪o Fin (count m+1)) G A₀ u₀ v₀,
      Records S B ε s G A₀ u₀ v₀ → (∀ j ⦃x y⦄, G x y → U (r j) (A₀ j x y) x y) →
      Sparse univ G q (f (levels S.n))) :
    Sparse univ F q (loss m f (levels S.n)) := by
  let flag (l : Bool × Bool) j x y := ∃ i, U j i x y ∧ PinAt S B ε s i x y x ∧
    B.code i x = l.1 ∧ B.code i y = l.2
  let step (k : Letters) j x y := if k.1 then flag k.2 j y x else flag k.2 j x y
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card Letters*m)) ?_ ?_
  · intro x y g v
    obtain ⟨i,u,z,e⟩ := cover _ _ g v
    rcases e.first with rfl|rfl
    · exact ⟨(false,_,_),i,u,e,rfl,rfl⟩
    exact ⟨(true,_,_),i,swap u,⟨e.hit.symm,.inl rfl,e.near,fun _ h => e.off _ h.symm,e.small⟩,rfl,rfl⟩
  intro k r
  let G := fun x y => ∀ j, flag k.2 (r j) x y
  refine Sparse.reorder (G:=G) (Sample.by_roles (S:=S) ?_ ?_) ?_
  · intro x y h
    obtain ⟨i,_,e,_⟩ := h 0
    exact e.hit.ne_color
  · intro a b ne
    let H := S.RolesAt a b G
    choose! i u p₀ l v using fun j x y (h : H x y) => h.2.2 j
    have d : Records S B ε s H i k.2.1 k.2.2 := by
      refine ⟨⟨fun x => S.color x = a,?_⟩,fun _ _ _ e => p₀ _ _ _ e,
        fun _ _ _ e => l _ _ _ e,fun _ _ _ e => v _ _ _ e⟩
      exact fun _ _ h => ⟨h.1,fun e => ne (e.symm.trans h.2.1)⟩
    exact test r H i _ _ d (fun _ _ _ e => u _ _ _ e)
  intro x y h
  cases e : k.1
  · exact .inl fun j => by simpa only [step,e,Bool.false_eq_true,if_false] using h.2 j
  exact .inr fun j => by simpa only [step,e,if_true] using h.2 j

theorem extract (U : Fin (count m+1) → Finset (Finset S.label))
    (cover : ∀ x y, F x y → ∀ r, ∃ i ∈ U r, ∃ z, PinAt S B ε s i x y z)
    (test : ∀ (r : Fin (m+1) ↪o Fin (count m+1)) G A₀ u₀ v₀,
      Records S B ε s G A₀ u₀ v₀ → (∀ j ⦃x y⦄, G x y → A₀ j x y ∈ U (r j)) →
      Sparse univ G q (f (levels S.n))) :
    Sparse univ F q (loss m f (levels S.n)) := by
  exact extract_if (fun r i _ _ => i ∈ U r) (fun _ _ _ _ h => h) cover test

end
end Voronoi.Stations
