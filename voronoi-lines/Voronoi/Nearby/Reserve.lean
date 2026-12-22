import Voronoi.Nearby.Order

/-!
# Why the first block bounds the offsets in every later block
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

variable {E : S.label → S.label → Prop} {z : Finset S.label → ℝ}

/-- Reserve a block. Keep only witnesses of the tested edges in the
remaining blocks. Each retained mark has a label with a small offset
relative to every retained diameter. -/
theorem reserve_subseries (a : Positioned S)
    (D : Series S z b K) (many : n+2 ≤ b)
    (growth : ∀ i ∈ S.M, ∀ j ∈ S.M, K*z i < z j → 201*S.d i ≤ δ*S.d j)
    (used : ∃ x y, E x y) (recurs : ∀ ⦃x y⦄, E x y → D.record x y)
    (accept : Finset S.label → S.label → Prop)
    (tag : ∀ ⦃x y⦄, E x y → ∀ ⦃i⦄, S.Hit i x y → accept i x ∨ accept i y) :
    ∃ U, ∃ h : U ⊆ S.M, U.Nonempty ∧
      (∀ i ∈ U, ∃ x ∈ i, accept i x ∧ ∀ j ∈ U, ‖(S.L x).p‖ ≤ δ*S.d j) ∧
      ∃ W : Series (S.within U h) z (n+1) K, (∃ e : Fin (n+1) → Fin b, StrictMono e ∧
        ∀ t, W.part t ⊆ D.part (e t)) ∧ ∀ ⦃x y⦄, E x y → W.record x y := by
  let first : Fin b := ⟨0,by omega⟩
  let e (u : Fin (n+1)) := Fin.castLE many u.succ
  have after (u) : first < e u := Nat.succ_pos _
  let U := S.M.filter fun i =>
    (∃ t, i ∈ D.part (e t)) ∧ ∃ x y, E x y ∧ S.Hit i x y
  have sub : U ⊆ S.M := filter_subset _ _
  have take (x y) (g : E x y) (t : Fin (n+1)) :
      ∃ i ∈ D.part (e t), i ∈ U ∧ S.Hit i x y := by
    obtain ⟨i,hi,m⟩ := recurs g (e t)
    exact ⟨i,hi,mem_filter.mpr ⟨m.mem,⟨t,hi⟩,x,y,g,m⟩,m⟩
  obtain ⟨W,sub',w⟩ := keep_subseries sub (D.part ∘ e) used (fun x y => take x y)
    (fun _ _ lt _ hi _ _ hj _ => D.gaps (Nat.succ_lt_succ lt) _ hi _ hj)
  refine ⟨U,sub,?_,?_,W,⟨e,fun _ _ lt => Nat.succ_lt_succ lt,sub'⟩,w⟩
  · obtain ⟨x,y,g⟩ := used
    obtain ⟨i,_,h,_⟩ := take _ _ g 0
    exact ⟨i,h⟩
  intro i hi
  obtain ⟨x,y,g,m⟩ := (mem_filter.mp hi).2.2
  obtain ⟨k,hk,r⟩ := recurs g first
  have off (t) (ht : t ∈ k) (j) (hj : j ∈ U) : ‖(S.L t).p‖ ≤ δ*S.d j := by
    obtain ⟨u,h⟩ := (mem_filter.mp hj).2.1
    exact ((S.L t).sizes (S.X k)).1.trans ((a k r.mem t ht).trans
      (growth k r.mem j (sub hj) (D.gaps (after u) k hk j h)))
  rcases tag g m with h|h
  · exact ⟨x,m.left,h,off x r.left⟩
  exact ⟨y,m.right,h,off y r.right⟩

theorem reserve (a : Positioned S)
    (D : Series S z b K) (many : n+2 ≤ b)
    (growth : ∀ i ∈ S.M, ∀ j ∈ S.M, K*z i < z j → 201*S.d i ≤ δ*S.d j)
    (used : ∃ x y, E x y) (recurs : ∀ ⦃x y⦄, E x y → D.record x y)
    (accept : Finset S.label → S.label → Prop)
    (tag : ∀ ⦃x y⦄, E x y → ∀ ⦃i⦄, S.Hit i x y → accept i x ∨ accept i y) :
    ∃ U, ∃ h : U ⊆ S.M, U.Nonempty ∧
      (∀ i ∈ U, ∃ x ∈ i, accept i x ∧ ∀ j ∈ U, ‖(S.L x).p‖ ≤ δ*S.d j) ∧
      ∃ W : Series (S.within U h) z (n+1) K, ∀ ⦃x y⦄, E x y → W.record x y := by
  obtain ⟨U,h,u,b,W,_,e⟩ := reserve_subseries a D many growth used recurs accept tag
  exact ⟨U,h,u,b,W,e⟩

end
end Voronoi.Nearby
