import Voronoi.LocalKeys.Pieces

/-!
# A position with two possible values
-/

namespace Voronoi.LocalBits

open Finset Exponent Exponent.Count StarTriples Compression Towers LocalKeys
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {r : Finset α → γ}

def key (a : Finset α → Prop) (i : Finset α) : ℝ := if a i then 1 else 0

omit [LinearOrder α] in
theorem same {a : Finset α → Prop} (l : key a i = key a j) : a i ↔ a j := by
  by_cases u : a i <;> by_cases v : a j <;> simp [key,u,v] at l ⊢

omit [LinearOrder α] in
theorem step {a : Finset α → Prop} (l : 0 < dist (key a i) (key a j)) :
    dist (key a i) (key a j) = 1 := by
  by_cases u : a i <;> by_cases v : a j <;> simp [key,u,v,Real.dist_eq] at l ⊢

theorem test (a : Finset α → Prop) (k₀ : 1 < K) : Test M (key a) h L 2 0 K := by
  intro Z β _ V E T size d
  rcases E.eq_empty_or_nonempty with l|⟨e,m⟩
  · rw [l]
    exact Nat.zero_le _
  have f : ∀ i, T.rad (key a) e i = 1 := fun i => step (d.pos _ m i)
  have z := d.later false _ m _ m rfl 0 1 (by decide)
  rw [f,f,mul_one] at z
  exact (k₀.not_ge z).elim

variable [MetricSpace Y]

theorem constant (o : Y) (n₀ : 0 < n)
    (u : ∀ i ∈ M, ∀ j ∈ M, r i = r j) : Realizes M r Y h L n J K := by
  refine ⟨fun _ => o,?_,fun _ l _ m _ => u _ l _ m⟩
  intro Z β _ V E T size d
  rcases E.eq_empty_or_nonempty with l|⟨e,m⟩
  · rw [l]
    exact Nat.zero_le _
  have v := d.pos _ m ⟨0,n₀⟩
  simp [Rows.rad] at v

end
end Voronoi.LocalBits
