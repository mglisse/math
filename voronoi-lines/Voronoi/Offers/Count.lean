import Voronoi.Offers.Edges
import Voronoi.Departure.Net

/-!
# An edge bound charged to a set of candidate points
-/

namespace Voronoi.Offers

open Finset Exponent Departure Axial Farthest
open scoped Classical
noncomputable section

variable {ι κ : Type} {V : Finset ι} {p : ι → κ} {Z : ι → R3} {r : ι → ℕ}
variable {a b d i j : ι} {x y z : κ} {L : κ → Site R3} {T : κ → R3}
variable {w : κ → κ → ι} {N Q X : R3} {ε δ ρ : ℝ} {C : Departure.Gauge}
variable {n m q : ℕ} {l u : Fin n → ℝ} {G F : κ → κ → Prop}
variable {E : Finset (κ × κ)}
open Height

def Axes (V : Finset ι) (p : ι → κ) (L : κ → Site R3) :=
  Directions (V.image p) L

theorem directed [LinearOrder ι] {forward : κ → κ → Prop}
    (A : Departure.Net C) {l u : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l k) (valid : ∀ k, l k ≤ u k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*u k ≤ l j)
    (D : Axes V p L)
    (base : ∀ i ∈ V, (L (p i)).foot (Z i) = Z i)
    (apart : ∀ a ∈ V, ∀ b ∈ V, p a ≠ p b → Z a ≠ Z b)
    (size : V.card ≤ m) (roles : ∀ e ∈ E, forward e.1 e.2 ∧ ¬forward e.2 e.1)
    (obs : ∀ e ∈ E, Offered V p Z L N e.1 e.2 (C.ε/2) l u) :
    E.card ≤ A.cost m * V.card := by
  by_cases ne : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨e,he⟩ := ne
  haveI : Nonempty ι := by
    obtain ⟨_,u,_⟩ := obs e he
    obtain ⟨i,_⟩ := u _ (.inl rfl)
    exact ⟨i⟩
  obtain ⟨r,h⟩ := Farthest.priority V p Z
  obtain ⟨w,v⟩ := assignment h (show 0 < A.steps from Nat.succ_pos _) (half_pos C.pos) roles obs
  rw [show 2*(C.ε/2) = C.ε by ring] at v
  have diff : ∀ e ∈ E, e.1 ≠ e.2 := by
    intro e m eq
    have a := (roles e m).1
    exact (roles e m).2 (by rw [eq] at a ⊢; exact a)
  have allow := v.allow diff
  rw [← card_image_of_injOn v.inj]
  refine A.routed (L:=L ∘ p) (M:=L) unit pos valid gap (route V p Z r w) D
    (fun _ => rfl) allow base size v.ends ?_ v.see
  intro o u
  obtain ⟨a,b⟩ := mem_product.mp (v.ends u)
  exact apart _ a _ b (allow o u).1

theorem count [LinearOrder ι] [LinearOrder κ]
    (A : Departure.Net C) {l u : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l k) (valid : ∀ k, l k ≤ u k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*u k ≤ l j)
    (D : Axes V p L)
    (base : ∀ i ∈ V, (L (p i)).foot (Z i) = Z i)
    (apart : ∀ a ∈ V, ∀ b ∈ V, p a ≠ p b → Z a ≠ Z b)
    (size : V.card ≤ m) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, Offered V p Z L N e.1 e.2 (C.ε/2) l u) :
    E.card ≤ 2*A.cost m * V.card := by
  let F := E.filter (fun e => e.1 < e.2)
  let G := E.filter (fun e => e.2 < e.1)
  have sub : E ⊆ F ∪ G := by
    intro e m
    rcases (diff _ m).lt_or_gt with t|t
    · exact mem_union_left _ (mem_filter.mpr ⟨m,t⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,t⟩)
  rw [mul_assoc,two_mul]
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (directed (forward:=fun x y => x < y) A unit pos valid gap D base
    apart size ?_ (fun _ m => obs _ (mem_filter.mp m).1))
    (directed (forward:=fun x y => y < x) A unit pos valid gap D base
      apart size ?_ (fun _ m => obs _ (mem_filter.mp m).1))
  · exact fun _ m => ⟨(mem_filter.mp m).2,(mem_filter.mp m).2.not_gt⟩
  exact fun _ m => ⟨(mem_filter.mp m).2,(mem_filter.mp m).2.not_gt⟩

end
end Voronoi.Offers
