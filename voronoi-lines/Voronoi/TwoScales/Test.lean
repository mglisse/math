import Voronoi.TwoScales.Table

/-!
# What is needed when one contact stays close to the common center
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

def Test (S : Sample R3 χ) (π₀ : β → S.label) (name : S.label → S.label → β)
    (F : S.label → S.label → Prop) (L₀ : Finset S.label → S.label → S.label → ℝ)
    (R : ℝ) (m D : ℕ) :=
  ∀ (G : S.label → S.label → Prop), (∀ ⦃x y⦄, G x y → F x y) →
    ∀ {O n} {W₀ : Chords.Table S n} {e : Bool}, m ≤ n → Pinned S O G L₀ W₀ R e →
      Price π₀ name G D

def words (V : Motion χ) (m : ℕ) := Fintype.card (Option Bool)*(V.need+m)+1

def cost (V : Motion χ) (m : ℕ) (g : ℕ → ℕ) (h : ℕ) :=
  (density (V.price (V.need+m+1) h)+g h) *
    (2*Fintype.card (Option Bool)^words V m)

theorem slow_cost (V : Motion χ) (m : ℕ) {g : ℕ → ℕ} (p : Slow g) :
    Slow (cost V m g) :=
  (((V.slow _).density).add p).mul (Slow.const _)

variable {g : ℕ → ℕ}

theorem price (V : Motion χ) {W₀ : Chords.Table S (words V m)}
    {d : Annuli (words V m) (ratio C R)}
    (p : Table S O F L₀ W₀ C R d) (sub : ∀ ⦃x y⦄, F x y → G x y)
    (test : Test S π₀ name G L₀ R m (g (levels S.n))) :
    Price π₀ name F (cost V m g (levels S.n)) := by
  refine Price.steps (m:=V.need+m) (tag S O L₀ W₀) (Nat.lt_succ_self _)
    (fun x y _ i => cover S O L₀ W₀ i x y) ?_
  intro key f
  let W := fun x y => F x y ∧ ∀ t, tag S O L₀ W₀ key (f t) x y
  have b : ∀ ⦃x y⦄, W x y → F x y := fun _ _ h => h.1
  cases key with
  | none =>
    exact (p.move V (by omega) f b (fun _ _ h => h.2)).grow (Nat.le_add_right _ _)
  | some e =>
    exact (test W (fun _ _ h => sub (b h)) (by omega : m ≤ V.need+m+1)
      (p.pin (e:=e) f b (fun _ _ h => h.2))).grow (Nat.le_add_left _ _)

end
end Voronoi.TwoScales
