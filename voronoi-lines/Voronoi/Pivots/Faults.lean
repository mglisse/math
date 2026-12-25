import Voronoi.Pivots.Order

/-!
# A pair of fixed continuations costs at most k layers
-/

namespace Voronoi.Pivots

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

variable {t l u : ℕ} {R : α → ℕ} {v : α → β} {H : α → Finset ι}
open Repetition (row mid)

variable {L : Bool → α → α}

def terminal (D : ι → α → ℕ) (L : Bool → α → α) (a : Bool) :=
  fun i x => D i (L (!a) x)

theorem respect (p : Strict S P) (l : x ∈ S) (r : y ∈ S) (xy : P x y)
    (u : c x < c y) : resp P c x y :=
  ⟨fun _ => u.le,fun h => (p.diff l (p.step l r l xy h)).elim⟩

theorem few (p : Basis V E W D P k h M) (b : n ≤ h)
    (eq : V a x = V a y) (l : Arm V E P x (!a) n (L (!a) x))
    (r : Arm V E P y (!a) n (L (!a) y)) :
    (faults W (terminal D L a) P x y).card ≤ k := by
  by_contra! h
  let I := faults W (terminal D L a) P x y
  have u : I ⊆ W := filter_subset ..
  have bad (i) (m : i ∈ I) : ¬resp P (terminal D L a i) x y := (mem_filter.mp m).2
  by_cases z : x = y
  · obtain ⟨i,m⟩ := card_pos.mp ((Nat.zero_le k).trans_lt h)
    exact bad _ m (by rw [z]; exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩)
  rcases p.agree.total z with t|t
  · obtain ⟨i,m,w⟩ := p.pair b eq t l r u h
    exact bad i m (respect p.agree.strict l.root r.root t w)
  obtain ⟨i,m,w⟩ := p.pair b eq.symm t r l u h
  have v := respect (c:=terminal D L a i) p.agree.strict r.root l.root t w
  exact bad i m ⟨v.2,v.1⟩

end
end Voronoi.Pivots
