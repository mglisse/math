import Voronoi.Incline.Framed
import Voronoi.Log.Nets

/-!
# Covering nearby endpoints when either direction can be reversed
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

abbrev Space := R3 × ℝ

def coverCost := (Spatial.packing Space 2).choose * 2 * 2

def Within (D : ℝ) (p z : Space) := dist z p ≤ 2*D ∨ dist z (-p) ≤ 2*D

def block (V : Finset ι) (P : ι → Space) (D : ℝ) (z : Space) :=
  V.filter (fun i => Within D (P i) z)

theorem cover (P : ι → Space) (V J : Finset ι) (pos : 0 < D) :
    ∃ F : Finset Space, F ⊆ J.image P ∧
      (∀ i ∈ J, ∃ z ∈ F, dist z (P i) ≤ D) ∧
      ∑ z ∈ F, (block V P D z).card ≤ coverCost * V.card := by
  obtain ⟨f,near,far⟩ := Log.thin (J.image P) D pos
  let F := (J.image P).image f
  refine ⟨F,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (near x hx).1
  · intro i mi
    exact ⟨f (P i),mem_image_of_mem f (mem_image_of_mem P mi),(near _ (mem_image_of_mem P mi)).2⟩
  have sep : Spatial.Spaced F 2 D := by
    intro W sub h
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < W.card by omega)
    obtain ⟨x',hx',rfl⟩ := mem_image.mp (sub hx)
    obtain ⟨y',hy',rfl⟩ := mem_image.mp (sub hy)
    linarith only [far _ hx' _ hy' ne,Spatial.dist_le hx hy,Spatial.nonneg W]
  let ball (p : Space) := F.filter fun z => dist z p ≤ 2*D
  have bound (p : Space) : (ball p).card ≤ (Spatial.packing Space 2).choose * 2 :=
    (Spatial.packing Space 2).choose_spec 2 D pos p _ (fun _ hz => (mem_filter.mp hz).2)
      (fun _ s => sep _ (s.trans (filter_subset _ _)))
  have two (i : ι) : (F.filter fun z => Within D (P i) z).card ≤ coverCost := by
    have d : F.filter (fun z => Within D (P i) z) = ball (P i) ∪ ball (-(P i)) := by
      ext z
      simp only [ball,mem_union,mem_filter,Within,and_or_left]
    rw [d,coverCost,mul_two]
    exact (card_union_le ..).trans (Nat.add_le_add (bound _) (bound _))
  simp only [block,card_filter]
  rw [sum_comm]
  apply (sum_le_sum (g:=fun _ => coverCost) ?_).trans
  · simp [Nat.mul_comm]
  intro i _
  simpa only [card_filter] using two i

end
end Voronoi.Incline
