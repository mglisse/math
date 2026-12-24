import Voronoi.Guides.Gap

/-!
# When the second observation is too far to give a local return
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {p q : ↥S.M → Node f} {T : Finset ℕ} {a₁ a₂ : ℕ} {c : ℝ} {Y : R3}

theorem close_contact (d : P.Near 32 c Y) (l : W ≤ P) :
    c ≤ 16*W.radius ∧ dist W.center Y ≤ 50*W.radius := by
  have v : P.radius ≤ W.radius := f.grow (Node.higher l)
  have e : dist W.center P.center ≤ 2*W.radius := Node.close l
  constructor
  · linarith only [v,d.2.1]
  linarith only [v,e,d.2.1,d.2.2,dist_triangle_right W.center Y P.center]

theorem returns (d : Plot S B x y q) (hi : i ∈ B) (hk : k ∈ B)
    (e : edge x y k = edge x y i) (h : t i.val ≤ t k.val)
    (l : W ≤ q i) (m : W ≤ q k) (v₀ : W.radius ≤ 10^27*t i.val) :
    Link S t x y i k := by
  obtain ⟨c,m₀⟩ := Prod.mk.inj e
  have g : 100*W.radius ≤ 10^40*t i.val := by linarith only [W.pos,v₀]
  have z₀ : 100*W.radius ≤ 10^40*t k.val := by linarith only [g,h]
  have one {u v : ↥S.M → S.label} (a : Plot S B u v q) (s₀ : u k = u i)
      (z₁ : v k = v i) : Beacons.Near S t i.val k.val (u i) (v i) (v i) := by
    obtain ⟨x₁,x₂⟩ := close_contact ((a _ hi).near _ (.inl rfl)) l
    obtain ⟨y₁,y₂⟩ := close_contact ((a _ hk).near _ (.inl rfl)) m
    unfold Markers.span at x₁ y₁
    rw [s₀,z₁] at y₁
    rw [s₀] at y₂
    have d₀ : ‖S.Q k.val (u i)-S.Q i.val (u i)‖ ≤ 100*W.radius := by
      rw [← dist_eq_norm]
      linarith only [x₂,y₂,dist_triangle_left (S.Q k.val (u i)) (S.Q i.val (u i)) W.center]
    exact ⟨by linarith only [x₁,z₀,W.pos],by linarith only [y₁,g,W.pos],
      d₀.trans g,d₀.trans z₀⟩
  exact ⟨c,m₀,one d c m₀,one d.flip m₀ c⟩

def farGuide (w : Node f → ℕ) (T : Finset ℕ) (P : Node f) :=
  times w T P.center (100*P.radius)

variable (d : Column S a t A n b r x y z u g o o') (loc : Placed S t A s)
    (plot₀ : Plot S B x y q) (sub : B ⊆ A)
include d loc plot₀ sub

theorem divides_far (hi : i ∈ B) (hk : k ∈ B)
    (e : edge x y k = edge x y i) (h : t i.val ≤ t k.val)
    (miss : ¬ Link S t x y i k) (o₀ : Branches.Traversal w) (a₀ : w (q i) ∈ T) :
    divides (farGuide w T (s i)) (w (q i)) (w (q k)) := by
  have t₀ : Seen S a t i.val (x i) (y i) (power n (b i)) (s i).center (s i).radius :=
    ⟨(d.entry _ (sub hi)).toThin,loc _ (sub hi)⟩
  have first := (plot₀ _ hi).near _ (.inl rfl)
  unfold Markers.span at first
  have m : dist (q i).center (s i).center ≤ 5*(100*(s i).radius) := by
    linarith only [t₀.near,t₀.span,first.2.2,(s i).pos,dist_comm (S.Q i.val (x i)) (q i).center,
      dist_triangle_right (q i).center (s i).center (S.Q i.val (x i))]
  obtain ⟨W,a₁,v₁⟩ := anywhere (Q:=s i) (first.1.trans t₀.span) le_rfl m
  refine (cut o₀ a₀ v₁ ?_).sub (covered a₁)
  intro v₂
  exact False.elim (miss (returns plot₀ hi hk e h v₁ v₂ (by
    linarith only [(mem_cells.mp a₁).1,t₀.atCell.large])))

end
end Voronoi.Guides
