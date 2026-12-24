import Voronoi.Annular.Move

/-!
# Turning a length gap into a pressure gap
-/

namespace Voronoi.Annular

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}
variable {c ε η R J : ℝ} {M q₀ l₀ n₀ D₀ : ℕ} {e : Bool} {π : ℕ → ℕ}
variable {F G : S.label → S.label → Prop} {W₀ : Chords.Table S n₀}
variable {B₀ : Stations.Data S.label} {I : Finset (S.label × S.label)}
variable {q : ↥S.M → Node f} {U₀ : Finset S.label} {P₀ : Angles χ}

variable {u₁ u₂ : Finset S.label} {p₁ p₂ : S.label}
open Midpoints

def Used (A : Finset ↥S.M) (x y : ↥S.M → S.label) (i : Finset S.label) (u v : S.label) :=
  ∃ k ∈ A, k.val = i ∧ x k = u ∧ y k = v

def ListedRows (A : Finset ↥S.M) (x y : ↥S.M → S.label)
    (F : S.label → S.label → Prop) (W₀ : Chords.Table S n₀) :=
  ∀ ⦃u v⦄, F u v → ∀ r, Used A x y (W₀ r u v) u v

theorem close (p : Measurements S a t) (h : S.Hit u₁ p₁ p₂) (g : S.Hit u₂ p₁ p₂)
    (gap : 201*length S u₁ p₁ p₂ ≤ length S u₂ p₁ p₂)
    (earlier : dist (S.Q u₁ p₁) O ≤ 2*length S u₁ p₁ p₂)
    (late : dist (S.Q u₂ p₁) O ≤ 2*length S u₂ p₁ p₂)
    (small : length S u₂ p₁ p₂ ≤ Tilted.start t u₁) :
    Beacons.Near S t u₁ u₂ p₁ p₂ p₂ := by
  have b := p.pt _ h.mem
  have e : length S u₂ p₁ p₂ ≤ t u₂ := (Aspect.span g.mem g.left g.right).trans (diameter_le p g.mem)
  have f₁ := length_pos h
  have k : ‖S.Q u₂ p₁-S.Q u₁ p₁‖ ≤ 5*length S u₂ p₁ p₂ := by
    rw [← dist_eq_norm]
    linarith only [earlier,late,gap,f₁,dist_triangle_right (S.Q u₂ p₁) (S.Q u₁ p₁) O]
  unfold Tilted.start at small
  constructor <;> linarith only [e,f₁,k,gap,small,b]

theorem tracking (d : Column S a t A n b r x y z u g o o') (hi : i ∈ A) (hk : k ∈ A)
    (l : Link S t x y i k)
    (gap : 201*length S i.val (x i) (y i) ≤ length S k.val (x i) (y i)) :
    2*‖motion S i.val k.val (x i) (y i)‖ ≤ length S k.val (x i) (y i) := by
  obtain ⟨_,_,p,q,m⟩ := Guides.shared d hi hk l
  rcases le_total (S.r k.val) (S.r i.val) with e|e
  · linarith only [p.tracking q m e,norm_nonneg (deviation S i.val k.val (x i) (y i))]
  rw [norm_sub_rev] at m
  have v₀ := q.tracking p m e
  have h : ‖motion S i.val k.val (x i) (y i)‖ = ‖motion S k.val i.val (x i) (y i)‖ :=
    norm_sub_rev _ _
  rw [h]
  linarith only [v₀,gap,length_pos p.hit,norm_nonneg (deviation S k.val i.val (x i) (y i))]

theorem pressure (d : Column S a t A n b r x y z u g o o') (p : Measurements S a t)
    (a₀ : Used A x y u₁ p₁ p₂) (b₀ : Used A x y u₂ p₁ p₂)
    (gap : 201*length S u₁ p₁ p₂ ≤ length S u₂ p₁ p₂)
    (earlier : ∀ z, z = p₁ ∨ z = p₂ → dist (S.Q u₁ z) O ≤ 2*length S u₁ p₁ p₂)
    (later : ∀ z, z = p₁ ∨ z = p₂ → dist (S.Q u₂ z) O ≤ 2*length S u₂ p₁ p₂)
    (late : TwoScales.Small S O (length S u₂ p₁ p₂) u₂ (TwoScales.head e p₁ p₂)) :
    Tilted.start t u₁ ≤ length S u₂ p₁ p₂ := by
  obtain ⟨i,hi,rfl,rfl,rfl⟩ := a₀
  obtain ⟨k,hk,rfl,c,m⟩ := b₀
  have h := (d.entry _ hi).hit
  have l := (d.entry _ hk).hit
  rw [c,m] at l
  by_contra! no
  apply (escape h gap earlier late).not_ge (tracking d hi hk _ gap)
  refine ⟨c,m,close p h l gap (earlier _ (.inl rfl)) (later _ (.inl rfl)) no.le,?_⟩
  have g₁ := close p h.symm l.symm (O:=O)
  rw [length_comm S i.val (y i),length_comm S k.val (y i)] at g₁
  exact g₁ gap (earlier _ (.inr rfl)) (later _ (.inr rfl)) no.le

end
end Voronoi.Annular
