import Voronoi.GuideRows.Read

/-!
# Counting representatives by the events on the two short lines
-/

namespace Voronoi.GuideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies Tier
open scoped Classical
noncomputable section

variable {d : ℕ}
variable {S : Sample R3 (some d)} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {q : ↥S.M → Node f} {o₁ o₂ : Bool} {K₀ D₀ D₁ n₀ J M : ℕ}
variable {c ε η R H G δ : ℝ} {B₀ : Stations.Data S.label}

def total (D D₀ m b h J : ℕ) := FourthGrid.fee D₀ m b h * (1 + J * (bill D * 2))

theorem estimate (d₂ : Column S a t A n b r x y z u g o o')
    (d₀ : Column S a t A n b r y x z v g o₁ o₂) (loc : Placed S t A s)
    (pay₀ : Listed A U x y s) (plot₀ : Plot S B x y q)
    (sub : B ⊆ A) (gap : Spaced S t B r x y)
    (o₀ : Branches.Traversal w) (pack : Spatial.Packing (R3 × ℝ) 1600 D)
    (a₁ : Signals S t B r x y (U.card*Markers.fee*3))
    (a₂ : Signals S t B r y x (U.card*Markers.fee*3))
    (pr : 2 ≤ R)
    (pk₀ : Spatial.Packing (R3 × ℝ) (64*(8*1+2)^4) D₀)
    (pk₁ : Spatial.Packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4) m)
    (tree : Spatial.Packing (R3 × ℝ) 32 D₁)
    (test : TopRows.Test S (fun _ => 0) (PressureJump.assignedLength A x y)
      32 R (levels S.n) (D₀*2) n₀ J) :
    B.card ≤ U.card*total D D₀ m (TopPicks.length D₁ (n₀+1)) (levels S.n) J := by
  let time := w ∘ q
  let T := B.image time
  let E := B.image (edge x y)
  have size : T.card ≤ 2^(levels S.n) := by
    refine card_image_le.trans ((card_le_univ B).trans ?_)
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have records : (B.image (record x y s)).card ≤ U.card := by
    refine card_le_card ?_
    intro z h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact pay₀ _ (sub a)
  have flip : (B.image (record y x s)).card ≤ U.card := by
    refine (Scopes.transfer ?_).trans records
    intro i _ k _ e
    obtain ⟨a,b,c⟩ := Tables.key.mp e
    exact Tables.key.mpr ⟨b,a,c⟩
  have base : E.card ≤ U.card := by
    refine (Scopes.transfer ?_).trans records
    exact fun _ _ _ _ e => congrArg Prod.fst e
  have mem : ∀ i ∈ B, w (q i) ∈ T := fun _ h => mem_image_of_mem time h
  obtain ⟨p,hp,c,r₁⟩ := Guides.charge d₂ loc plot₀ sub gap o₀ pack records a₁ mem
  obtain ⟨r,hr,l,r₂⟩ := Guides.charge d₀ loc plot₀.flip sub gap.flip o₀ pack flip a₂ mem
  obtain ⟨valid,cost⟩ := join hp hr c l
  have d₂₁ : Fintype.card S.label ≤ 2^levels S.n :=
    PathScales.names (S:=S) (by change S.n ≤ S.n^2; nlinarith [S.positive])
  have pos : 0 < TopPicks.length D₁ (n₀+1) := by unfold TopPicks.length; positivity
  have real : ∀ i ∈ T, ∃ A, w A = i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨q j,rfl⟩
  have g₁ := CellEvents.count d₂₁ size (by linarith only [pr] : 1 ≤ 16*R) pk₀ pk₁ pos
    (TopRows.geometric (by norm_num) pr tree test d₂₁)
    o₀ real (realize plot₀ sub w) (support B x y time)
    (Guides.available (I:=E)) valid (charged r₁ r₂)
  have eq : Timeline.mass E (reads B x y time) = B.card :=
    mass (fun _ hi _ hk => coincidence d₂ loc plot₀ sub gap o₀ hi hk)
  rw [eq] at g₁
  refine g₁.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ base)
    (Nat.mul_le_mul_left _ cost)).trans_eq ?_)
  unfold total
  ring

end
end Voronoi.GuideRows
