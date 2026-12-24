import Voronoi.Guides.Order

/-!
# The remaining cost of a selection under the graph test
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
variable {time : ↥S.M → ℕ} {a₀ b₀ : S.label → Finset ℕ}
    {e : S.label × S.label} {I : Finset (S.label × S.label)}
variable {o₁ o₂ : Bool} {J : ℕ}

def total (D m h J : ℕ) := Short.price m h * (1 + J * (bill D * 2))

theorem slow {p : ℕ → ℕ} (a : Slow p) (D m : ℕ) :
    Slow (fun h => total D m h (p h)) :=
  (Short.slow m).mul ((Slow.const 1).add (a.mul (.const (bill D*2))))

theorem estimate (d : Column S a t A n b r x y z u g o o')
    (d₀ : Column S a t A n b r y x z v g o₁ o₂) (loc : Placed S t A s)
    (pay₀ : Listed A U x y s) (plot₀ : Plot S B x y q)
    (sub : B ⊆ A) (gap : Spaced S t B r x y)
    (o₀ : Branches.Traversal w) (pack : Spatial.Packing (R3 × ℝ) 1600 D)
    (a₁ : Signals S t B r x y (U.card*Markers.fee*3))
    (a₂ : Signals S t B r y x (U.card*Markers.fee*3))
    (test : Test B x y (w ∘ q) m J) :
    B.card ≤ U.card*total D m (levels S.n) J := by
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
  obtain ⟨p,hp,c,r₁⟩ := Guides.charge d loc plot₀ sub gap o₀ pack records a₁ mem
  obtain ⟨r,hr,l,r₂⟩ := Guides.charge d₀ loc plot₀.flip sub gap.flip o₀ pack flip a₂ mem
  obtain ⟨valid,cost⟩ := join hp hr c l
  have g₁ := Short.valid m (levels S.n) size (available (I:=E)) valid (limit test)
    (charged r₁ r₂)
  have eq : Timeline.mass E (reads B x y time) = B.card :=
    mass (fun _ hi _ hk => coincidence d loc plot₀ sub gap o₀ hi hk)
  rw [eq] at g₁
  refine g₁.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ base)
    (Nat.mul_le_mul_left _ cost)).trans_eq ?_)
  unfold total
  ring

end
end Voronoi.Guides
