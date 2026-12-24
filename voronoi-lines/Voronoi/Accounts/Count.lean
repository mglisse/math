import Voronoi.Accounts.Carry

/-!
# Counting thin triples before removing the partition hypotheses
-/

namespace Voronoi.Accounts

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
open Sheets
variable {o₁ o₂ : Bool} {K₀ : ℕ} {a₁ a₂ : ℕ → ℕ} {w₀ : ℕ → ℝ}

def Ready (S : Sample R3 χ) (c J : ℝ) (n : ℕ) :=
  ∃ a t b x y z g o o' o₁ o₂ w, Book S a t n b x y z g o o' o₁ o₂ ∧
    Paths.Group S c J a t ∧ Fixed S a b w

theorem count_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P₀.labels) (p₀ : Rising.Units P₀ c ε η J 1) :
    ∃ h, Agreement.Bound j₀ h ∧ ∀ n, Guard.Pays (χ:=χ) (fun S => Ready S c J n) h := by
  obtain ⟨f,s,d⟩ := Powers.by_paths_at V pv pz p₀
  obtain ⟨w,u,q⟩ := Precision.bound_at (χ:=χ) j₀
  obtain ⟨l,m,v⟩ := TwoScales.valid_at (χ:=χ) j₀
  obtain ⟨M,π,h,test⟩ := Synchrony.local_test_at P₀ pz p₀.pos p₀.low
  let R := max 201 (20200/(ε/100000))
  have large : 201 ≤ R := le_max_left ..
  have step : 20100 < ε/100000*R := by
    have pe := p₀.pe
    have s := (div_le_iff₀' (by positivity : 0 < ε/100000)).mp (le_max_right 201 _ :
      20200/(ε/100000) ≤ R)
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200) s
  obtain ⟨D₀,r⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2)
  obtain ⟨D,pack⟩ := Spatial.packing (R3 × ℝ) 1600
  let m₀ := Anchors.amount 0 D₀ (Annular.size V (M+1)+1)
  have pay := Annular.small_at u m (Powers.expense_at V pv (M+1) (2*Powers.rows V (M+1)) h) D m₀
  refine ⟨_,pay.mul s,?_⟩
  rintro n S ⟨a,t,b,x,y,z,g,o,o',o₁,o₂,w₀,B,G,H⟩
  have v₀ := B.carry V p₀ G H q v test large step r pack (le_refl m₀)
  exact d S a t _ G v₀

theorem count (V : Motion χ) (p₀ : Rising.Units P₀ c ε η J 1) :
    ∃ h, Repetition.Small h ∧ ∀ n, Guard.Pays (χ:=χ) (fun S => Ready S c J n) h := by
  obtain ⟨f,s,y⟩ := count_at V (fun b => (V.slow b).iterated) P₀.slow.iterated p₀
  exact ⟨f,s.small,y⟩

end
end Voronoi.Accounts
