import Voronoi.ParallelPlanes.Avoid

/-!
# Applying the linear slice in the translated frame
-/

namespace Voronoi.ParallelPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall RowPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {l u p z a c : ℝ} {L H B : Fin b → ℝ} {t : Fin b}
open scoped Topology

def fee (d n J b : ℕ) := 16 * StraightSlice.orderCost d n J b

theorem crossing {P Q : Fin b → ℝ} (unit : ‖N‖ = 1) (g : Active S N)
    (paths : Paths n)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (many : StraightSlice.horizontal d n J ≤ b)
    (sep : ∀ ⦃i j⦄, i < j → H i < L j)
    (ord : ∀ ⦃i j⦄, i < j → Q i < P j)
    (a : Cross S F N s L H P Q) :
    Sparse univ F q (fee d n J b) := by
  by_cases e : ∃ i j, F i j
  case neg => exact Sparse.empty fun i j u => e ⟨i,j,u⟩
  obtain ⟨x,y,u⟩ := e
  have fit (t : Fin b) : L t ≤ H t := by
    obtain ⟨_,_,p⟩ := a u t
    exact (p x (.inl rfl)).1.le.trans (p x (.inl rfl)).2.le
  obtain ⟨B,h₀,h₁,v⟩ := avoid g sep
  have height : StrictMono B := fun _ j t => ((h₁ t).trans_le (fit j)).trans (h₀ j)
  have diff ⦃i j⦄ (w : F i j) : S.color i ≠ S.color j := by
    obtain ⟨_,p,_⟩ := a w ⟨0,(Nat.succ_pos _).trans_le many⟩
    exact p.hit.ne_color
  refine Sample.by_roles diff ?_
  intro r r' ne
  refine StraightSlice.vertical (s:=s) ⟨ne,fun _ _ z => ⟨z.1,z.2.1⟩⟩
    unit g paths size cap many ord height v ?_
  intro i j w t
  obtain ⟨W,p,c⟩ := a w.2.2 t
  exact ⟨W,p,track g h₀ h₁ (c _ (.inl rfl)),track g h₀ h₁ (c _ (.inr rfl))⟩

end
end Voronoi.ParallelPlanes
