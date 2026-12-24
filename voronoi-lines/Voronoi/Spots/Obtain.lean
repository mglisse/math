import Voronoi.Spots.Bill
import Voronoi.OneBand.Prices
import Voronoi.Once.Calendar

/-!
# Point lists at every fixed logarithmic depth
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors
open Tickets
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {I J : Finset (Finset S.label)} {A : Finset R3} {ε : ℝ} {M : Motion χ}
variable {F B k n h D r : ℕ} {a : Trio (Finset S.label) S.label}
variable {e : Finset S.label → S.label × S.label}


abbrev points (S : Sample R3 χ) := S.M.biUnion (feet S)

theorem collected (S : Sample R3 χ) (p : Spatial.Packing R3 8 B)
    (mk : 0 < k) (q : Spatial.Packing R3 (2*16^k+2) D)
    (pack : Spatial.Packing R3 (200*(4*16^k)+2) F) (large : 512 ≤ 16^k * ε)
    (three : ∀ i ∈ S.M, i.card = 3)
    (z : Depot.Allowed (levels S.n) n (length F M.need) (density (M.price M.need (levels S.n)))) :
    ∃ H : Finset ((S.label × S.label) × R3),
      H.card ≤ (support S.M).card * (Fintype.card (Palette B k D) * bill n) ∧
        Good S S.M (points S) ε H := by
  have full (i) (m : i ∈ S.M) : (feet S i).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [three _ m]; decide : 0 < i.card)
    exact ⟨_,mem_feet hx⟩
  have sub (i) (m : i ∈ S.M) : feet S i ⊆ points S :=
    fun z hz => mem_biUnion.mpr ⟨i,m,hz⟩
  have pos (i) (m : i ∈ S.M) : 0 < Spatial.width (feet S i) :=
    (exact_width m).symm ▸ S.positive_d _ m
  obtain ⟨c,u⟩ := layouts (points S) p mk q pack large full sub pos
  choose H size hit using fun a => one_color (S:=S) (Classical.choice (u a))
    (fun i m => sub i (mem_filter.mp m).1) (filter_subset _ _)
    (fun i m => three i (mem_filter.mp m).1) z
  refine ⟨univ.biUnion H,?_,?_⟩
  · refine (Storage.union_card_le _ _ (fun j _ => size j)).trans_eq ?_
    rw [card_univ]
    ring
  intro i m x hx y hy d
  obtain ⟨w,mw,e,g⟩ := hit (c i) i (mem_filter.mpr ⟨m,rfl⟩) x hx y hy d
  exact ⟨w,mw,e.imp (fun t => mem_biUnion.mpr ⟨_,mem_univ _,t⟩)
    (fun t => mem_biUnion.mpr ⟨_,mem_univ _,t⟩),g⟩

theorem charge {u : ℕ → ℕ} (a : Agreement.Bound r u) :
    Agreement.Bound r (fun h => bill (u h)) :=
  (Agreement.Bound.const _).mul ((((Agreement.Bound.const _).mul a).mul
    (.const _)).mul ((Agreement.Bound.const _).add ((Agreement.Bound.const _).mul
      ((Agreement.Bound.const _).mul a))))

theorem lists (χ : Option ℕ) (r : ℕ) (p : 0 < ε) :
    ∃ u, Agreement.Bound r u ∧ ∀ S : Sample R3 χ, (∀ i ∈ S.M, i.card = 3) →
      ∃ H : Finset ((S.label × S.label) × R3),
        H.card ≤ (support S.M).card * u (levels S.n) ∧ Good S S.M (points S) ε H := by
  obtain ⟨M,price⟩ := Interleave.motion χ r
  obtain ⟨b,t⟩ := pow_unbounded_of_one_lt (512/ε) (by norm_num : (1:ℝ) < 16)
  let k := b+1
  have g : 512 ≤ 16^k * ε := ((div_lt_iff₀ p).mp t).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) p.le)
  obtain ⟨B,h⟩ := Spatial.packing R3 8
  obtain ⟨D,s⟩ := Spatial.packing R3 (2*16^k+2)
  obtain ⟨F,u⟩ := Spatial.packing R3 (200*(4*16^k)+2)
  have e := Once.expense (length F M.need) (OneBand.density (price M.need))
  refine ⟨_,(Agreement.Bound.const (Fintype.card (Palette B k D))).mul (charge e),?_⟩
  exact fun S a => collected S h (Nat.succ_pos b) s u g a
    (Depot.allowed (plenty ..) le_rfl)

end
end Voronoi.Spots
