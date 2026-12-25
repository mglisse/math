import Voronoi.RadiusBand.Samples
import Voronoi.TwoScales.Place

/-!
# Counting projections of a recorded sample in a single exponential
-/

namespace Voronoi.PathScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R : ℝ} {a f g : ℕ → ℕ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {marks : Finset S.label → Finset γ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

open Subsets
variable {β : Type}

theorem bills {P : Subsets.Test β} (stable : Stable P)
    (b : Guard.Bound (χ:=some d) (Valid P) (Rate .height 1)) :
    ∃ u, Rate .height 1 u ∧ Bill (some d) P u := by
  obtain ⟨f,s,g⟩ := b
  obtain ⟨v,a₀,y⟩ := RadiusBand.cover s
  refine ⟨v,a₀,?_⟩
  intro S F c W h
  rcases W.eq_empty_or_nonempty with z|⟨J,t⟩
  · simp [z]
  obtain ⟨X,r,v,a,l,q⟩ := projection h
  obtain ⟨w,j,u⟩ := (h J t).size
  let pred := fun x => S.color x ∈ F
  have keep : ∀ T ∈ W, ∀ x ∈ T, pred x := fun _ hT => (h _ hT).keep
  obtain ⟨p,hp⟩ := restrict_colors r v a l (show F.card = F.card-2+2 by omega)
  have pos : 1 ≤ Fintype.card (Subtype pred) := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < J.card)
    exact Fintype.card_pos_iff.mpr ⟨⟨x,keep J t _ hx⟩⟩
  let R : Sample R3 (some d) := ⟨Subtype pred,pos,fun x => S.L x.val,
    fun i j ne => S.sites i.val j.val (fun e => ne (Subtype.ext e)),
    F.card-2,by omega,by omega,W.image (Finset.subtype pred),p⟩
  have z : Valid P R := by
    refine ⟨c,?_⟩
    intro T m
    obtain ⟨i,e,rfl⟩ := mem_image.mp m
    change P c (fun x : Subtype pred => S.L x.val) (i.subtype pred) (p.center (i.subtype pred))
    rw [hp i e]
    exact stable (keep i e) (q i e)
  have high : levels R.n ≤ levels S.n := Nat.succ_le_succ
    (Nat.log_mono_right (Nat.pow_le_pow_left (Fintype.card_subtype_le pred) _))
  exact (card_restrict keep).symm.le.trans ((g R z).trans (Nat.mul_le_mul (cost_restrict W pred)
    (y high)))

end
end Voronoi.PathScales
