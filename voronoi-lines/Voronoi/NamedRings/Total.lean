import Voronoi.NamedRings.Prepare

/-!
# Charging the original support even with two fields recorded at each vertex
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}
variable [LinearOrder κ] [Fintype κ]

open Tier Towers Budget

theorem per_pair (d : ℕ) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] :
    ∃ L : ℕ, ∀ {x y : ℕ → ℕ} {G : ℝ}, 1 ≤ G → Rate .height 0 x → Rate .height 1 y →
    ∃ C : ℕ, ∀ h (S : Sample R3 (some d)), S.n ≤ 2^h → Fintype.card (Time S) ≤ 2^h →
      ∀ {κ : Type} [LinearOrder κ] [Fintype κ] {π₀ : κ → S.label} {name : S.label → S.label → κ}
        {w : Finset S.label → Finset κ}, Copies.Names S.M π₀ name w → Fintype.card κ ≤ 2^h →
        NamedKeys.Places name S.M (Guard.band S) Y h L (x h) (y h) G →
      S.M.card ≤ (support S.M).card * 2^((logStar h+2)^C) := by
  obtain ⟨D,a⟩ := Spatial.packing ((Y × Data) × ℝ) (8*3+2)
  obtain ⟨K,b,g,s,l,t,f⟩ := single d (D*2)
  refine ⟨D*2,?_⟩
  intro x y G o u v
  obtain ⟨m,c⟩ := Spatial.packing ((Y × Data) × ℝ) (8*(3*(16*max K G))+2)
  obtain ⟨C,r⟩ := LocalRings.per_pair (.const D) (.const m) (l.add u) (t.add v)
  refine ⟨C,?_⟩
  intro h S size card κ _ _ π₀ name w z₀ rank test₀
  obtain ⟨p,q⟩ := NamedRings.prepare (zero_le_one.trans o) test₀
  obtain ⟨j,test⟩ := f h
  have z := s.trans (le_max_left K G)
  have geo := NamedRings.combined z j size card z₀ rank (test.gap s (le_max_left ..)) p (q.gap (le_max_right ..))
  have dom := domain z₀
  have bound := r h (by norm_num) a (by linarith only [z]) c (dom.unique p.unique)
    (dom.comparable p.comparable) (Nat.add_pos_left j _) geo rank card (used S π₀ w)
    (NamedRings.small z₀) S.small (S.M.image w) (fun _ m => NamedRings.full z₀ m)
  rw [card_image_of_injOn z₀.inj] at bound
  exact bound.trans (Nat.mul_le_mul_right _ z₀.supported)

end
end Voronoi.NamedRings
