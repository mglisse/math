import Voronoi.LocalMount.Keys

/-!
# Counting all marks under one local test
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

open Tier Towers Budget
variable {f g x y : ℕ → ℕ}

/-- The order of quantifiers allows the test costs to depend on the
packing bound for partner labels, even if the radius split varies by edge. -/
theorem per_pair (d : ℕ) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] :
    ∃ L : ℕ, ∀ {x y : ℕ → ℕ} {G : ℝ}, 1 ≤ G → Rate .height 0 x → Rate .height 1 y →
    ∃ C : ℕ, ∀ h (S : Sample R3 (some d)), S.n ≤ 2^h → Fintype.card (Time S) ≤ 2^h →
      Realizes S.M (Guard.band S) Y h L (x h) (y h) G →
      S.M.card ≤ (support S.M).card * 2^((logStar h+2)^C) := by
  obtain ⟨D,a⟩ := Spatial.packing ((Y × Data) × ℝ) (8*3+2)
  obtain ⟨K,b,g,s,l,t,f⟩ := single d (D*2)
  refine ⟨D*2,?_⟩
  intro x y G o u v
  obtain ⟨m,c⟩ := Spatial.packing ((Y × Data) × ℝ) (8*(3*(16*max K G))+2)
  obtain ⟨C,r⟩ := LocalRings.per_pair (.const D) (.const m) (l.add u) (t.add v)
  refine ⟨C,?_⟩
  intro h S size card w
  obtain ⟨p,q⟩ := prepare (zero_le_one.trans o) w
  obtain ⟨j,test⟩ := f h
  have z := s.trans (le_max_left K G)
  have geo := combined z j size card (test.gap s (le_max_left ..)) p (q.gap (le_max_right ..))
  exact r h (by norm_num) a (by linarith only [z]) c p.unique p.comparable
    (Nat.add_pos_left j _) geo size card (supported S) (ContactOrder.small S) S.small S.M
    (fun _ m => full m)

end
end Voronoi.LocalMount
