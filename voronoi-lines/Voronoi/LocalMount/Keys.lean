import Voronoi.LocalMount.Combined

/-!
# A common position that identifies the dyadic radius band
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

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem prepare (s : 0 ≤ K) (w : Realizes S.M (Guard.band S) Y h L n J K) :
    ∃ p : Base S Y, LocalKeys.Test S.M p.key h L n J K := by
  obtain ⟨v,t,r⟩ := w
  obtain ⟨c,y⟩ := Mount.numbers v
  obtain ⟨p,hp⟩ := Ribbon.plan (S:=S) (c:=c)
    (fun i a j b d => r i a j b ((y _ _).mpr d))
  obtain ⟨R,l⟩ := p.unit_exists
  obtain ⟨u,test,eq,sep⟩ := LocalKeys.prepare t s R
  exact ⟨⟨p,u,fun i j => by rw [hp,eq,y],R,l,sep⟩,test⟩

open Tier ShortCore

theorem single (d L : ℕ) :
    ∃ (K : ℝ) (b g : ℕ → ℕ), 1 ≤ K ∧ Rate .height 0 b ∧ Rate .height 1 g ∧
      ∀ h, 0 < b h ∧ Bands d h L (b h) (g h) K := by
  obtain ⟨η,K,s⟩ := plans
  obtain ⟨P⟩ := s d
  obtain ⟨a⟩ := LongCore.test d L
  refine ⟨K,_,_,one_le_two.trans P.grow,P.rows_rate a.length a.scales,P.bill_rate L a.single,?_⟩
  intro h
  refine ⟨P.rows_pos _ _ h,?_⟩
  intro S Z β _ V E T size q
  exact ShortCore.count (b:=span (a.steps h) (a.depth h)) (k:=a.depth h)
    P size q le_rfl le_rfl
    (fun _ _ _ l g => apply_check P.grow size l g (a.test h S))

end
end Voronoi.LocalMount
