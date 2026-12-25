import Voronoi.LocalTilt.Graph

/-!
# Different edges may use different subsequences of a longer table
-/

namespace Voronoi.LocalTilt

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable StarTriples Compression ShiftAngles NearAxes
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {M D k : ℕ} {Y : Exposure.Layout S} {B : R3}
variable {N : Net k c} {a₀ : Code k}

open Log.Cut.Overlap (Thin)

theorem together (P : Z → Fin n → Prop)
    (many : ∀ e ∈ E, b ≤ (univ.filter (P e)).card)
    (test : ∀ F ⊆ E, ∀ t : Fin b ↪o Fin n, (∀ e ∈ F, ∀ i, P e (t i)) → ThinAt V F J) :
    ThinAt V E (2^n*J) := by
  let I := (univ : Finset (Fin n)).powersetCard b
  let A (U : Finset (Fin n)) := E.filter fun e => ∀ i ∈ U, P e i
  have sm : I.card ≤ 2^n := (card_le_univ _).trans_eq (by simp)
  refine Thin.mono (Thin.cover (L:=I) A (fun _ _ => filter_subset _ _) ?_ ?_)
    (Nat.mul_le_mul_right J sm)
  · intro e m
    obtain ⟨U,sub,eq⟩ := le_card_iff_exists_subset_card.mp (many _ m)
    exact ⟨U,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,
      mem_filter.mpr ⟨m,fun i h => (mem_filter.mp (sub h)).2⟩⟩
  intro U m
  have h := (mem_powersetCard.mp m).2
  exact test _ (filter_subset _ _) (U.orderEmbOfFin h)
    fun _ e i => (mem_filter.mp e).2 _ (orderEmbOfFin_mem U h i)

def SmallAt (T : Table S Z n) (c : ℝ) (e : Z) (i : Fin n) :=
  T.D e ≤ c*T.t e i false ∧ Seen S (T.C e) (T.X i e) (T.l e).1 (T.l e).2 c

theorem uniform :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∃ G : ℝ, 1 ≤ G ∧
      ∀ d : ℕ, ∃ b J : ℕ, 0 < b ∧
      ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
        {n L : ℕ} {K : ℝ} {T : Table S Z n}, G ≤ K → Valid T V E L K →
          (∀ e ∈ E, b ≤ (univ.filter (SmallAt T c e)).card) → ThinAt V E (2^n*(J*L)) := by
  obtain ⟨c₀,pc,h⟩ := graph
  refine ⟨c₀,pc,?_⟩
  intro c p small
  obtain ⟨G,large,g⟩ := h c p small
  refine ⟨G,large,?_⟩
  intro d
  obtain ⟨b,J,b₀,t⟩ := g d
  refine ⟨b,J,b₀,?_⟩
  intro S Z β E V n L K T high valid many
  refine together (SmallAt T c) many ?_
  intro F sub u w
  exact t le_rfl high ((valid.sub sub).pick u)
    ⟨fun _ m i => (w _ m i).1,fun _ m i => (w _ m i).2⟩

end
end Voronoi.LocalTilt
