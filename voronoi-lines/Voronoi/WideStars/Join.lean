import Voronoi.WideStars.Local

/-!
# A uniform test for one class of directions
-/

namespace Voronoi.WideStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression SmallStars ThinCodes
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {M M₀ θ : ℝ} {g : ℕ} {u₀ : R3 → Fin g} {w₀ : Alphabet g}

def CodedBound (d : ℕ) :=
  ∃ (n J : ℕ) (R η : ℝ), 0 < n ∧ 1 ≤ R ∧ 0 < η ∧
    ∀ {S : Sample R3 (some d)} {Z β : Type} {L g : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z} {K : ℝ} {r s : Fin (S.k+2)}
      {u : R3 → Fin g} {w : Alphabet g},
      R ≤ K → Ready T V E L K η → Colors T E r s →
      ChartCodes.Fine u η → Same T E u w → ThinAt V E J

theorem uniform (d : ℕ) : CodedBound d := by
  obtain ⟨n,R,σ,τ,M,θ,p,r,u,v,b,x,f⟩ := ContactOrder.checks d
  obtain ⟨m,A,δ,_,_,w,h⟩ := ChartCodes.uniform d
  let η := min 1 (min σ δ)
  have y : 0 < η := lt_min one_pos (lt_min u w)
  have U : η ≤ 1 := min_le_left _ _
  have j : η ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have i : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  let W := max M (1/η)
  have pw := b.trans_le (le_max_left M (1/η))
  have z : Limits η M W :=
    ⟨y,U,le_max_left _ _,by rw [mul_comm]; exact (div_le_iff₀ y).mp (le_max_right _ _)⟩
  obtain ⟨D,s₁⟩ := h (4/τ)
  obtain ⟨J,s₂⟩ := h W
  obtain ⟨k,c,o⟩ := mesh ℝ W (div_pos x pw)
  refine ⟨n+m,D+(k*2+(k*2+J)),max R A,η,Nat.add_pos_left p _,r.trans (le_max_left _ _),y,?_⟩
  intro S Z β L g T V E K a s u w high q col fine same
  obtain ⟨r₁,r₂⟩ := max_le_iff.mp high
  have t : Check d (n+m) K η τ M θ := fun a => f a (Nat.le_add_right _ _) r₁ j
  have B : m ≤ n+m := Nat.le_add_left _ _
  exact combined q z (Nat.add_pos_left p _) fine same col v t pw x ⟨c,o⟩
    (fun _ l => s₁ B r₂ y i (q.sub l) (r:=a) (s:=s) (fun _ h => col _ (l h)))
    (fun _ l => s₂ B r₂ y i (q.sub l) (r:=a) (s:=s) (fun _ h => col _ (l h)))

end
end Voronoi.WideStars
