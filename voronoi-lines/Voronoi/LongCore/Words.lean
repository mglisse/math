import Voronoi.WideStars.Join
import Voronoi.ShortCore.Reduction

/-!
# Summing direction classes and the two roles
-/

namespace Voronoi.LongCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression WideStars Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

def Bound (d : ℕ) :=
  ∃ (n J : ℕ) (R η : ℝ), 0 < n ∧ 1 ≤ R ∧ 0 < η ∧
    ∀ {S : Sample R3 (some d)} {Z β : Type} {L : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z} {K : ℝ},
      R ≤ K → Ready T V E L K η → ThinAt V E J

theorem words (d : ℕ) : Bound d := by
  obtain ⟨m,J,R,η,p,r,u,w⟩ := WideStars.uniform d
  obtain ⟨g,f,h⟩ := mesh R3 1 u
  let k := Fintype.card (Alphabet g)
  let n := k*m+1
  refine ⟨n,16*LocalTilt.price n k J,R,η,Nat.succ_pos _,r,u,?_⟩
  intro S Z β L T V E K l q
  refine LocalTilt.by_roles q.toValid ?_
  intro F s a b _ cols
  refine LocalTilt.layers (fun e i z => WideStars.letter T f e i = z)
    (fun _ _ _ => ⟨_,rfl⟩) p (Nat.lt_succ_self _) ?_
  intro H t y z c
  exact w l ((q.sub (t.trans s)).pick y) (r:=a) (s:=b)
    (fun _ i => cols _ (t i)) (u:=f) h (w:=z) c

end
end Voronoi.LongCore
