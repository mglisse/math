import Voronoi.SlabWalk.Cost

/-!
# The short chord bound for a single band of radii
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

open Log.Cut.Overlap (Thin)

theorem split [Fintype Z] (size : Sized S Z h) (paths : LinearSlice.Paths m)
    (q : Valid T V E L K) (g : Scale c η) (big : 1 ≤ η*K) (p : Short T E η)
    (A : LocalTilt.Net k η) (ang : Angular d b J c G) (high : G ≤ K)
    (many : need d m k b h ≤ n) :
    ThinAt V E (2^n * (k+1) * ((L+1)^2 * (J+PlaneCopies.price d m h))) := by
  let r := required d m h+b
  have lim : Fintype.card (Option (Fin k)) * r + 1 < (univ : Finset (Fin n)).card := by
    rw [Fintype.card_option,Fintype.card_fin,card_univ,Fintype.card_fin]
    exact many
  have test (F : Finset Z) (l : F ⊆ E) (U : Finset (Fin n)) (_ : U ⊆ univ)
      (w : r < U.card) (z : Option (Fin k))
      (s : ∀ e ∈ F, ∀ i ∈ U, classAt A T c e i z) :
      ThinAt V F ((L+1)^2 * (J+PlaneCopies.price d m h)) := by
    let t := U.orderEmbOfFin rfl
    have order (e) (j : e ∈ F) (i) := s e j _ (orderEmbOfFin_mem U rfl i)
    unfold r at w
    cases z with
    | none =>
      exact Thin.mono (ang (show b ≤ U.card by omega) high ((q.sub l).pick t)
        (small t order)) (cheap _ _ _)
    | some u =>
      exact Thin.mono (large size paths (q.sub l) g big (p.sub l) (A:=A) (u:=u)
        (by omega) t order) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have v := Compression.group (classAt A T c)
    (fun e l U _ y => supply q g big p A l U y) lim test
  rwa [Fintype.card_fin,Fintype.card_option,Fintype.card_fin] at v

theorem short [Fintype Z] (size : Sized S Z h) (paths : LinearSlice.Paths m)
    (q : Valid T V E L K) (g : Scale c η) (big : 1 ≤ η*K) (p : Short T E η)
    (A : LocalTilt.Net k η) (ang : Angular d b J c G) (high : G ≤ K)
    (many : need d m k b h ≤ n) :
    ThinAt V E ((L+1)^2 * fee d m k b J h) := by
  let t := Fin.castLEOrderEmb many
  have v := split size paths (q.pick t) g big (p.pick t) A ang high le_rfl
  unfold fee
  rwa [mul_left_comm ((L+1)^2)]

end
end Voronoi.SlabWalk
