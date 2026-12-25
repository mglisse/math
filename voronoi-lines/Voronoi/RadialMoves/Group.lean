import Voronoi.RadialMoves.Tags

/-!
# Selecting a common pair of motion directions
-/

namespace Voronoi.RadialMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}

def length (d m k b h : ℕ) := Fintype.card (Code k) * (b+SlabWalk.required d m h)+1

def cost (d m k b L h : ℕ) := LocalTilt.price (length d m k b h)
  (Fintype.card (Code k)) (OpposedRows.fee L+bill d m L h)

theorem groups [Fintype Z] (cfg : Narrow C ε)
    (u : LocalTilt.Net k (ε/16)) (p : Moves T V E L Y ε)
    (size : LocalKeys.Size Z h) (paths : LinearSlice.Paths m) (test : Ready d b)
    (many : length d m k b h ≤ n) : ThinAt V E (cost d m k b L h) := by
  let t := Fin.castLEOrderEmb many
  have pos := Nat.add_pos_right b (SlabWalk.required_pos d m h)
  have cut : Fintype.card (Code k) * (b+SlabWalk.required d m h) < length d m k b h :=
    Nat.lt_succ_self _
  refine LocalTilt.layers (fun e i a => tag u T Y e (t i) = a) (fun _ _ _ => ⟨_,rfl⟩) pos cut ?_
  intro F sub s a fit
  rcases F.eq_empty_or_nonempty with l|⟨x,v⟩
  · rw [l]
    exact Nat.zero_le _
  have z := p.restrict sub (s.trans t)
  obtain ⟨r,c⟩ := fixed u cfg z a fit v ⟨0,pos⟩
  exact one cfg z r c size paths test le_rfl

theorem poly (d m k b : ℕ) : Rate .height 0 (length d m k b) :=
  ((Rate.const _).mul ((Rate.const b).add (SlabWalk.required_rate _ d m))).add (.const 1)

theorem single (d m k b L : ℕ) : Rate .height 1 (cost d m k b L) :=
  (((poly d m k b).exp 2).mul (.const _)).mul
    ((Rate.const _).add (StationWalks.bill_rate _ d m L))

end
end Voronoi.RadialMoves
