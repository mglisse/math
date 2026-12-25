import Voronoi.PinnedScale.Near

/-!
# Keeping a guard row at each end
-/

namespace Voronoi.PinnedScale

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

structure Inside (t : Fin b ↪o Fin n) (l l' : Fin n) : Prop where
  start : ∀ i, l < t i
  stop : ∀ i, t i < l'

theorem inside (h : b+2 ≤ n) : ∃ t : Fin b ↪o Fin n, ∃ l l', Inside t l l' := by
  let f (i : Fin b) : Fin n := ⟨i.val+1,by omega⟩
  have sm : StrictMono f := fun _ _ lt => Nat.succ_lt_succ lt
  exact ⟨OrderEmbedding.ofStrictMono f sm,⟨0,by omega⟩,⟨b+1,by omega⟩,
    fun _ => Nat.succ_pos _,fun i => Nat.succ_lt_succ i.isLt⟩

theorem Inside.pick (h : Inside t l l') (s : Fin m ↪o Fin b) : Inside (s.trans t) l l' :=
  ⟨fun _ => h.start _,fun _ => h.stop _⟩

namespace Tagged
variable (p : Tagged T V E L w Y G tag j₀ η K)
include p

theorem actual (h : Inside t l l') (m : e ∈ E) (i : Fin b) :
    S.d ((T.pick t).X i e) = w ((T.pick t).X i e) :=
  (p.compare (a:=false) m m rfl (h.start i) (h.stop i)).1

end Tagged

end
end Voronoi.PinnedScale
