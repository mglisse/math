import Voronoi.CoreTable.Selection

/-!
# Comparing scales across two edges by reserving an intermediate step
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}

def Spaced (t : Fin m ↪o Fin n) :=
  (∀ i, 0 < (t i).val) ∧ ∀ ⦃i j⦄, i < j → (t i).val+2 ≤ (t j).val

theorem spaced (h : 2*m ≤ n) : ∃ t : Fin m ↪o Fin n, Spaced t := by
  let f : Fin m → Fin n := fun i => ⟨2*i.val+1,by omega⟩
  have sm : StrictMono f := by
    intro i j lt
    change 2*i.val+1 < 2*j.val+1
    omega
  refine ⟨OrderEmbedding.ofStrictMono f sm,fun i => Nat.succ_pos _,?_⟩
  intro i j lt
  change 2*i.val+1+2 ≤ 2*j.val+1
  omega

theorem Spaced.sub {t : Fin m ↪o Fin n} (q : Spaced t) (u : Fin b ↪o Fin m) :
    Spaced (u.trans t) := ⟨fun i => q.1 (u i),fun _ _ h => q.2 (u.strictMono h)⟩

namespace Valid
variable (q : Valid T V E L K)
include q

theorem path (h : StarTriples.Path V T.l E e x z) (m₀ : u ∈ tri e x z) (m₁ : v ∈ tri e x z)
    (lt : i.val + 2 ≤ j.val) (s t) : K*T.t u i s ≤ T.t v j t := by
  obtain ⟨a,y⟩ := h.touches m₀
  obtain ⟨c,l⟩ := h.touches m₁
  let k : Fin n := ⟨i.val+1,by omega⟩
  exact (q.later a u (h.sub m₀) e h.center y.symm i k (Nat.lt_succ_self _) s false).trans
    (q.grow h.center (h.sub m₁) l (show k < j from lt) false t)

theorem close (high : 1 ≤ c*K) (m : e ∈ E) (w : z ∈ E) (same : V a e = V a z)
    (i o) : dist (T.data e a) (T.data z a) ≤ c*T.t e i o := by
  have pos : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le high) (zero_le_one.trans q.large)
  have y := mul_le_mul_of_nonneg_right high (dist_nonneg (x:=T.data e a) (y:=T.data z a))
  linarith only [y,mul_le_mul_of_nonneg_left (q.adjacent a _ m _ w same i o) pos.le]

end Valid

end
end Voronoi.CoreTable
