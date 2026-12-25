import Voronoi.CoreTable.Observations

/-!
# Restriction and comparison at an incident edge
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}

namespace Valid

variable (q : Valid T V E L K)
include q

theorem sub (b : H ⊆ E) : Valid T V H L K :=
  ⟨q.band,q.copies.sub b,q.large,fun _ m => q.core _ (b m),
    fun _ m => q.outer _ (b m),fun _ m => q.pos _ (b m),
    fun a _ m _ h => q.adjacent a _ (b m) _ (b h),
    fun a _ m _ h => q.later a _ (b m) _ (b h)⟩

theorem pick (t : Fin m ↪o Fin n) : Valid (T.pick t) V E L K :=
  ⟨q.band,q.copies,q.large,q.core,fun e y i => q.outer e y (t i),
    fun e y i => q.pos e y (t i),
    fun a e y z h eq i => q.adjacent a e y z h eq (t i),
    fun a e y z h eq i j lt => q.later a e y z h eq (t i) (t j) (t.strictMono lt)⟩

theorem weaken (p : 1 ≤ G) (s : G ≤ K) : Valid T V E L G :=
  ⟨q.band,q.copies,p,q.core,q.outer,q.pos,
    fun a e y z h eq i o => (mul_le_mul_of_nonneg_right s dist_nonneg).trans
      (q.adjacent a e y z h eq i o),
    fun a e y z h eq i j lt u v => (mul_le_mul_of_nonneg_right s (q.pos e y i u).le).trans
      (q.later a e y z h eq i j lt u v)⟩

theorem direct (m : e ∈ E) (a : Bool) : S.Hit (T.C e) (T.label e a) (T.label e (!a)) := by
  cases a
  · exact q.core _ m
  exact (q.core _ m).symm

theorem visit (m : e ∈ E) (i : Fin n) (a : Bool) :
    S.Hit (T.X i e) (T.label e a) (T.label e (!a)) := by
  cases a
  · exact q.outer _ m i
  exact (q.outer _ m i).symm

theorem chord (m : e ∈ E) : 0 < T.D e := ShiftAngles.chord_pos (q.core _ m)

theorem same (m : e ∈ E) (i) (a o) : T.t e i a ≤ 9*T.t e i o := by
  by_cases eq : a = o
  · subst o; linarith only [q.pos _ m i a]
  have no : o = !a := by cases a <;> cases o <;> first | rfl | exact (eq rfl).elim
  subst o
  have b := ContactOrder.compare (q.visit m i a) (q.direct m a) q.band
  have x := measured (q.core _ m).mem (q.outer _ m i).mem (T.label e a) q.band
  have y := measured (q.core _ m).mem (q.outer _ m i).mem (T.label e (!a)) q.band
  unfold Table.t Table.M
  linarith only [b,x.2,y.1]

theorem grow (m : e ∈ E) (n : z ∈ E) (eq : V a e = V a z)
    (lt : i < j) (s t) : T.t e i s ≤ T.t z j t :=
  (le_mul_of_one_le_left (q.pos _ m _ _).le q.large).trans
    (q.later a _ m _ n eq _ _ lt s t)

end Valid

end
end Voronoi.CoreTable
