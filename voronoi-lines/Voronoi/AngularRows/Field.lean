import Voronoi.BoxAngles.Test
import Voronoi.PlaneCopies.Count

/-!
# Observing large angular changes along incident edges
-/

namespace Voronoi.AngularRows

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression CoreTable
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {U B : R3} {D : ℝ} {Y : Exposure.Layout S} {k : ℕ}

def angle (T : Table S Z n) (e : Z) (i : Fin n) :=
  BoxAngles.turn S (T.C e) (T.X i e) (T.l e).1

def azimuth (T : Table S Z n) (e : Z) (i : Fin n) :=
  BoxAngles.heading S (T.C e) (T.X i e) (T.l e).1

/-- All turns are small but resolve the contact box. Angular scales
grow on incident edges and their initial normals nearly coincide. -/
structure Field (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (L : ℕ) (K D c : ℝ) : Prop extends PlaneCopies.Seen T V E L where
  far : ∀ e ∈ E, ∀ i, BoxAngles.Far S (T.C e) (T.X i e) (T.l e).1 (T.l e).2 D c
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i, ‖T.N e false-T.N z false‖ ≤ c*angle T e i
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → K*angle T e i ≤ angle T z j

/-- The angular reference at an edge and the mark choosing an
inward shift can be different. The smallness tests are local to a star. -/
structure Pivot (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (L : ℕ) (K c : ℝ) : Prop extends PlaneCopies.Seen T V E L where
  far : ∀ e ∈ E, ∀ i, BoxAngles.Move S (T.C e) (T.X i e) (T.l e).1 (T.l e).2 c
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i, ‖T.N e false-T.N z false‖ ≤ c*angle T e i
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → K*angle T e i ≤ angle T z j
  own : ∀ e ∈ E, ∀ i, BoxAngles.Resolves S (T.C e) (T.X i e) (T.l e).1 (T.l e).2
    (T.Q e false) c
  start : ∀ e ∈ E, ∃ l, S.Hit l (T.l e).1 (T.l e).2 ∧
    ShiftAngles.chord S l (T.l e).1 (T.l e).2 ≤ S.r l ∧
      ∀ a, ∀ z ∈ E, V a e = V a z → ∀ i,
        BoxAngles.Resolves S (T.C z) (T.X i z) (T.l z).1 (T.l z).2
          (ShiftAngles.origin S l (T.l e).1 (T.l e).2) c

theorem Field.pivot (q : Field T V E L K D c) (h : 0 < n) : Pivot T V E L K c := by
  refine ⟨q.toSeen,fun _ m i => (q.far _ m i).move,q.close,q.later,?_,?_⟩
  · intro e m i _ l
    have r := q.far _ m i
    exact r.feet (by
      change ‖S.Q (T.C e) (T.l e).1‖ ≤ 603*D
      linarith only [r.start _ (.inl rfl),r.posD]) l
  intro e m
  have r := q.far _ m ⟨0,h⟩
  exact ⟨T.C e,r.core,r.short,fun _ _ l _ i _ u => (q.far _ l i).feet r.origins u⟩

namespace Pivot
variable (q : Pivot T V E L K c)
include q

theorem sub (s : H ⊆ E) : Pivot T V H L K c := by
  refine ⟨q.toSeen.sub s,fun _ l => q.far _ (s l),
    fun a _ l _ p => q.close a _ (s l) _ (s p),fun a _ l _ p => q.later a _ (s l) _ (s p),
    fun _ m => q.own _ (s m),?_⟩
  intro e m
  obtain ⟨a,u,r,f⟩ := q.start _ (s m)
  exact ⟨a,u,r,fun _ _ l => f _ _ (s l)⟩

theorem path (large : 1 ≤ K) (h : StarTriples.Path V T.l E e x z)
    (m₀ : u ∈ tri e x z) (m₁ : v ∈ tri e x z) (lt : i.val + 2 ≤ j.val) :
    K*angle T u i ≤ angle T v j := by
  obtain ⟨a,y⟩ := h.touches m₀
  obtain ⟨b,l⟩ := h.touches m₁
  let k : Fin n := ⟨i.val+1,by omega⟩
  have cmp : angle T e k ≤ K * angle T e k :=
    le_mul_of_one_le_left (q.far _ h.center k).pos.le large
  exact (q.later a u (h.sub m₀) e h.center y.symm i k (Nat.lt_succ_self _)).trans
    (cmp.trans (q.later b e h.center v (h.sub m₁) l k j (show k < j from lt)))

end Pivot

end
end Voronoi.AngularRows
