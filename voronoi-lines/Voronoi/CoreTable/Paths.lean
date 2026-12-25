import Voronoi.CoreTable.Transport

/-!
# Using the first step to control both core chords
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}

structure SmallFeet (T : Table S Z n) (E : Finset Z) (c : ℝ) : Prop where
  short : ∀ e ∈ E, ∀ i, T.D e ≤ c*T.t e i false
  seen : ∀ e ∈ E, ∀ i, NearAxes.Seen S (T.C e) (T.X i e) (T.l e).1 (T.l e).2 c

theorem SmallFeet.sub (w : SmallFeet T E c) (s : H ⊆ E) : SmallFeet T H c :=
  ⟨fun _ m => w.short _ (s m),fun _ m => w.seen _ (s m)⟩

namespace SmallFeet

variable (q : Valid T V E L K) (w : SmallFeet T E c) (g : NearAxes.Fine p c)
include q w g

theorem chord (m : e ∈ E) (i : Fin n) : T.D e ≤ S.r (T.C e) := by
  have t : T.t e i false ≤ c := (w.seen _ m i).cap
  have cap : c ≤ 1 := by linarith only [g.tiny]
  exact (w.short _ m i).trans ((mul_le_one₀ cap (q.pos _ m _ _).le (t.trans cap)).trans
    (q.band _ (q.core _ m).mem).1)

theorem ref (m : e ∈ E) (l : u ∈ E) (eq : V a e = V a u) (h : 0 < i.val) :
    T.D e ≤ c*T.t u i false := by
  let k : Fin n := ⟨0,by omega⟩
  exact (w.short _ m k).trans (mul_le_mul_of_nonneg_left
    (q.grow m l eq (show k < i from h) false false) g.pos.le)

theorem adjacent (high : 1 ≤ c*K) (m : e ∈ E) (l : u ∈ E) (eq : V a e = V a u)
    (h : 0 < i.val) :
    dist (T.data u false) (T.data e false) ≤ 4*c*T.t u i false := by
  have a₀ := q.close high l m eq.symm i false
  have b₀ := w.ref q g m l eq h
  have s := q.copies.fixed a l m eq.symm
  have same : T.label u a = T.label e a := s
  have v : dist (point S (T.label u a) (T.C u)) (point S (T.label u a) (T.C e)) ≤
      2*c*T.t u i false := by
    unfold Table.data at a₀
    rw [← same] at a₀
    linarith only [a₀,mul_pos g.pos (q.pos _ l i false)]
  have right (v : Z) : T.label v a = (T.l v).1 ∨ T.label v a = (T.l v).2 := by
    cases a
    · exact .inl rfl
    exact .inr rfl
  exact NearAxes.bridge q.band (q.core _ l) (q.core _ m) (right u) (same.symm ▸ right e) v
    (w.short _ l i) b₀

end SmallFeet

end
end Voronoi.CoreTable
