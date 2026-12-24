import Voronoi.Departure.Angle

/-!
# What the observation width buys in each station comparison
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

namespace Book

theorem Valid.height (g : B.Valid) (mi : i ∈ B.V) (mj : j ∈ B.V) :
    B.height i j ≤ B.len i j := by
  rw [len,dist_eq_norm]
  exact offset_le (g.base mi) (g.base mj)

theorem Contact.width (h : B.Contact u i X w t x r) (g : B.Valid) : w ≤ tol*r*t :=
  h.scale.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tiny h.ray.pr.le)
    (g.time (h.mem g)).le)

theorem Contact.short (h : B.Contact u i X w t x r) (g : B.Valid) (mi : i ∈ B.V) :
    |Departure.travel (B.L i) (B.Z i) X| ≤ w*B.gain t/100000000000000000000 := by
  rw [travel_norm,g.base mi]
  exact h.travel

theorem Visit.win (v : B.Visit u i j) (g : B.Valid) (ma : a ∈ B.V) :
    (B.L a).score (B.X u i j) ≤ (B.L i).score (B.X u i j) := by
  by_cases e : B.route.label a = B.route.label i
  · rw [g.same e]
  by_cases d : B.route.label a = B.route.label j
  · rw [g.same d,v.tie]
  exact (v.strict ma e d).le

theorem Contact.place (h : B.Contact u i X w t x r) (g : B.Valid) (mi : i ∈ B.V)
    (mj : j ∈ B.V) (near : B.len i j ≤ w) :
    Local (B.L i) (B.L j) (B.Z i) t r (Departure.travel (B.L i) (B.Z i) X) := by
  have pg := g.grant (h.mem g)
  refine Local.of_travel h.ray.pr (g.direction (h.mem g) mi mj) ?_ pg
    (((g.height mi mj).trans near).trans (h.width g))
  have p := mul_le_mul_of_nonneg_left (h.width g) pg.le
  linarith only [p,h.short g mi,abs_nonneg (Departure.travel (B.L i) (B.Z i) X)]

theorem Visit.small (v : B.Visit u i j) (g : B.Valid) (mi : i ∈ B.V) (mj : j ∈ B.V)
    (ord : B.order u i ≤ B.order u j) (reg : B.Regular i j u) (w : B.width u i j ≤ A) :
    ∃ t ∈ B.range u, SmallTie B.f (B.L i) (B.L j) (B.Z i) t
      (A/1000000000000*B.gain t/4) := by
  obtain ⟨t,x,r,h⟩ := v.left
  have a := h.mem g
  have p := le_mul_of_one_le_right v.pos.le (g.one a)
  have l := mul_le_mul_of_nonneg_right w (g.grant a).le
  refine ⟨_,a,reg ord _ a,_,_,_,h.ray,v.tie,?_,?_,h.place g mi mj ?_⟩
  · linarith only [h.short g mi,v.pos,p,l]
  · linarith only [v.chord,v.pos,p,l]
  · linarith only [v.size,v.pos]

theorem Visit.earlier (v : B.Visit u i j) (g : B.Valid) (mi : i ∈ B.V) (ma : a ∈ B.V)
    (ord : B.order u i ≤ B.order u a) (reg : B.Regular i a u)
    (near : B.len i a ≤ 512*B.len i j) (w : B.width u i j ≤ A) :
    ∃ t ∈ B.range u, Earlier B.f (B.L i) (B.L a) (B.Z i) t (A*B.gain t) := by
  obtain ⟨t,x,r,h⟩ := v.left
  have a := h.mem g
  refine ⟨_,a,reg ord _ a,_,_,_,h.ray,v.win g ma,h.place g mi ma ?_,?_⟩
  · linarith only [near,v.pos,v.size]
  · linarith only [h.short g mi,mul_pos v.pos (g.grant a),
      mul_le_mul_of_nonneg_right w (g.grant a).le]

end Book

end
end Voronoi.Departure
