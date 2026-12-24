import Voronoi.Departure.Steps

/-!
# A shorter return forces motion or a short contact chord
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

def loss (q : ℕ) := 3+(q+q+(2+(2+2)))

def Alternative (B : Book ι n) (c b : ι) (A : ℝ) (u : Fin n) :=
  B.motion c b A u ∨ Short (B.L c) (B.L b) (B.Z c) (B.X u c b) A

theorem Steps.alternative (h : Steps B G U q) (g : B.Valid) (many : q+q < n)
    (cb : G c b) (cd : G c d) (l : B.len c d < B.len c b) :
    Usually (loss q) (Alternative B c b (U c b)) := by
  have ne : b ≠ d := by rintro rfl; exact l.false
  have pos := h.pos many cb cd l
  have p := h.up cb
  have r := h.up cd
  have regs := (g.regular p.first p.last p.labels).and
    ((g.regular r.first r.last r.labels).and
      (g.regular p.last r.last (B.route.target p.allowed r.allowed ne)))
  apply interior ((h.prior cb cd ne l.le).and regs)
  rintro i j k ij jk ⟨⟨_,wi⟩,_,ri,_⟩ ⟨⟨bd,wj⟩,rcb,rcd,rbd⟩ ⟨⟨_,wk⟩,_,rk,_⟩
  have v := p.visit j
  obtain ⟨s,ms,lo⟩ := (r.visit i).small g r.first r.last (r.le i) ri wi
  by_cases motion : B.motion c b (U c b) j
  · exact .inl motion
  unfold Book.motion at motion
  push Not at motion
  obtain ⟨t,x,a,m,still⟩ := motion
  obtain ⟨y,my,hi⟩ := (r.visit k).small g r.first r.last (r.le k) rk wk
  have mt := m.mem g
  have cmp := (rbd bd _ mt).pos
  rw [view_sub] at cmp
  have scale := g.sight mt p.first p.last
  have cmp' := rcd (r.le _) t mt
  have z := bracket g.growth (by positivity : 0 < U c b/1000000000000)
    (g.grant ms) (g.grant mt) lo hi cmp' (g.before ij ms mt) (g.before jk mt my)
  refine .inr ((move_or_short (rcb (p.le _) t mt) cmp' m.ray v.tie
    (v.win g r.last) pos (g.grant mt) scale ?_ (m.place g p.first p.last ?_)
    (m.place g p.first r.last ?_) ?_ z).resolve_left still)
  · exact (g.flat t).imp_right fun d => (h.limit cb).trans (d p.first p.last)
  · linarith only [v.size,v.pos]
  · linarith only [l,v.size,v.pos]
  · rw [view_sub,view_sub]
    linarith only [cmp]

theorem Steps.motion (h : Steps B G B.height q) (g : B.Valid) (many : q+q < n)
    (cb : G c b) (cd : G c d) (l : B.len c d < B.len c b) :
    Usually (loss q) (B.motion c b (B.height c b)) :=
  (h.alternative g many cb cd l).imp fun _ w =>
    w.resolve_right fun a => by
      have pos := h.pos many cb cd l
      unfold height at pos
      have gap := a.gap
      unfold height at gap
      linarith only [gap,pos]

theorem Short.rev {i j : Site R3} {Z : R3} (v : Short j.rev i.rev Z X A) :
    Short j i Z X A := by
  obtain ⟨s,p,q⟩ := v
  rw [travel_norm,(same_rev _).foot,(same_rev _).foot,← travel_norm] at s
  rw [offset,(same_rev _).foot,(same_rev _).foot] at p
  rw [(same_rev _).foot,(same_rev _).foot] at q
  exact ⟨s,p,q⟩

theorem Alternative.either (g : B.Valid) (cb : B.Edge c b)
    (p : Alternative B c b (B.len c b) u)
    (r : Alternative B.turn b c (B.turn.len b c) u) :
    B.motion c b (B.len c b) u ∨ B.turn.motion b c (B.turn.len b c) u := by
  rcases r with r|r
  · exact .inr r
  change Short (B.L b).rev (B.L c).rev (B.Z b) (B.X u c b) (B.len b c) at r
  rw [B.len_flip c b] at r
  refine .inl (p.resolve_right fun a => ?_)
  exact short_distance cb.pos a r.rev (g.base cb.first) (g.base cb.last)
    (by rw [len,dist_eq_norm])

end
end Voronoi.Departure
