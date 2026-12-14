import Voronoi.Exponent.MixedPeak

/-!
# Bounds throughout a span, including positions without any win

Use the first and last blocks only. All other centers can vary in
between. The last occurrence of an edge gives a tilt bound using
its own vertical gap, then using the maximum over the graph.
-/

namespace Voronoi.Exponent.Mixed

open Height Finset Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {q : ℕ} {G : TestGraph S q}
variable {C c η ξ t H P R : ℝ} {a b : Site E} {r : Ratios C c η}
variable {i : Finset S.label} {e : G.edge}

structure Separation (r : Ratios C c η) (ξ R : ℝ) : Prop where
  two : 2 ≤ R
  off : 2*r.B ≤ ξ*R
  last : r.B ≤ ξ*r.θ^2*R

theorem separation (r : Ratios C c η) (p : 0 < ξ) :
    ∃ R, Separation r ξ R := by
  let R := max 2 (max (2*r.B/ξ) (r.B/(ξ*r.θ^2)))
  have := r.pt
  exact ⟨R,le_max_left _ _,(div_le_iff₀' p).mp ((le_max_left _ _).trans (le_max_right _ _)),
    (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans (le_max_right _ _))⟩

structure Interior (G : TestGraph S q) (N : E) (ξ R t : ℝ) : Prop where
  pt : 0 < t
  off : Short G (ξ/2) t
  last : ∀ e, ∃ i, Marked G N ξ e i ∧ R*t ≤ S.rad N i

namespace Interior

theorem short (w : Interior G N ξ R t) (p : 0 < ξ) : Short G ξ t := by
  have v := mul_le_mul_of_nonneg_right (show ξ/2 ≤ ξ by linarith only [p]) w.pt.le
  exact ⟨fun i => (w.off.1 i).trans v,fun i => (w.off.2 i).trans v⟩

end Interior

namespace Context

variable (d : Context G N r ξ)
include d

theorem early (s : Separation r ξ R) (past : ∀ e, ∃ i,
    S.Hit i (G.x e) (G.y e) ∧ R*S.rad N i ≤ t) : Short G (ξ/2) t := by
  have win (e) : ‖(G.A (G.l e)).p‖ ≤ ξ/2*t ∧ ‖(G.B (G.m e)).p‖ ≤ ξ/2*t := by
    obtain ⟨i,f,g⟩ := past e
    have cap : C*S.d i ≤ ξ/2*t := by
      linarith only [d.cap f.mem,mul_le_mul_of_nonneg_right s.off (d.pos f.mem).le,
        mul_le_mul_of_nonneg_left g d.fine.pos.le]
    exact ⟨(d.axis.data i f.mem _ f.left).base.trans cap,
      (d.axis.data i f.mem _ f.right).base.trans cap⟩
  constructor
  · intro j
    obtain ⟨e,rfl⟩ := G.usedL j
    exact (win e).1
  · intro j
    obtain ⟨e,rfl⟩ := G.usedR j
    exact (win e).2

theorem interior (s : Separation r ξ R) (pt : 0 < t)
    (past : ∀ e, ∃ i, S.Hit i (G.x e) (G.y e) ∧ R*S.rad N i ≤ t)
    (future : ∀ e, ∃ i, S.Hit i (G.x e) (G.y e) ∧ R*t ≤ S.rad N i) :
    Interior G N ξ R t := by
  have w := d.early s past
  refine ⟨pt,w,?_⟩
  intro e
  obtain ⟨i,h,g⟩ := future e
  refine ⟨i,⟨h,?_⟩,g⟩
  have v : ξ/2*t ≤ ξ*S.rad N i := by
    have a := mul_le_mul_of_nonneg_right s.two pt.le
    exact mul_le_mul (by linarith only [d.fine.pos]) (by linarith only [a,g,pt]) pt.le
      d.fine.pos.le
  exact ⟨fun i => (w.1 i).trans v,fun i => (w.2 i).trans v⟩

theorem first (w : Interior G N ξ R t) (e) :
    difference N G e/t ≤ ξ ∧ |top N G e|/t ≤ ξ := by
  have x := (z_bound d.axis.unit _).trans (w.off.1 (G.l e))
  have y := (z_bound d.axis.unit _).trans (w.off.2 (G.m e))
  rw [div_le_iff₀ w.pt,div_le_iff₀ w.pt]
  unfold difference gap top
  constructor <;> linarith only [x,(abs_le.mp x).1,(abs_le.mp x).2,
    (abs_le.mp y).1,(abs_le.mp y).2,mul_pos d.fine.pos w.pt]

theorem tilt (s : Separation r ξ R) (pt : 0 < t) (m : Marked G N ξ e i)
    (far : R*t ≤ S.rad N i) (ph : 0 < H) (le : difference N G e ≤ H)
    {x : S.label} (hx : x ∈ i) : |rate N t H (S.L x)| ≤ ξ := by
  have hi := m.1.mem
  have z := d.axis.alt hi
  have w := d.pos hi
  have h := (d.axis.data i hi x hx).tilt
  change |Height.z N (S.L x).u| ≤ C*S.d i/S.Z N i at h
  rw [rate,abs_div,abs_of_pos ph,div_le_iff₀ ph,abs_mul,abs_of_pos pt]
  apply (mul_le_mul_iff_right₀ z).mp
  have b := mul_le_mul_of_nonneg_left ((le_div_iff₀ z).mp h) pt.le
  have a := mul_le_mul_of_nonneg_left (d.cap hi) pt.le
  have c := mul_le_mul_of_nonneg_right s.last (mul_pos pt w).le
  have v := mul_le_mul_of_nonneg_left far
    (mul_nonneg (mul_nonneg d.fine.pos.le (sq_nonneg r.θ)) w.le)
  have f := mul_le_mul_of_nonneg_left ((d.gap_bound m).1.trans
    (mul_le_mul_of_nonneg_left le z.le)) d.fine.pos.le
  linarith only [a,b,c,v,f]

theorem rates (s : Separation r ξ R) (w : Interior G N ξ R t) (ph : 0 < H)
    (peak : ∀ e, difference N G e ≤ H) :
    (∀ i, |rate N t H (G.A i)| ≤ ξ) ∧ (∀ j, |rate N t H (G.B j)| ≤ ξ) := by
  constructor
  · intro x
    obtain ⟨e,rfl⟩ := G.usedL x
    obtain ⟨i,m,g⟩ := w.last e
    exact d.tilt s w.pt m g ph (peak _) m.1.left
  · intro y
    obtain ⟨e,rfl⟩ := G.usedR y
    obtain ⟨i,m,g⟩ := w.last e
    exact d.tilt s w.pt m g ph (peak _) m.1.right

end Context
end Voronoi.Exponent.Mixed
