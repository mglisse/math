import Voronoi.Paths.Route

/-!
# Using the first sphere as the obstacle at the end of a path
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

/-- Use half of the pressure scale in the angular test. This leaves
room to take a different contact of the later sphere in the inner order. -/
theorem test (pb : 0 < b) (pt : 0 < T) (g : Scales.Trigger J c (T/2) r R d) :
    Aspect.Test J c (32*b) (T*b) r R d := by
  rcases g with h|⟨h,k⟩
  · exact .inl h
  right
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h pb.le,mul_pos pt pb]
  linarith only [mul_le_mul_of_nonneg_right k pb.le,mul_pos pt pb]

/-- Retain the full strength of the angular estimate at the actual
target. We have not rounded the obstacle direction yet. -/
structure Force (S : Sample R3 χ) (C : Finset (Contact S)) (q p : Contact S)
    (b T c ε J : ℝ) (U : R3) : Prop where
  unit : ‖U‖ = 1
  apply : ∀ l, valid S l →
    Span S (insert l C) b (ε*S.d q.1) (loc S q) (loc S l) →
    Scales.Trigger J c (T/2) (S.r p.1) (S.r l.1) ‖aim S p-aim S l‖ →
    T ≤ 32000*S.r p.1*‖aim S p-aim S l‖ ∧
      ‖aim S p-aim S l‖ ≤ 8*inner ℝ U (aim S p-aim S l)

theorem Route.force (h : Route S C₀ p₀ b δ) (s : Setup c ε η J)
    (cap : Common S c) (small : 2*δ ≤ η) (pb : 0 < b) (pt : 0 < T)
    (size : S.d p₀.1 = T*b)
    (l : Aspect.AtMark S (dir S p₀) (32*b) c p₀.1)
    (m : p₁ ∈ C₀) :
    ∃ U, Force S C₀ p₀ p₁ b T c ε J U := by
  obtain ⟨a,x⟩ := h.good
  obtain ⟨d,y⟩ := h.ok _ m
  obtain ⟨W,w⟩ := Aspect.obstacle l s.tiny a x
  have pd := S.positive_d _ a
  have pc := s.pos
  have v := l.pt
  have u : 0 < 1000000*c*(32*b)*S.d p₀.1 := by positivity
  refine ⟨_,Frame.dir_unit (u.trans_le w.size.1),?_⟩
  intro p valid span t
  obtain ⟨mk,hy⟩ := valid
  have pair := h.add_one pb s (by linarith only [small,s.eh,s.pe]) ⟨mk,hy⟩ span
  have axis := pair.bounds s (mem_insert_of_mem h.start) (mem_insert_self ..)
  have short : ‖loc S p-loc S p₀‖ ≤ S.d p₀.1 :=
    span.near.trans (mul_le_of_le_one_left pd.le (s.ec.trans s.cap))
  have push := Aspect.push_of_bounds s.pos s.tiny l.pt a mk hy short axis w
  have r := within_band d a (h.band _ m)
  have r' := within_band a d (h.band _ m).symm
  have de : 32*b*S.r p₁.1*‖aim S p₁-aim S p₀‖ ≤ η*S.d p₀.1 := by
    linarith only [h.normal _ m,mul_le_mul_of_nonneg_right small pd.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r v.le)
        (norm_nonneg (aim S p₁-aim S p₀))]
  have e := test pb pt t
  rw [← size] at e
  have z := push.transfer s v (by linarith only [l.size,v]) (S.positive_r _ d)
    (S.positive_r _ a) (S.positive_r _ mk) pd r r' de (S.L p₀.2).unit
    (norm_normal a x) (norm_normal mk hy) (cap _ a _ x _ mk _ hy) e
  refine ⟨?_,z.sign⟩
  apply le_of_mul_le_mul_right _ pb
  change T*b ≤ 32000*S.r p₁.1*‖aim S p₁-aim S p‖*b
  have e' : S.d p₀.1 ≤ 1000*(32*b)*S.r p₁.1*‖aim S p₁-aim S p‖ := z.size
  linarith only [e',size]

end
end Voronoi.Paths
