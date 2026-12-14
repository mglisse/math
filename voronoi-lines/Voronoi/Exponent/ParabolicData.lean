import Voronoi.Exponent.ParabolicPrecision

/-!
# Choosing both reference offsets and the normalized height

Select one edge at t = B. The observed offsets of its endpoints
determine a parabola controlling all the witnesses on [B,2B].
The hypotheses on the edges use only a fixed compact height range.
-/

namespace Voronoi.Exponent.Mixed

open Height Local Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {u : Units E} {N v e e₁ e₂ : E} {c K J H G ξ t p q μ σ : ℝ}
variable {n : ℕ} {a : ℕ → ℝ} {i : α} {j : β} {V : Finset ι} {l : ι → α} {m : ι → β}

structure Family (N : E) (A : α → Site E) (e : E) (P H K ξ : ℝ) (T : Set ℝ) : Prop where
  unit : ‖e‖ = 1
  hor : z N e = 0
  size : ∀ i, |offset N H P (A i)| ≤ K
  param : ∀ t ∈ T, ∀ i, Nearby N e (A i) t H ξ
  distinct : ∀ i j, i ≠ j → ∀ X, (A i).foot X ≠ (A j).foot X

theorem Family.subset {P : ℝ} {T T' : Set ℝ} (f : Family N A e P H K ξ T)
    (sub : T' ⊆ T) : Family N A e P H K ξ T' :=
  ⟨f.unit,f.hor,f.size,fun t ht => f.param t (sub ht),f.distinct⟩

def Hit (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (N v : E) (t H c K ξ : ℝ) : Prop :=
  ∃ (X w : E) (G : ℝ), Polar N X w t H G ∧ ‖w-v‖ ≤ ξ ∧
    2*c ≤ G ∧ G ≤ K/2 ∧ Win A B i j X

theorem Hit.window (hit : Hit A B i j N v t H c K ξ)
    (d : Precision c K J μ σ ξ n a) (unit : ‖v‖ = 1) :
    ∃ (X : E) (G : ℝ), Window N X v t H G K ξ ∧
      2*c ≤ G ∧ G ≤ K/2 ∧ Win A B i j X := by
  obtain ⟨X,w,G,point,near,lo,hi,win⟩ := hit
  exact ⟨X,G,⟨⟨w,point,near⟩,unit,abs_le.mpr
    ⟨by linarith only [lo,d.margins.positive,d.margins.upper],
      by linarith only [hi,d.margins.upper]⟩,d.tiny⟩,lo,hi,win⟩

def Present (N v : E) (A : α → Site E) (t H c K ξ : ℝ) : Prop :=
  ∀ i, ∃ (X : E) (G : ℝ), Window N X v t H G K ξ ∧
    c ≤ G ∧ ∀ j, (A j).score X ≤ (A i).score X

theorem present (d : Precision c K J μ σ ξ n a) (unit : ‖v‖ = 1)
    (usedLeft : ∀ i, ∃ z ∈ V, l z = i) (usedRight : ∀ i, ∃ z ∈ V, m z = i)
    (hits : ∀ z ∈ V, Hit A B (l z) (m z) N v t H c K ξ) :
    Present N v A t H c K ξ ∧ Present N v B t H c K ξ := by
  constructor
  · intro i
    obtain ⟨z,hz,rfl⟩ := usedLeft i
    obtain ⟨X,G,w,lo,_,win⟩ := (hits _ hz).window d unit
    exact ⟨X,G,w,by linarith only [lo,d.margins.positive],
      weak_of_strict (F:=fun j => (A j).score X) win.left⟩
  · intro i
    obtain ⟨z,hz,rfl⟩ := usedRight i
    obtain ⟨X,G,w,lo,_,win⟩ := (hits _ hz).window d unit
    exact ⟨X,G,w,by linarith only [lo,d.margins.positive],
      weak_of_strict (F:=fun j => (B j).score X) win.right⟩

theorem Family.role (f : Family u.s.N A e u.base H K ξ (Icc u.B (2*u.B)))
    (pc : 0 < c) (seen : Present u.s.N v A u.B H c K ξ) (i : α) :
    Role u A e (offset u.s.N H u.base (A i)) H K ξ (2*scoreErr K ξ/c) := by
  have data := f.param u.B ⟨le_rfl,by linarith only [u.pb]⟩
  refine ⟨f.unit,f.hor,f.size i,data,fun j => ?_,f.distinct⟩
  obtain ⟨X,G,w,lo,win⟩ := seen i
  obtain ⟨Y,G',w',lo',win'⟩ := seen j
  exact w.compare w' pc lo lo' u.base (data i) (data j) (data i) (data j) (win j) (win' i)

theorem Hit.near {p q G₀ : ℝ} (hit : Hit A B i j u.s.N v t H c K ξ)
    (d : Precision c K J μ σ ξ n a) (unit : ‖v‖ = 1)
    (gap : c ≤ p-q) (eq : 2*(p-q)*G₀ = (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2)
    (left : Role u A e₁ p H K ξ (2*scoreErr K ξ/c))
    (right : Role u B e₂ q H K ξ (2*scoreErr K ξ/c))
    (la : Nearby u.s.N e₁ (A i) t H ξ) (lb : Nearby u.s.N e₂ (B j) t H ξ) :
    WindowWin A B i j u.s.N v t H G₀ ξ (heightErr c K (scoreErr K ξ)) ∧
    c ≤ G₀ ∧ |G₀| ≤ K ∧ c^2 ≤ (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2 := by
  obtain ⟨X,G,w,lo,hi,win⟩ := hit.window d unit
  have pc := d.margins.positive
  have close := w.tie pc gap eq la lb (left.level i) (right.level j) win.tie
  have bound := abs_le.mp (close.trans d.error)
  have lower : c ≤ G₀ := by linarith only [bound.2,lo]
  have upper : G₀ ≤ K := by linarith only [bound.1,lo,hi,pc]
  obtain ⟨w',point,angle⟩ := w.polar
  exact ⟨⟨X,w',G,point,angle,close,win⟩,lower,by rwa [abs_of_pos (pc.trans_le lower)],
    by linarith only [eq,sq_nonneg c,mul_le_mul gap lower pc.le (pc.trans_le gap).le]⟩

end Voronoi.Exponent.Mixed
