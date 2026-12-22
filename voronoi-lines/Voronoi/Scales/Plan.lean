import Voronoi.Scales.Turn

/-!
# Information retained after the choice of larger diameters
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

/-- The two sizes at a mark are w for spatial ordering and t for
angular separation. They are linked by the common scale law. -/
structure Plan (S : Sample R3 χ) (K c ε η J : ℝ) (a : ℝ → ℝ)
    (t w : Finset S.label → ℝ) (tag : Keys S n) (axis : Fin n → R3) : Prop
    extends Separation S η J a t tag where
  setup : Setup c ε η J
  law : Law K a
  unit : ∀ k, ‖axis k‖ = 1
  aligned : Aligned S c
  cap : Common S c
  bands : BandGap J S
  pt : ∀ i ∈ S.M, 0 < t i
  small : ∀ i ∈ S.M, 64*a (t i) ≤ c
  size : ∀ i ∈ S.M, w i = diam a (t i)
  lower : ∀ i ∈ S.M, S.d i ≤ w i
  kind : ∀ i ∈ S.M, S.d i = w i ∨ S.d i ≤ (η/100000)*w i
  near : CloseDirs S a t
  across : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ a (t i)*S.d i
  respond : ∀ i ∈ S.M, ∀ x ∈ i, Response S c ε J (t i) (a (t i)) i x (axis (tag i x))

def Planned (K c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ a t w, ∃ tag : Keys S n, ∃ axis, Plan S K c ε η J a t w tag axis

theorem plan (K : ℝ) (p : Setup c ε η J) (l : 128000000*c ≤ τ) :
    ∃ n, ∀ {A₀ : Finset R3} (g : Frame K A₀) (S : Sample R3 χ) (t : Finset S.label → ℝ),
      Prepared S c τ J g t → Planned K c ε η J n S := by
  obtain ⟨n,L⟩ := loans K p
  obtain ⟨m,z,u,f⟩ := compass p.pos
  let e := Fintype.equivFin (Fin n × Fin m)
  let dir := fun k => if ‖u k‖ = 1 then u k else EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have unit (k) : ‖dir k‖ = 1 := by
    unfold dir
    split
    · assumption
    simp
  refine ⟨Fintype.card (Fin n × Fin m),?_⟩
  intro A₀ g S t h
  obtain ⟨r,col,a⟩ := L g S t τ h
  have b (i) (mi : i ∈ S.M) := (a.cover _ mi).1
  choose! j jh using fun i mi => (a.cover i mi).2
  choose! U un ht using fun i mi x hx =>
    response p h.toGroup g.law.toLaw l mi (x:=x) hx (b i mi) (jh i mi)
  let key : Keys S (Fintype.card (Fin n × Fin m)) := fun i x => e (col i x,z (U i x))
  let v := fun k => dir (e.symm k).2
  have s (i) (mi : i ∈ S.M) : t (j i) = r i := by
    have d := (h.size _ (jh _ mi).mem).symm.trans (jh _ mi).size
    exact le_antisymm (g.law.order ((h.pos _ mi).trans_le (b _ mi)) d.le)
      (g.law.order (h.pos _ (jh _ mi).mem) d.ge)
  have k (i) (mi : i ∈ S.M) := g.law.mono (h.pos _ mi) (b _ mi)
  refine ⟨g.a,r,diam g.a ∘ r,key,v,⟨?_⟩,p,g.law.toLaw,fun _ => unit _,h.dir,h.cap,h.bands,
    fun _ mi => (h.pos _ mi).trans_le (b _ mi),?_,fun _ _ => rfl,?_,fun _ mi => (jh _ mi).either,
    ?_,?_,?_⟩
  · intro i mi j mj e₀ jump x hx hx' eq
    exact a.apart _ mi _ mj e₀ jump x hx hx' (Prod.mk.inj (e.injective eq)).1
  · intro i mi
    rw [← s i mi]
    exact h.small _ (jh _ mi).mem
  · intro i mi
    exact (h.size _ mi).trans_le (g.law.grow (h.pos _ mi) (b _ mi))
  · intro i mi x hx y hy
    exact (h.near _ mi _ hx _ hy).trans (mul_le_mul_of_nonneg_left (k _ mi) (by norm_num))
  · intro i mi x hx y hy
    exact (h.toMarks.across mi hx hy).trans
      (mul_le_mul_of_nonneg_right (k _ mi) (S.positive_d _ mi).le)
  intro i mi x hx
  obtain ⟨d,a⟩ := f _ (un _ mi _ hx)
  apply ht _ mi _ hx
  simpa only [v,key,e.symm_apply_apply,dir,if_pos d] using a

end
end Voronoi.Scales
