import Voronoi.Cylinder.Chart

/-!
# A path read at the same sequence of angular intervals
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

open Set

def Event (V : Finset ι) (L : ι → Site R3) (f : Frame R3) (O : R3)
    (S A B : ℝ) (i j : ι) :=
  ∃ X t x r, Contact f O S (L i) (L j) X t x r ∧ 4*A ≤ t ∧ 4*t ≤ B ∧
    ∀ k ∈ V, k ≠ i → k ≠ j → (L k).score X < (L i).score X

theorem member (pt : 0 < t) (lo : 4*A ≤ t) (hi : 4*t ≤ B) :
    t ∈ Icc A B := ⟨by linarith only [pt,lo],by linarith only [pt,hi]⟩

/-- All slopes in a retained interval respect the same five comparisons.
The zero of station on the first member of each pair is its projection of O. -/
structure Path (f : Frame R3) (O : R3) (a b c d : Site R3) (A B : ℝ) : Prop where
  ab : Regular f O a b A B
  ac : Regular f O a c A B
  cb : Regular f O c b A B
  bd : Regular f O b d A B
  cd : Regular f O c d A B

structure Review (V : Finset ι) (L : ι → Site R3) (f : Frame R3) (O : R3)
    (S : ℝ) (l₀ z₀ : Fin n → ℝ) (a b c d : ι) : Prop where
  chart : Chart V L f l₀ z₀
  ma : a ∈ V
  mb : b ∈ V
  mc : c ∈ V
  md : d ∈ V
  ab : a ≠ b
  ac : a ≠ c
  cb : c ≠ b
  bd : b ≠ d
  cd : c ≠ d
  first : ∀ k, Event V L f O S (l₀ k) (z₀ k) a b
  mid : ∀ k, Event V L f O S (l₀ k) (z₀ k) c b
  last : ∀ k, Event V L f O S (l₀ k) (z₀ k) c d
  ord : ∀ k, Axial.stat f L l₀ k a ≤ Axial.stat f L l₀ k c ∧
    Axial.stat f L l₀ k c ≤ Axial.stat f L l₀ k b ∧ Axial.stat f L l₀ k b ≤ Axial.stat f L l₀ k d

namespace Review
variable (h₀ : Review V L f O S l₀ z₀ a b c d)
include h₀

theorem sub (e : Fin m ↪o Fin n) : Review V L f O S (l₀ ∘ e) (z₀ ∘ e) a b c d :=
  ⟨h₀.chart.sub e,h₀.ma,h₀.mb,h₀.mc,h₀.md,h₀.ab,h₀.ac,h₀.cb,h₀.bd,h₀.cd,
    fun _ => h₀.first _,fun _ => h₀.mid _,fun _ => h₀.last _,fun _ => h₀.ord _⟩

theorem different (many : patternFormat.count ≤ n) : a ≠ d := by
  intro eq
  have v := h₀.chart
  have tight {i} (m : i ∈ V) (k) : |inner ℝ (L i).u f.N| ≤ tolerance*(4*l₀ k) := by
    linarith only [v.tilt k m,mul_le_mul_of_nonneg_right limit (v.windows.pos k).le,
      mul_pos tuned.pos (v.windows.pos k)]
  apply v.windows.separates tuned many (v.dir h₀.mc h₀.mb h₀.cb)
    ((v.axis h₀.mc).trans limit) ((v.axis h₀.mb).trans limit) (tight h₀.mc) (tight h₀.mb)
  intro k
  exact (h₀.ord k).2.1.antisymm ((h₀.ord k).2.2.trans (eq ▸ (h₀.ord k).1))

theorem paths : Usually 10 (fun k => Path f O (L a) (L b) (L c) (L d) (l₀ k) (z₀ k)) := by
  have h := h₀.chart
  have ac := h.regular O h₀.ma h₀.mc h₀.ac (fun k => (h₀.ord k).1)
  have cb := h.regular O h₀.mc h₀.mb h₀.cb (fun k => (h₀.ord k).2.1)
  have bd := h.regular O h₀.mb h₀.md h₀.bd (fun k => (h₀.ord k).2.2)
  have ab := h.regular O h₀.ma h₀.mb h₀.ab (fun k => (h₀.ord k).1.trans (h₀.ord k).2.1)
  have cd := h.regular O h₀.mc h₀.md h₀.cd (fun k => (h₀.ord k).2.1.trans (h₀.ord k).2.2)
  exact (ab.and (ac.and (cb.and (bd.and cd)))).imp fun _ h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

end Review

end
end Voronoi.Cylinder
