import Voronoi.RisingRows.Rows

/-!
# One color per row for joining every tested edge
-/

namespace Voronoi.RisingRows

open Finset Exponent Exponent.Count Exponent.Nearest HeightPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {a : ℝ} {h : Roof} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

variable {Y : Fin n → G.edge → E} {r : Fin n}

structure Visits (G : TestGraph S q) (f : Frame E) (a : ℝ) (h : Roof) (Y : Fin n → G.edge → E) :
    Prop extends Rows f a h Y (fun i e => (G.A (G.l e)).foot (Y i e))
      (fun i e => (G.B (G.m e)).foot (Y i e)) where
  win : ∀ i e, Mixed.Win G.A G.B (G.l e) (G.m e) (Y i e)

def PathTo (G : TestGraph S q) (f : Frame E) (a b c : ℝ) (h : Roof) (Y : Fin n → G.edge → E)
    (i j : Fin n) : Prop :=
  ∀ e, Log.Climb {z | Window G.A G.B (G.l e) (G.m e) f a b c h z}
    (fun z => inner ℝ z f.N) (Y i e) (Y j e)

theorem Visits.paint (p : Visits G f a h Y) (codes : Codes E (9*q+6) m) (b c : ℝ) :
    ∃ t : Fin n → G.edge → Fin m, ∀ i j, i < j → t i = t j →
      (∀ e, inner ℝ ((G.A (G.l e)).foot (Y i e)) f.e < b) →
      (∀ e, -inner ℝ ((G.B (G.m e)).foot (Y i e)) f.e < c) →
      PathTo G f a b c h Y i j := by
  obtain ⟨t,g⟩ := codes.together G.capL G.capR G.A G.B G.l G.m f a b c h
  refine ⟨fun i => t (Y i),?_⟩
  intro i j ij eq l u e
  have v := p.inside i e
  exact g _ _ eq e ⟨p.win i e,v.left,v.right,l e,u e,v.lowLeft,v.lowRight,v.highLeft,v.highRight⟩
    (p.ahead i j ij e e).rise.le

end
end Voronoi.RisingRows
