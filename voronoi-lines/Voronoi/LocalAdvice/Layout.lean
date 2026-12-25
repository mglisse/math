import Voronoi.LocalAdvice.Supply

/-!
# Simultaneous perturbation for all the local charts
-/

namespace Voronoi.LocalAdvice

open Finset Exponent Exponent.Nearest Departure Arena Reach
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c i j : ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter Exposure
open scoped Topology

variable {χ : Option ℕ} [Fintype ι]
variable {b : ι → Frame R3} {lo hi : ι → Fin n → ℝ}

structure Fits (S : Sample R3 χ) (f : Frame R3) (l z : Fin n → ℝ)
    (Ω : Finset R3) (L : S.label → Site R3) : Prop where
  advice : Advice S f l z Ω (Axial.stat f L l)
  keeps : ∀ k i, Framed f (l k) (S.L i) → Aligned f (l k) (L i)

theorem common (S : Sample R3 (some h)) (Ω : Finset R3)
    (w : ∀ i, Axial.Windows patternFormat (lo i) (hi i)) (b : ι → Frame R3) :
    ∃ L, ∀ i, Fits S (b i) (lo i) (hi i) Ω L := by
  have t : ∀ᶠ Y : Layout S in 𝓝 (start S), ∀ i, Supply S (b i) (lo i) (hi i) Ω Y :=
    eventually_all.mpr fun i => preserved S (b i) Ω (w i)
  obtain ⟨Y,v,y⟩ := realize t
  exact ⟨Y.1,fun i => ⟨⟨w i,(w i).affine ..,(v i).panel.order,
    fun e t _ o => ((v i).sub e).four y o ((w i).sub e) t⟩,(v i).panel.keeps⟩⟩

theorem simultaneous (S : Sample R3 χ) (Ω : Finset R3)
    (w : ∀ i, Axial.Windows patternFormat (lo i) (hi i)) (b : ι → Frame R3) :
    ∃ L, ∀ i, Fits S (b i) (lo i) (hi i) Ω L := by
  cases χ with
  | some _ => exact common S Ω w b
  | none =>
    obtain ⟨L,u⟩ := common (ContactOrder.recorded S) Ω w b
    refine ⟨L,fun i => ⟨⟨w i,(w i).affine ..,(u i).advice.order,?_⟩,(u i).keeps⟩⟩
    intro m e t O y a b c d g
    apply (u i).advice.four e t O y (a:=a) (b:=b) (c:=c) (d:=d)
    refine ⟨g.ac,g.bd,g.first,g.last,g.colors,g.cap,g.order,?_,?_⟩
    · intro k
      obtain ⟨W,h,v⟩ := g.left k
      exact ⟨W,⟨h.mem,h.left,h.right,h.ne⟩,v⟩
    intro k
    obtain ⟨W,h,v⟩ := g.right k
    exact ⟨W,⟨h.mem,h.left,h.right,h.ne⟩,v⟩

end
end Voronoi.LocalAdvice
