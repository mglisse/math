import Voronoi.Local.Layout

/-!
# Only boundedly many cells can contain pins
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations
variable {B : Stations.Data S.label} {m₀ : ℕ}

open Spatial

theorem pin_colors {Z : Finset R3} (f : Anchors.Grid Z) (pack : Packing R3 3 m)
    (O : R3) {s : ℝ} (l : ℕ) (u : s ≤ f.scale l) :
    ∃ c : R3 → Fin (m*2+1), ∀ X ∈ Z, dist X O ≤ s → ∀ Y ∈ Z, dist Y O ≤ s →
      c X = c Y → f.point l X = f.point l Y := by
  let T := Z.filter fun X => dist X O ≤ s
  let U := T.image (f.point l)
  have cut : Anchors.Separate U (f.scale l) := by
    intro x hx y hy
    obtain ⟨i,p,rfl⟩ := mem_image.mp hx
    obtain ⟨j,q,rfl⟩ := mem_image.mp hy
    exact f.apart l _ (mem_filter.mp p).1 _ (mem_filter.mp q).1
  have b : U.card ≤ m*2 := by
    apply cut.local_count pack (f.pos _) O (Subset.refl _)
    intro x hx
    obtain ⟨i,p,rfl⟩ := mem_image.mp hx
    obtain ⟨mi,e⟩ := mem_filter.mp p
    linarith only [f.near l i mi,e,u,dist_triangle (f.point l i) i O]
  let d (X : R3) : Fin (m*2+1) :=
    if h : X ∈ U then Fin.castLE (b.trans (Nat.le_succ _)) (U.equivFin ⟨X,h⟩) else 0
  refine ⟨d ∘ f.point l,?_⟩
  intro X i x Y j y eq
  have p : f.point l X ∈ U := mem_image_of_mem _ (mem_filter.mpr ⟨i,x⟩)
  have q : f.point l Y ∈ U := mem_image_of_mem _ (mem_filter.mpr ⟨j,y⟩)
  simp only [Function.comp_apply,d,dif_pos p,dif_pos q] at eq
  have val := congrArg Fin.val eq
  have sub : (⟨f.point l X,p⟩ : ↥U) = ⟨f.point l Y,q⟩ := U.equivFin.injective (Fin.ext val)
  exact congrArg Subtype.val sub

namespace Layout
variable (v : Layout S c ε η J B C₀)
include v

theorem positive (mi : i ∈ S.M) : 0 < B.size i := (S.positive_d _ mi).trans_le (v.size _ mi)

/-- Work at one grid level for the whole graph. For every color
the eligible marks have a common cell, even at unrelated diameters. -/
theorem zones (pack : Packing R3 3 m) (O : R3) (s : ℝ) :
    ∃ U : Fin (m*2+1) → Finset (Finset S.label),
      (∀ j, U j ⊆ S.M) ∧ (∀ j, Centered S (U j) C₀) ∧
      ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ s → s ≤ ε/100000*B.size i →
        ∃ j, i ∈ U j := by
  obtain ⟨Z,f,h⟩ := v.grid
  obtain ⟨l,a₀,b₀⟩ := Breadth.stop f (16*s)
  obtain ⟨code,eq⟩ := pin_colors f pack O l (s:=s) (by linarith only [a₀])
  have inside (i) (mi : i ∈ S.M) (x) (hx : x ∈ i) : S.Q i x ∈ Z := by
    obtain ⟨_,_,_,e⟩ := h _ mi
    exact (mem_filter.mp (e ▸ v.mem i mi x hx)).1
  let U := fun j => S.M.filter fun i => s ≤ ε/100000*B.size i ∧
    ∃ x ∈ i, dist (S.Q i x) O ≤ s ∧ code (S.Q i x) = j
  refine ⟨U,fun _ => filter_subset _ _,?_,?_⟩
  · intro j i mi
    obtain ⟨m,_,x,hx,p,e⟩ := mem_filter.mp mi
    refine ⟨x,hx,?_⟩
    intro k mk
    obtain ⟨n,d,y,hy,q,g⟩ := mem_filter.mp mk
    obtain ⟨w,z,hi,fz⟩ := h _ n
    have rr : l ≤ w := by
      rcases b₀ with b|b
      · exact b.le.trans (Nat.zero_le _)
      by_contra! deny
      have u := f.grow (Nat.succ_le_of_lt deny)
      rw [f.step] at u
      have a := mul_le_mul_of_nonneg_right (v.setup.ec.trans v.setup.cap) (v.positive n).le
      linarith only [u,d,b,a,hi,v.positive n]
    have z₀ := v.mem _ n _ hy
    rw [fz] at z₀ ⊢
    exact mem_filter.mpr ⟨inside _ m _ hx,(f.coarser rr
      (eq _ (inside _ m _ hx) p _ (inside _ n _ hy) q (e.trans g.symm))).trans (mem_filter.mp z₀).2⟩
  intro i mi x hx d small
  exact ⟨_,mem_filter.mpr ⟨mi,small,x,hx,d,rfl⟩⟩

end Layout

end
end Voronoi.Local
