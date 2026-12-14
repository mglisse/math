import Voronoi.Exponent.AnnularClose

/-!
# Comparing one side on a list of annuli

The good interval is chosen jointly over the two sides. Each pair
costs at most one interval even if the labels have winning witnesses
at different radii.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n m D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T Q R : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {F : α → Site E}

structure Observed (s : Scale E) (O T : E) (F : α → Site E)
    (δ : ℝ) (A : Annuli n κ) : Prop where
  start : ∀ i, ∃ X, ‖X-O‖ ≤ A.core ∧ ∀ j, s.f (F j) X ≤ s.f (F i) X
  outer : ∀ k i, ∃ t ∈ Icc (A.lo k) (A.hi k), ∃ X,
    Along O T X t δ ∧ ∀ j, s.f (F j) X ≤ s.f (F i) X

theorem Annular.left (w : Annular s G O T δ A) : Observed s O T G.A δ A := by
  constructor
  · intro i
    obtain ⟨e,rfl⟩ := G.usedL i
    obtain ⟨X,p,u⟩ := w.start e
    exact ⟨X,p,weak_of_strict (F:=fun j => s.f (G.A j) X) u.left⟩
  · intro k i
    obtain ⟨e,rfl⟩ := G.usedL i
    obtain ⟨t,ht,X,p,u⟩ := w.outer k e
    exact ⟨t,ht,X,p,weak_of_strict (F:=fun j => s.f (G.A j) X) u.left⟩

theorem Annular.right (w : Annular s G O T δ A) : Observed s O T G.B δ A := by
  constructor
  · intro i
    obtain ⟨e,rfl⟩ := G.usedR i
    obtain ⟨X,p,u⟩ := w.start e
    exact ⟨X,p,weak_of_strict (F:=fun j => s.f (G.B j) X) u.right⟩
  · intro k i
    obtain ⟨e,rfl⟩ := G.usedR i
    obtain ⟨t,ht,X,p,u⟩ := w.outer k e
    exact ⟨t,ht,X,p,weak_of_strict (F:=fun j => s.f (G.B j) X) u.right⟩

theorem Along.tube (N : E) {X : E} {t : ℝ} (p : Along O T X t δ) (pt : 0 < t)
    (target : δ ≤ ξ) (pk : 0 ≤ K) :
    ∃ Z : E, Tube N T K ξ Z ∧ O + t • Z = X := by
  let V := t⁻¹ • (X-O-t • T)
  have small : ‖V‖ ≤ ξ := by
    unfold V
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pt)]
    exact (mul_le_mul_of_nonneg_left p (inv_pos.mpr pt).le).trans
      ((show t⁻¹*(δ*t) = δ by rw [mul_comm δ,inv_mul_cancel_left₀ pt.ne']).trans_le target)
  refine ⟨T+V,⟨0,V,by simpa,small,by simp⟩,?_⟩
  unfold V
  rw [smul_add,smul_smul,mul_inv_cancel₀ pt.ne',one_smul]
  abel

theorem Candidates.unique {i j : Site E} (fine : A.Fits ξ r)
    (acc : Accuracy K ξ η ε b) (dir : Transverse f T u γ) (unit : ‖T‖ = 1)
    (margin : 1 ≤ K*u) (inner : Inner s O f.N i j K ξ A.core)
    (outer : ∀ k, Outer s O f.N T i j K ξ A.core (A.interval k)) {x y : Fin n}
    (nx : ¬Estimate s f O T i j K η ε b (A.interval x))
    (ny : ¬Estimate s f O T i j K η ε b (A.interval y)) : x = y := by
  obtain ⟨B,h⟩ := inner.prepare acc dir unit margin
  by_contra diff
  rcases fine.candidates.gap x (mem_univ _) y (mem_univ _) diff with p|p
  · rcases p.stable fine.pos B with z|z
    · exact nx (h _ z (outer _))
    · exact ny (h _ z (outer _))
  · rcases p.stable fine.pos B with z|z
    · exact ny (h _ z (outer _))
    · exact nx (h _ z (outer _))

theorem Reference.compare (ref : Reference s g f O F Q K r ξ ε d)
    (w : Observed s O g.T F δ A) (fine : A.Fits ξ r) (cap : r ≤ 1) (target : δ ≤ ξ)
    (acc : Accuracy K ξ η ε 1) (i j : α) (x y : Fin n)
    (nx : ¬Ready s f g O F K η ε (A.interval x) i j)
    (ny : ¬Ready s f g O F K η ε (A.interval y) i j) : x = y := by
  have ne : i ≠ j := fun e => nx fun n => (n e).elim
  obtain ⟨u,b,dir,margin⟩ := ref.direction
  obtain ⟨X,p,wi⟩ := w.start i
  obtain ⟨Y,bnd,wj⟩ := w.start j
  have inn : Inner s O f.N (F i) (F j) K ξ A.core :=
    ⟨ref.bound _,ref.bound _,ref.aligned _,ref.aligned _,ref.skew _ _ ne,
      ⟨X-O,p,by simpa using wi j⟩,⟨Y-O,bnd,by simpa using wj i⟩⟩
  have win (k : Fin n) (i j : α) :
      ∃ t ∈ A.interval k, ∃ Z, Tube f.N g.T K ξ Z ∧
        s.f (F j) (O+t • Z) ≤ s.f (F i) (O+t • Z) := by
    obtain ⟨t,ht,P,arc,prefer⟩ := w.outer k i
    have pt := (A.lo_pos _).trans_le ht.1
    obtain ⟨Z,tube,eq⟩ := arc.tube f.N pt target (zero_le_one.trans acc.big)
    exact ⟨t,A.expand k ht ⟨by linarith,by linarith⟩,Z,tube,by rw [eq]; exact prefer j⟩
  refine Candidates.unique fine acc dir g.normT margin inn ?_
    (fun h => nx (fun _ => h)) (fun h => ny (fun _ => h))
  intro k
  exact ⟨fun _ ht => ⟨(fine.inside k ht).1,(fine.inside k ht).2.1.trans cap,
    (fine.inside k ht).2.2⟩,win k i j,win k j i⟩

end Voronoi.Exponent.Local
