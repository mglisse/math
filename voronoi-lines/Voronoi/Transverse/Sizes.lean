import Voronoi.Transverse.Interior

/-!
# The two station sizes in a small cap
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {F : S.label → S.label → Prop} {r s : Fin (S.k+2)} {e f₀ : Bool}

def flag (S : Sample R3 χ) (δ : ℝ) (i : Finset S.label) (x : S.label) :=
  decide (‖S.Q i x‖ ≤ δ*S.d i)

structure Fixed (S : Sample R3 χ) (δ : ℝ) (F : S.label → S.label → Prop)
    (e f : Bool) : Prop where
  has : ∀ i ∈ S.M, ∃ x y, F x y ∧ S.Hit i x y ∧ flag S δ i x = e ∧ flag S δ i y = f
  roles : ∃ r s, RoleGraph S F r s

namespace Fixed
variable (w : Fixed S δ F e f₀)
include w

theorem swap : Fixed S δ (fun x y => F y x) f₀ e := by
  obtain ⟨r,s,z⟩ := w.roles
  refine ⟨?_,s,r,z.diff.symm,fun _ _ h => (z.color h).symm⟩
  intro i hi
  obtain ⟨x,y,g,m,a,b⟩ := w.has _ hi
  exact ⟨y,x,g,m.symm,b,a⟩

theorem choice (g : F x y) (hi : i ∈ S.M) (hx : x ∈ i) :
    ∃ z, S.Hit i x z ∧ flag S δ i x = e ∧ flag S δ i z = f₀ := by
  obtain ⟨r,s,c⟩ := w.roles
  obtain ⟨u,v,h,m,k,l⟩ := w.has i hi
  have eq : u = x := S.s.inj i hi m.left hx ((c.color h).1.trans (c.color g).1.symm)
  subst u
  exact ⟨v,m,k,l⟩

theorem tiny (g : F x y) (a : e = true) : Tiny S δ x := by
  intro i hi hx
  obtain ⟨z,_,h,_⟩ := w.choice g hi hx
  exact of_decide_eq_true (h.trans a)

theorem large (g : F x y) (a : e = false) : Huge S δ x := by
  intro i hi hx
  obtain ⟨z,_,h,_⟩ := w.choice g hi hx
  exact le_of_not_ge (of_decide_eq_false (h.trans a))

theorem other (g : F x y) (a : f₀ = true)
    (sep : Separated τ S) (le : η+δ ≤ τ) : Huge S η x := by
  intro i hi hx
  obtain ⟨z,h,_,v⟩ := w.choice g hi hx
  have s : τ*S.d i ≤ dist (S.Q i x) (S.Q i z) := (sep i hi).2 x hx z h.right h.ne
  rw [dist_eq_norm] at s
  have u : ‖S.Q i z‖ ≤ δ*S.d i := of_decide_eq_true (v.trans a)
  linarith only [s,u,norm_sub_le (S.Q i x) (S.Q i z),
    mul_le_mul_of_nonneg_right le (S.positive_d i hi).le]
end Fixed

theorem Cap.estimate (a : Cap τ K B S) (p : Parameters τ K η ε B)
    (d : Demand K η ε B R) (t : Log.Arc.Family R3 (C₀ K B) (c₀ η) η χ)
    (le : t.K ≤ R) (small : δ ≤ η/4) (tiny : δ ≤ t.δ)
    (V : Motion χ) (pd : 0 < δ) (gr : 100*201 ≤ δ*R)
    (m : V.need ≤ b) (l : t.b+2 ≤ b) (A : Series S S.d b R)
    (h : ∀ ⦃x y⦄, F x y → A.record x y) (w : Fixed S δ F e f₀) :
    Sparse univ F q (V.price V.need (levels S.n)+t.l) := by
  let G := fun x y => (Huge S δ x ∧ Huge S δ y) ∧ (A.take m le_rfl).record x y
  have both : Sparse univ G q (V.price V.need (levels S.n)) := by
    refine (A.take m le_rfl).progress_with (V.test q) le_rfl pd (by norm_num : (0:ℝ) < 201)
      (by linarith only [small,p.small_angle]) gr ?_
    intro x y g v
    obtain ⟨i,hi,z⟩ := g.2 v
    refine ⟨i,hi,z,?_⟩
    intro u hu
    have big : Huge S δ u := hu.elim (fun e => e.symm ▸ g.1.1) (fun e => e.symm ▸ g.1.2)
    exact ⟨big i z.mem (z.mem_of hu),a.short.1 i z.mem u (z.mem_of hu)⟩
  have mix := a.special (q:=q) p d t le small tiny (A.take l le_rfl)
  have size : η+δ ≤ τ := by linarith only [small,p.short_chord,p.toRatios.pe]
  refine (both.union mix).reorder ?_
  intro x y g
  by_cases u : e = true
  · exact .inl (.inr ⟨⟨w.tiny g u,w.swap.other g u a.sep size⟩,(h g).take l le_rfl⟩)
  by_cases v : f₀ = true
  · exact .inr (.inr ⟨⟨w.swap.tiny g v,w.other g v a.sep size⟩,(h g).flip.take l le_rfl⟩)
  exact .inl (.inl ⟨⟨w.large g (Bool.eq_false_iff.mpr u),
    w.swap.large g (Bool.eq_false_iff.mpr v)⟩,(h g).take m le_rfl⟩)

end
end Voronoi.Transverse
