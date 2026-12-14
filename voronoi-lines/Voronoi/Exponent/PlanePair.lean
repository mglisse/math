import Voronoi.Exponent.PlaneAnnuli

/-!
# Comparing one pair on the common horizontal slice

The actual wins supply opposite signs. The selected wins need only
belong to the same tube and have transverse secants. No derivative
of a selected witness is used.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

variable {ι : Type} {a : Batch G u A d ρ ζ} {v : Plane u τ d}
variable {F : ι → Site E} {label : G.edge → ι} {i₁ i₂ : ι}

def Batch.Order (a : Batch G u A d ρ ζ) (g : Frame E) (ω : ℝ)
    (label : G.edge → ι) (i₁ i₂ : ι) (k : Fin n) : Prop :=
  i₁ ≠ i₂ → ∀ c : a.SliceWins g ω (A.lo k), Height.Split G.edges c.param label i₁ i₂

structure Role (a : Batch G u A d ρ ζ) (F : ι → Site E) (label : G.edge → ι) : Prop where
  onto : Function.Surjective label
  skew : ∀ i j, i ≠ j → ∀ X, (F i).foot X ≠ (F j).foot X
  strict : ∀ {e X}, a.Allowed e X → ∀ j, label e ≠ j → (F j).score X < (F (label e)).score X

theorem Batch.roleL (a : Batch G u A d ρ ζ) : Role a G.A G.l :=
  ⟨G.usedL,G.left_feet,fun x => x.2.left⟩
theorem Batch.roleR (a : Batch G u A d ρ ζ) : Role a G.B G.m :=
  ⟨G.usedR,G.right_feet,fun x => x.2.right⟩

theorem Role.weak (w : Role a F label) (s : Scale E) {e} (x : a.Allowed e X)
    (eq : label e = i₁) (j) : s.f (F j) (s.chart X) ≤ s.f (F i₁) (s.chart X) := by
  rw [Scale.f,Scale.f,s.physical_chart,← eq]
  exact div_le_div_of_nonneg_right
    (weak_of_strict (F:=fun j => (F j).score X) (w.strict x) j) (sq_nonneg _)

structure Plane.Pair (v : Plane u τ d) (a : Batch G u A d ρ ζ) (ω ξ : ℝ)
    (F : ι → Site E) (label : G.edge → ι) (i₁ i₂ : ι) : Prop where
  size : ∀ i, i = i₁ ∨ i = i₂ → ‖v.s.v (F i)‖ ≤ 100000000
  align : ∀ i, i = i₁ ∨ i = i₂ → Aligned v.P (v.s.A (F i) (v.s.chart v.O)) 100000000 ξ
  origin : ∀ {e X}, a.Allowed e X → label e = i₁ ∨ label e = i₂ → v.Close (X-v.O) ω
  secant : ∀ {e X r Y}, a.Allowed e X → label e = i₁ ∨ label e = i₂ →
    a.Allowed r Y → label r = i₁ ∨ label r = i₂ → v.Close (Y-X) ω

namespace Plane.Pair

variable (b : Accuracy ξ ω τ ρ ζ) (p : Prepared S N α θ o) (w : Role a F label)
variable (z : v.Pair a ω ξ F label i₁ i₂) (r : a.Rays g ω) (gap : 16 ≤ ω*κ)
include b w z

theorem ready (margin : 1/20000000 ≤ inner ℝ f.e (v.V g)) (k : Fin n)
    (est : Estimate v.s f (v.s.chart v.O) (v.ray g) (F i₁) (F i₂) 100000000 ξ
      (1/10000000000000000) 1 ((v.stretch A).interval k))
    (ng : g.N = N) (sep : 16 ≤ ω*κ) : a.Order g ω label i₁ i₂ k := by
  intro ne c
  apply Height.local_pair ne (P:=c.point) (S:=F)
    (fun e _ => w.strict (c.win e)) est
  · intro e _ m
    exact v.in_tube a b ng sep (z.origin (c.win e) m) ⟨le_rfl,A.valid _⟩ (c.along e) f
  · intro e _ m j _ h le
    exact v.secant b margin (sub_nonneg.mpr le) (c.across e j)
      (z.secant (c.win e) m (c.win j) h)

include p

theorem inner (fn : f.N = v.P) (ne : i₁ ≠ i₂) :
    Inner v.s (v.s.chart v.O) f.N (F i₁) (F i₂) 100000000 ξ (v.stretch A).core := by
  rw [fn]
  have at_start (i j) (m : i = i₁ ∨ i = i₂) :
      ∃ Z : E, ‖Z‖ ≤ (v.stretch A).core ∧
        v.s.f (F j) (v.s.chart v.O+Z) ≤ v.s.f (F i) (v.s.chart v.O+Z) := by
    obtain ⟨e,eq⟩ := w.onto i
    have x := a.allowed p (a.early e)
    refine ⟨v.s.chart (S.X (a.start e))-v.s.chart v.O,
      v.inner_size a b (z.origin x (eq.symm ▸ m)) (a.inside e),?_⟩
    rw [add_sub_cancel]
    exact w.weak v.s x eq j
  exact ⟨z.size _ (.inl rfl),z.size _ (.inr rfl),z.align _ (.inl rfl),z.align _ (.inr rfl),
    w.skew _ _ ne _,at_start _ _ (.inl rfl),at_start _ _ (.inr rfl)⟩

include r gap

theorem outer (wide : 80000 ≤ ξ^2*κ) (f : Frame E) (k) :
    Outer v.s (v.s.chart v.O) f.N (v.ray g) (F i₁) (F i₂) 100000000 ξ
      (v.stretch A).core ((v.stretch A).interval k) := by
  have far (i j) (m : i = i₁ ∨ i = i₂) :
      ∃ t ∈ (v.stretch A).interval k, ∃ Z, Tube f.N (v.ray g) 100000000 ξ Z ∧
        v.s.f (F j) (v.s.chart v.O+t • Z) ≤ v.s.f (F i) (v.s.chart v.O+t • Z) := by
    obtain ⟨e,eq⟩ := w.onto i
    have x := a.allowed p (a.later k e)
    have along : Along u.O g.T (h N (S.X (a.pick k e))) (u.radius (a.pick k e)) ω :=
      (r.horizontal k e).trans (mul_le_mul_of_nonneg_right (by linarith only [b.pw])
        (norm_nonneg _))
    obtain ⟨t,mt,Z,tube,loc⟩ := v.in_tube a b r.axis gap (z.origin x (eq.symm ▸ m))
      (a.dist k e) along f
    exact ⟨t,mt,Z,tube,by rw [← loc]; exact w.weak v.s x eq j⟩
  exact ⟨fun _ h => (v.fits a b wide).inside k h,far _ _ (.inl rfl),far _ _ (.inr rfl)⟩

theorem unique (wide : 80000 ≤ ξ^2*κ) {i j}
    (hi : ¬ a.Order g ω label i₁ i₂ i) (hj : ¬ a.Order g ω label i₁ i₂ j) : i = j := by
  have ne : i₁ ≠ i₂ := fun h => hi fun n => (n h).elim
  obtain ⟨f,c,h,fn,dir,size,margin⟩ := v.axes r.axis
  exact Candidates.unique (v.fits a b wide) b.acc dir (v.ray_unit r.axis) size
    (z.inner b p w fn ne) (z.outer b p w r gap wide f)
    (fun est => hi (z.ready b w margin i est r.axis gap))
    (fun est => hj (z.ready b w margin j est r.axis gap))

end Plane.Pair
end Voronoi.Exponent.NearFoot
