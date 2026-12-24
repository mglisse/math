import Voronoi.Departure.Smaller

/-!
# A return with a higher direction cannot move farther
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

/-- A common list of observations on which, apart from bounded
exceptions, every return after the shortest moves its first endpoint. -/
structure Moving (B : Book ι n) (G : ι → ι → Prop) (U : ι → ι → ℝ) (q : ℕ) : Prop
    extends Steps B G U q where
  move : ∀ ⦃c b d⦄, G c b → G c d → B.len c d < B.len c b →
    Usually (loss q) (B.motion c b (U c b))

def halfSize (q : ℕ) := 3+(q+q+(2+loss q))
def levels (q : ℕ) := 2*halfSize q+1

theorem enough (many : levels q ≤ n) : q+q < n := by unfold levels halfSize at many; omega

theorem Moving.stop (h : Moving B G U q) (g : B.Valid) (many : levels q ≤ n)
    (cd : G c d) (cb : G c b) (ij : G i j) (ia : G i a)
    (ne : c ≠ i) (ord : B.order (middle many) c ≤ B.order (middle many) i)
    (tie : B.route.label c = B.route.label i → B.route.rank c ≤ B.route.rank i)
    (lc : B.len c d < B.len c b) (li : B.len i j < B.len i a)
    (close : B.len c i ≤ 512*B.len c d) (size : B.len c b ≤ 512*B.len i j) : False := by
  have nc : b ≠ d := by rintro rfl; exact lc.false
  have ni : a ≠ j := by rintro rfl; exact li.false
  have p := h.up cd
  have r := h.up ia
  have jump := h.jump (enough many) ia ij ni li.le
  have sl : U c b ≤ U i a := by linarith only [h.limit cb,jump,size,(h.up ij).pos]
  have near : ‖B.Z c-B.Z i‖ ≤ U i a/100000000 := by
    rw [← dist_eq_norm]
    change B.len c i ≤ _
    linarith only [close,lc,size,jump,(h.up ij).pos]
  have different : B.route.label c ≠ B.route.label i := by
    intro same
    apply ne
    apply B.route.far r.allowed p.first same (tie same)
    change B.len c i ≤ B.len i a/100
    linarith only [close,lc,size,jump,h.limit ia,(h.up ij).pos]
  obtain ⟨s,w⟩ := AngularCount.persists g.affine many ord
  have often : Often (halfSize q) (fun k => B.order k c ≤ B.order k i) := ⟨half many s,w⟩
  have ok := (h.prior cb cd nc lc.le).and
    ((g.regular p.first r.first different).and (h.move ia ij li))
  obtain ⟨l,m,k,lm,mk,⟨ol,⟨_,wl⟩,rl,ml⟩,⟨om,_,rm,move⟩,⟨ok,⟨_,wk⟩,rk,_⟩⟩ :=
    (often.pick (p:=3) ok le_rfl).three
  obtain ⟨t,mt,lo⟩ := (p.visit l).earlier g p.first r.first ol rl close (wl.trans sl)
  obtain ⟨y,my,hi⟩ := (p.visit k).earlier g p.first r.first ok rk close (wk.trans sl)
  have pos := h.pos (enough many) ia ij li
  have retreat (k : Fin n) (reg : B.Regular c i k) (ord : B.order k c ≤ B.order k i)
      (z : B.motion i a (U i a) k) :
      ∃ s ∈ B.range k, Retreat B.f (B.L c) (B.L i) (B.Z c) s (U i a*B.gain s) := by
    have v := r.visit k
    obtain ⟨s,x,ρ,o⟩ := v.left
    have ms := o.mem g
    refine ⟨s,ms,later (reg ord _ ms) (g.base r.first) near pos ?_ (g.one ms)
      (g.direction ms p.first r.first) o.ray (v.win g p.first) ?_ (z s x ρ o)⟩
    · linarith only [h.limit ia,v.size,o.width g,v.pos]
    · linarith only [o.short g r.first,mul_pos v.pos (g.grant ms),
        mul_le_mul_of_nonneg_left (o.width g) (g.grant ms).le]
  obtain ⟨s,ms,front⟩ := retreat l rl ol ml
  obtain ⟨u,mu,mid⟩ := retreat m rm om move
  have sg := g.sign rl ol ms mt (front.positive (mul_pos pos (g.grant ms)))
  exact conflict g.growth pos (g.grant mt) (g.grant mu) lo hi
    (g.before lm mt mu) (g.before mk mu my) mid sg

end
end Voronoi.Departure
