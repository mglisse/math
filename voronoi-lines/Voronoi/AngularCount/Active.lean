import Voronoi.AngularCount.Window

/-!
# Windows between two incoming weights at the same line
-/

namespace Voronoi.AngularCount

open Finset Exponent Exponent.Count Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β : Type} {m n h k q l : ℕ} {a b c d t x y z : α} {E : Finset (α × α)}
variable {r : α → ℕ} {w : α → α → ℝ} {p u : α → ℝ} {s v J : ℝ}
variable {F : α → α → Prop} {left : α → Prop}

structure Rules (F : α → α → Prop) (p : α → ℝ) (r : α → ℕ) (w : α → α → ℝ)
    (J : ℝ) : Prop where
  big : 1 ≤ J
  inj : Function.Injective r
  inc : ∀ ⦃c b⦄, F c b → r c < r b
  order : ∀ ⦃c b⦄, F c b → p c ≤ p b
  bound : ∀ ⦃c b⦄, F c b → 0 < w c b ∧ p b < w c b
  gap : ∀ ⦃c d b⦄, F c d → F c b → d ≠ b → w c d ≤ w c b → J*w c d < p b
  exclude : ∀ ⦃c d b y z⦄, F c d → F c b → d ≠ b → w c d ≤ w c b →
    F y z → r c < r y → p y ≤ J*w c d → J*w c b ≤ w y z → False

def Vert (E : Finset (α × α)) := E.image Prod.fst ∪ E.image Prod.snd
def row (E : Finset (α × α)) (c : α) := E.filter (fun e => e.1 = c)
def weights (E : Finset (α × α)) (p : α → ℝ) (w : α → α → ℝ) (c : α) :=
  insert (p c) ((row E c).image fun e => w c e.2)

def lastTime (E : Finset (α × α)) (p : α → ℝ) (w : α → α → ℝ) (c : α) :=
  (weights E p w c).max' ⟨p c,mem_insert_self _ _⟩

theorem exists_at (E : Finset (α × α)) (p : α → ℝ) (w : α → α → ℝ) (c : α) :
    p c ≤ lastTime E p w c := le_max' _ _ (mem_insert_self _ _)

theorem lasts (m : (c,b) ∈ E) : w c b ≤ lastTime E p w c :=
  le_max' (weights E p w c) _ (mem_insert_of_mem (mem_image.mpr ⟨(c,b),mem_filter.mpr ⟨m,rfl⟩,rfl⟩))

theorem active (a : p c < lastTime E p w c) :
    ∃ b, (c,b) ∈ E ∧ w c b = lastTime E p w c := by
  have g : lastTime E p w c ∈ weights E p w c := max'_mem _ _
  rcases mem_insert.mp g with e|e
  · exact (a.ne e.symm).elim
  obtain ⟨⟨x,b⟩,t,f⟩ := mem_image.mp e
  obtain ⟨m,rfl⟩ := mem_filter.mp t
  exact ⟨b,m,f⟩

variable (q' : Rules F p r w J)
include q'

theorem scaled (e : F c b) : w c b ≤ J*w c b :=
  le_mul_of_one_le_left (q'.bound e).1.le q'.big

theorem ties (a : F c d) (b' : F c b) (e : w c d = w c b) : d = b := by
  by_contra ne
  exact (q'.gap a b' ne e.le).not_ge ((q'.bound b').2.le.trans (e.ge.trans (scaled q' a)))

theorem event (sub : ∀ e ∈ E, F e.1 e.2) (m : (c,b) ∈ E)
    (a : (c,d) ∈ E) (l : w c d < w c b) (next : ∃ z, (c,z) ∈ E ∧ w c b < w c z) :
    ∃ y ∈ Vert E, ∃ bit, atTime p (lastTime E p w) y bit ∈ Set.Ioo (J*w c d) (J*w c b) ∧
      Precedes (Vert E) r p (lastTime E p w) c y (atTime p (lastTime E p w) y bit) := by
  have f : F c d := sub _ a
  have g : F c b := sub _ m
  have ne : d ≠ b := fun e => l.ne (congrArg (w c) e)
  have low := ((q'.order f).trans (q'.bound f).2.le).trans (scaled q' f)
  obtain ⟨z,t,h⟩ := next
  have zf : F c z := sub _ t
  have d' : b ≠ z := fun e => h.ne (congrArg (w c) e)
  have u := (q'.gap g zf d' h.le).le.trans ((q'.bound zf).2.le.trans (lasts (p:=p) t))
  have gap := q'.gap f g ne l.le
  refine charge (mem_union_left _ (mem_image_of_mem Prod.fst m)) low u
    ⟨b,mem_union_right _ (mem_image_of_mem Prod.snd m),q'.inc g,
      (q'.bound g).2.trans_le (scaled q' g),gap.trans_le (exists_at E p w b)⟩ ?_
  intro y _ ry py ly
  have a : p y < lastTime E p w y :=
    py.trans_lt ((gap.trans_le ((q'.bound g).2.le.trans (scaled q' g))).trans_le ly)
  obtain ⟨x,k,e⟩ := active a
  exact q'.exclude f g ne l.le (sub _ k) ry py (ly.trans_eq e.symm)

end
end Voronoi.AngularCount
