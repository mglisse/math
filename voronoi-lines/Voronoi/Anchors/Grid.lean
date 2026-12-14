import Voronoi.Anchors.Cover

/-!
# A bounded family of nested nets padding every contact set
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι α β : Type} [MetricSpace E] {S T U A : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

structure Grid (S : Finset E) where
  scale : ℕ → ℝ
  pos : ∀ t, 0 < scale t
  step : ∀ t, scale (t+1) = 16*scale t
  point : ℕ → E → E
  first : ∀ x, point 0 x = x
  sub : ∀ t x, x ∈ S → point t x ∈ S
  near : ∀ t x, x ∈ S → dist (point t x) x ≤ 2*scale t
  apart : ∀ t x, x ∈ S → ∀ y ∈ S, point t x ≠ point t y → scale t ≤ dist (point t x) (point t y)
  next : ∀ t x y, point t x = point t y → point (t+1) x = point (t+1) y

namespace Grid

variable (f : Grid S)

theorem coarser {t u : ℕ} (le : t ≤ u) (e : f.point t x = f.point t y) :
    f.point u x = f.point u y := by
  induction u,le using Nat.le_induction with
  | base => exact e
  | succ u _ ih => exact f.next _ _ _ ih

theorem grow : Monotone f.scale := by
  apply monotone_nat_of_le_succ
  intro t
  linarith only [f.step t,f.pos t]

theorem root : ∃ t, ∀ x ∈ S, ∀ y ∈ S, f.point t x = f.point t y := by
  obtain ⟨t,h⟩ := pow_unbounded_of_one_lt (width S/f.scale 0) (by norm_num : (1:ℝ) < 16)
  have eq : f.scale t = 16^t*f.scale 0 := by
    clear h
    induction t with
    | zero => simp
    | succ t ih => rw [f.step,ih,pow_succ']; ring
  rw [div_lt_iff₀ (f.pos 0),← eq] at h
  refine ⟨t,fun x hx y hy => ?_⟩
  by_contra ne
  exact h.not_ge ((f.apart t x hx y hy ne).trans (dist_le (f.sub _ _ hx) (f.sub _ _ hy)))

def Padded (T : Finset E) (d : ℝ) :=
  ∃ t, f.scale t ≤ 128*d ∧ ∀ x ∈ T, ∀ y ∈ T, f.point t x = f.point t y

theorem single (p : f.Padded T a) (lt : 128*a < f.scale t) :
    ∃ v, v < t ∧ ∀ x ∈ T, ∀ y ∈ T, f.point v x = f.point v y := by
  obtain ⟨v,h,s⟩ := p
  exact ⟨v,lt_of_not_ge (fun e => lt.not_ge ((f.grow e).trans h)),s⟩

end Grid

def zoom (a : ℝ) (t : ℕ) := 16^t*a

theorem zoom_pos (pa : 0 < a) (t : ℕ) : 0 < zoom a t := by unfold zoom; positivity

theorem zoom_next (a : ℝ) (t : ℕ) : zoom a (t+1) = 16*zoom a t := by
  unfold zoom
  ring

def lift (a : ℝ) (pa : 0 < a) (D : ℕ) (S : Finset E)
    (sep : Separate S a) (P : ∀ t, Parents S D (zoom a (t+1))) (c : ℕ) : Grid S := by
  let g : ℕ → E → E := Nat.rec id (fun t w => (P t).up c ∘ w)
  have mem (t : ℕ) (x : E) (hx : x ∈ S) : g t x ∈ S := by
    induction t with
    | zero => exact hx
    | succ t ih => exact (P t).mem _ _ ih
  refine ⟨zoom a,zoom_pos pa,zoom_next a,g,fun _ => rfl,mem,?_,?_,
    fun t _ _ h => congrArg ((P t).up c) h⟩
  · intro t x hx
    induction t with
    | zero => simpa [g,zoom] using pa.le
    | succ t ih =>
      change dist ((P t).up c (g t x)) x ≤ _
      linarith only [dist_triangle ((P t).up c (g t x)) (g t x) x,
        (P t).near c _ (mem t x hx),ih,zoom_next a t,zoom_pos pa t]
  · rintro (_|t) x hx y hy d
    · simpa [zoom] using sep x hx y hy d
    · exact (P t).apart c _ (mem t x hx) _ (mem t y hy) d

theorem scale (pa : 0 < a) (ab : a ≤ b) :
    ∃ t, 8*b ≤ zoom a (t+1) ∧ zoom a (t+1) ≤ 128*b := by
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (8*b/a) (by norm_num : (1:ℝ) < 16)
  have ex : ∃ t, 8*b ≤ zoom a t := ⟨i,((div_lt_iff₀ pa).mp h).le⟩
  have pos : Nat.find ex ≠ 0 := by
    intro e
    have q := Nat.find_spec ex
    rw [e,zoom,pow_zero,one_mul] at q
    linarith only [q,ab,pa]
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have g := Nat.find_spec ex
  rw [e] at g
  have u := Nat.find_min ex (m:=t) (by omega)
  refine ⟨t,g,?_⟩
  rw [zoom_next]
  linarith only [lt_of_not_ge u]

theorem grids (pack : Packing E 8 D) (S : Finset E) :
    ∃ F : ℕ → Grid S, ∀ T ⊆ S, ∀ d : ℝ, 0 < d → width T = d →
      ∃ c < D*2+1, (F c).Padded T d := by
  obtain ⟨a,pa,sep⟩ := spacing S
  let P (t : ℕ) := Classical.choice (parents pack (zoom_pos pa (t+1)) S)
  let F := lift a pa _ S sep P
  refine ⟨F,?_⟩
  intro T sub d pd e
  have size : 1 < T.card := by
    by_contra! h
    have w : width T ≤ 0 := width_le le_rfl (fun x hx y hy => by
      rw [card_le_one.mp h _ hx _ hy,dist_self])
    linarith only [e,pd,w]
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have low : a ≤ d := (sep x (sub hx) y (sub hy) ne).trans ((dist_le hx hy).trans_eq e)
  obtain ⟨t,l,u⟩ := scale pa low
  let c := (P t).code x
  have close (z : E) (hz : z ∈ T) : dist ((F c).point t z) x ≤ zoom a (t+1)/4 := by
    have b : dist ((F c).point t z) z ≤ 2*zoom a t := (F c).near t z (sub hz)
    linarith only [dist_triangle ((F c).point t z) z x,b,dist_le hz hx,e,l,zoom_next a t]
  refine ⟨c,(P t).bound _ (sub hx),t+1,u,?_⟩
  intro r hr s hs
  exact (P t).attract x (sub hx) _ ((F c).sub t r (sub hr)) _
    ((F c).sub t s (sub hs)) (close _ hr) (close _ hs)

end
end Voronoi.Anchors
