import Voronoi.Axial.Scale

/-!
# Two alternating edges alone give a contradiction
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set

theorem Arrow.enlarge {ζ : ℝ} (g : Arrow f i j θ η ε) (le : η ≤ ζ) :
    Arrow f i j θ ζ ε :=
  ⟨g.ni.trans le,g.nj.trans le,g.ti,g.tj,g.su,g.sp,g.order⟩

/-- The intervening line has small offset at each selection. After the
two height bounds the distant winner gives the missing fourth estimate. -/
theorem crossing {ζ : ℝ} {R W S W₂ : ℝ → ℝ}
    (T : Scale C K M ε δ α)
    (F : Track f a b c d η ε θ C R W) (G : Track f c d b a ζ ε θ C S W₂)
    (lf : ∀ t ∈ Icc (θ/2) (2*θ), Limit J η ε t (R t) (W t))
    (lg : ∀ t ∈ Icc (θ/2) (2*θ), Limit J ζ ε t (S t) (W₂ t))
    (shared : J = 0 → η = ζ)
    (ba : Arrow f b a θ η ε) (ca : Arrow f c a θ η ε) (bc : Arrow f b c θ η ε)
    (bc' : Arrow f b c θ ζ ε) (db : Arrow f d b θ ζ ε) (dc : Arrow f d c θ ζ ε)
    (lower : ∀ t ∈ Icc (θ/2) (2*θ), Control f t b a c a)
    (upper : ∀ t ∈ Icc (θ/2) (2*θ), Control f t d b d c) : False := by
  let k := T.toTune
  have ca₀ := ca.widen F.pos T.inner
  have bc₀ := bc.widen F.pos T.inner
  have db₀ := db.widen F.pos T.inner
  have hi := F.blocking G (lf _ F.center) lg shared (.inr ⟨rfl,rfl⟩) ca₀ bc₀ k.pc k.blocking
  have lo := G.blocking F.swap (lg _ G.center) lf (fun h => (shared h).symm)
    (.inl ⟨rfl,rfl⟩) (bc'.widen F.pos T.inner) db₀ k.pc k.blocking
  let H := R θ
  have pH : 0 < H := F.main.pos
  have hh : H ≤ K*H := le_mul_of_one_le_left pH.le k.kbig
  apply Angular.Corridor.impossible (a:=a) (b:=b) (c:=c) (d:=d) (f:=f)
    (L:=H/M) (U:=M*H) (δ:=δ) (α:=α) (β:=α/max η ζ) F.pos _ F.height
  intro u hu
  have p := F.win _ hu
  have q := G.win _ hu
  have pu : 0 < u := by linarith only [hu.1,F.pos]
  have r := k.interior pH p.pos hh hh (F.span _ hu).ge (F.span _ hu).le
  have s := k.interior pH q.pos lo hi (G.span _ hu).ge (G.span _ hu).le
  have pa := p.pa.trans (k.scale pH pu r.2)
  have pb := p.pb.trans (k.scale pH pu r.2)
  have pc := p.pc.trans (k.scale pH pu r.2)
  have pd := q.pb.trans (k.scale pH pu s.2)
  have cap := max_le F.cap G.cap
  have pos := F.ph.trans_le (le_max_left η ζ)
  have box {i j : Site E} (g : Arrow f i j θ (max η ζ) ε) :=
    T.box g F.pos F.size pos cap hu pH
  have wide := mul_le_mul_of_nonneg_right k.looser pu.le
  have left : max η ζ * |W u| ≤ δ*u := by
    rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
    refine max_le ((p.bound F.ph).trans wide) ((lg _ hu).compare (lf _ hu)
      (fun h => (shared h).symm) (p.bound F.ph) G.ph p.pos pu ?_ k.looser)
    exact (k.scale pH pu s.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r.1.le k.pd.le) pu.le)
  have right : max η ζ * |W₂ u| ≤ δ*u := by
    rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
    refine max_le ((lf _ hu).compare (lg _ hu) shared (q.bound G.ph) F.ph q.pos pu ?_ k.looser)
      ((q.bound G.ph).trans wide)
    exact (k.scale pH pu r.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.1.le k.pd.le) pu.le)
  exact corridor (box (ba.enlarge (le_max_left ..)) pb pa)
    (box (ca.enlarge (le_max_left ..)) pc pa) (box (bc.enlarge (le_max_left ..)) pb pc)
    (box (db.enlarge (le_max_right ..)) pd pb) (box (dc.enlarge (le_max_right ..)) pd pc)
    (lower u hu) (upper u hu)
    r left p.tie (p.lc.trans_eq p.tie.symm) (p.ld.trans_eq p.tie.symm)
    s right q.tie q.lc q.ld

end
end Voronoi.Axial
