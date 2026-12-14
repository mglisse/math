import Voronoi.Exponent.Recenter

/-!
# Coding the direction and all reference contacts

The cardinality of the attribute alphabet is uniform over the samples.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R B : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {i j : Finset S.label} {x y : S.label}

variable {m : ℕ}

abbrev Alphabet (m : ℕ) := Fin m × (Fin 4 → Fin m × Fin m)

structure ChartCode (S : Sample E χ) (s : Scale E) (O B : E) (K μ : ℝ) (m : ℕ) where
  tag : Finset S.label → Alphabet m
  similar : ∀ {i j}, ContactBounds S s B K i → ContactBounds S s B K j → tag i = tag j →
    ‖S.Y s j-S.Y s i‖ ≤ μ → Matches S s μ i j
  direction : ∀ {i j}, 0 < ‖S.Y s i-O‖ → 0 < ‖S.Y s j-O‖ → tag i = tag j →
    ‖Frame.direction (S.Y s j-O)-Frame.direction (S.Y s i-O)‖ ≤ μ/2

theorem chart_code (S : Sample E χ) (s : Scale E) (O B : E)
    (big : 1 ≤ K) (pm : 0 < μ) (c : E → Fin m)
    (close : ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → c x = c y → ‖x-y‖ < μ/2) :
    Nonempty (ChartCode S s O B K μ m) := by
  let role (a : Fin 4) : Fin (S.k+2) := if h : a.val < S.k+2 then ⟨_,h⟩ else 0
  have cap : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
  have proj (a : Fin (S.k+2)) : role (a.castLE cap) = a := by
    simp [role,a.isLt]
  choose pick valid using S.choose_role
  let box (i : Finset S.label) (x : S.label) := (c (S.grad s i x-B),c (S.res s i x))
  let tag (i : Finset S.label) : Alphabet m :=
    (c (Frame.direction (S.Y s i-O)),fun a => box i (pick (role a) i))
  have read (i : Finset S.label) (hi : i ∈ S.M) (x : S.label) (hx : x ∈ i) :
      (tag i).2 ((S.color x).castLE cap) = box i x := by
    change box i (pick (role ((S.color x).castLE cap)) i) = _
    rw [proj]
    exact congrArg (box i) (S.s.inj i hi (valid _ i hi).1 hx (valid _ i hi).2)
  refine ⟨tag,?_,?_⟩
  · intro i j a b h near
    have eq (x) (hx : x ∈ i) y (hy : y ∈ j) (color : S.color x = S.color y) :
        box j y = box i x := by
      rw [← read _ b.mem _ hy,← read _ a.mem _ hx,h,color]
    refine ⟨b.mem,near,?_,?_⟩
    · intro x hx y hy color
      rw [← sub_sub_sub_cancel_right _ _ B]
      exact (close _ _ (b.grad _ hy) (a.grad _ hx)
        (congrArg Prod.fst (eq _ hx _ hy color))).le.trans (half_le_self pm.le)
    · intro x hx y hy color
      exact (close _ _ (b.high _ hy) (a.high _ hx)
        (congrArg Prod.snd (eq _ hx _ hy color))).le.trans (half_le_self pm.le)
  · intro i j pi pj h
    exact (close _ _ ((Frame.dir_unit pj).trans_le big) ((Frame.dir_unit pi).trans_le big)
      (congrArg Prod.fst h.symm)).le

open Count.Annuli

structure Chosen (G : TestGraph S q) (C : ChartCode S s O B K μ m) (A : Annuli n κ) where
  pick : Fin n → G.edge → Finset S.label
  hit : ∀ k e, S.Hit (pick k e) (G.x e) (G.y e)
  bounds : ∀ k e, ContactBounds S s B K (pick k e)
  dist : ∀ k e, ‖S.Y s (pick k e)-O‖ ∈ Icc (A.lo k) (A.hi k)
  common : ∀ k e l f, C.tag (pick k e) = C.tag (pick l f)

namespace Chosen

variable {F : Annuli (n+2) κ} {C : ChartCode S s O B K μ m}
variable (w : Chosen G C F) (e : G.edge)
include w

theorem positive (j a) : 0 < ‖S.Y s (w.pick j a)-O‖ :=
  (F.lo_pos _).trans_le (w.dist j a).1

include e in
theorem last (b : ‖O‖ ≤ K) : F.lo (Fin.last (n+1)) ≤ 2*K := by
  rw [two_mul]
  exact (w.dist _ e).1.trans ((norm_sub_le _ _).trans
    (add_le_add (w.bounds _ e).query b))

theorem apart (k a l f) : ‖S.Y s (w.pick k a)-S.Y s (w.pick l f)‖ ≤ F.hi k + F.hi l := by
  rw [← sub_sub_sub_cancel_right _ _ O]
  exact (norm_sub_le _ _).trans (add_le_add (w.dist _ _).2 (w.dist _ _).2)

theorem observe (d : Spacing K μ κ) (b : ‖O‖ ≤ K) :
    Observations G s (w.pick 0 e) (Frame.direction (S.Y s (w.pick 0 e)-O)) B K μ
      (F.middle d.positive) := by
  have last := w.last e b
  have h0 := d.short last (show (0 : Fin (n+2)) < Fin.last (n+1) by exact Nat.succ_pos n)
  refine ⟨w.bounds _ _,Frame.dir_unit (w.positive _ _),d.fine last,?_,?_⟩
  · intro a
    have h := w.apart 0 a 0 e
    rw [← two_mul] at h
    exact ⟨_,w.hit 0 a,w.bounds _ _,C.similar (w.bounds 0 e) (w.bounds 0 a)
      (w.common _ _ _ _) (h.trans h0),h⟩
  · intro k a
    have h := w.apart (mid k) a 0 e
    have near : ‖S.Y s (w.pick (mid k) a)-S.Y s (w.pick 0 e)‖ ≤ μ := by
      linarith only [h,h0,d.short last (before_last k)]
    have r := w.dist (mid k) a
    have z := w.positive (mid k) a
    exact ⟨_,w.hit (mid k) a,C.similar (w.bounds _ _) (w.bounds _ _) (w.common _ _ _ _) near,
      _,r,shifted_along z ((w.dist 0 e).2.trans (d.shift F k r.1))
        (C.direction (w.positive 0 e) z (w.common _ _ _ _))⟩

end Chosen
end Voronoi.Exponent.Local
