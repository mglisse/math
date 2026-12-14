import Voronoi.Exponent.WideGraph

/-!
# A common direction on the large-diameter steps
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

open Local
variable {s : Scale E} {J R B : ℝ} {v w : S.label} {T : E}

theorem wide_rows (seed : Frame E) (test : CloseTest E q n 4 1 ε)
    (f : Wide ε B R) (pe : 0 < η) (tiny : 240*θ ≤ η) (small : 10*B*θ ≤ η)
    (gap : 64 ≤ ε^2*K)
    (code : E → Fin m)
    (close : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → code X = code Y → ‖X-Y‖ < ε/4)
    (many : Fintype.card (Fin m)*(n+1) < b) :
    RangeRule E q b (Series.price (Fin m) b) η α θ K (fun d r => R*d ≤ r) := by
  refine ⟨?_⟩
  intro S N o u κ A F d t le pd w
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨_,h,_⟩ := w g ⟨0,Nat.zero_lt_of_lt many⟩
    exact h.hit.ne_color
  intro r v diff
  let P (c : Fin m) (k) (x y) :=
    ∃ i, Row u η d i x y ∧ R*d ≤ S.d i ∧
      u.radius i ∈ Icc (A.lo k) (A.hi k) ∧ code (u.ray i) = c
  refine Sparse.steps P many ?_ ?_
  · intro x y h k
    obtain ⟨i,g,b,z⟩ := w h.2.2 k
    exact ⟨_,i,g,b,z,rfl⟩
  intro c e
  refine TestGraph.sparse diff (fun _ _ h => ⟨h.1.1,h.1.2.1⟩) ?_
  intro G h
  have picks (k) (j) := (h j).2 k
  unfold P at picks
  choose i r p z v using picks
  have unit (k) (a) : ‖u.ray (i k a)‖ = 1 :=
    Node.ray_unit ((A.lo_pos _).trans_le (z k a).1)
  let sel : Fin (n+1) ↪o Fin b := OrderEmbedding.ofStrictMono
    (fun k => e k.castSucc) (fun _ _ a => e.strictMono (Fin.castSucc_lt_castSucc_iff.mpr a))
  have choices : WideRows u (A.select sel) G η d R ε :=
    ⟨fun k => i k.castSucc,fun k => r k.castSucc,fun k => p k.castSucc,fun k => z k.castSucc,
     fun k a j g => (close _ _ (unit _ _).le (unit _ _).le
       ((v k.castSucc a).trans (v j.castSucc g).symm)).le⟩
  obtain ⟨a⟩ := G.ne
  let s : Scale E := ⟨N,t.unit,B*d,mul_pos f.pb pd,f.scale t (r 0 a) pe small⟩
  refine .inl (choices.order a f t (s:=s) rfl rfl pd
    (gap.trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))) ((r 0 a).small t pe tiny)
    ?_ seed test)
  intro k
  exact (A.gaps (e.strictMono (Fin.castSucc_lt_last k))).trans
    ((z (Fin.last (n+1)) a).1.trans (r _ a).radius)

theorem Comparable.grow {χ : Option ℕ} (r : Comparable E q n l η α θ ζ K χ) (le : K ≤ J) :
    Comparable E q n l η α θ ζ J χ :=
  ⟨fun a g p w => r.apply a (le.trans g) p w⟩

theorem Disparate.grow {χ : Option ℕ} (r : Disparate E q n l η θ ζ K χ) (le : K ≤ J) :
    Disparate E q n l η θ ζ J χ :=
  ⟨fun a g p w t => r.apply a (le.trans g) p w t⟩

theorem comparable [ProperSpace E] (seed : Frame E) (cuts : AnnularCuts E q D) (pe : 0 < η) :
    ∃ α₀ θ₀ : ℝ, 0 < α₀ ∧ 0 < θ₀ ∧ ∀ {α θ ζ}, α ≤ α₀ → θ ≤ θ₀ → ζ ≤ 1/2 →
      ∃ n l K, Comparable E q n l η α θ ζ K := by
  obtain ⟨ε,c⟩ := cuts.close_test (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1)
  obtain ⟨B,R,f⟩ := wide c.pos c.small
  have p := f.pb
  have pr : 0 < R := by linarith only [f.far]
  have px := f.pos
  let C := max 10 (max (10/η) (max (8*R) (5*R^2)))
  have big : 10 ≤ C := le_max_left _ _
  have g : max (10/η) (max (8*R) (5*R^2)) ≤ C := le_max_right _ _
  have z := (le_max_right _ _).trans g
  obtain ⟨n,l,J,rule⟩ := cuts.chart_rule seed (show 1 ≤ 4*C by linarith only [big])
  obtain ⟨m,code,close⟩ := mesh E 1 (by positivity : 0 < ε/4)
  let K := max 2 (max (2*(6+3000/η)*J) (64/ε^2))
  have large : 2 ≤ K := le_max_left _ _
  have k : max (2*(6+3000/η)*J) (64/ε^2) ≤ K := le_max_right _ _
  have h : 64 ≤ ε^2*K := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos px)).mp ((le_max_right _ _).trans k)
  refine ⟨η/(1000*R),min (1/8) (min (η/240) (η/(10*B))),by positivity,by positivity,?_⟩
  intro α θ ζ a t small
  obtain ⟨cap,hi,lo⟩ := (le_min_iff.mp t).imp_right le_min_iff.mp
  have e : 240*θ ≤ η := by linarith only [hi]
  have v := bounded_rows (α:=α) (R:=R) pe
    (by linarith only [(le_div_iff₀ (by positivity)).mp a]) cap e big
    ((le_max_left _ _).trans g) ((le_max_left _ _).trans z) ((le_max_right _ _).trans z)
    rule large ((le_max_left _ _).trans k)
  have w := wide_rows (α:=α) seed c f pe e
    (by linarith only [(le_div_iff₀ (by positivity)).mp lo]) h code close (Nat.lt_succ_self _)
  exact ⟨_,_,K,range_split small v w (by linarith only [large])⟩

end Voronoi.Exponent.NearFoot
