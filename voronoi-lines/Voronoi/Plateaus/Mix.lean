import Voronoi.Plateaus.Blocks

/-!
# Extracting a run in one width range or a run through distinct ranges
-/

namespace Voronoi.Plateaus

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

variable {g : ℕ → ℕ} {n' m' : ℕ}

def Flats (S : Sample R3 χ) (c ε η J : ℝ) (h w : Finset S.label → ℝ) (n : ℕ) :=
  ∀ H, 0 < H → ∀ I (b : I ⊆ S.M), (∀ i ∈ I, h i = H) →
    ∃ a t, ∃ tag : Keys S n, ∃ axis, Plan (S.within I b) 2 c ε η J a t w tag axis

theorem Flats.sub (p : Flats S c ε η J h w n) (b : I ⊆ S.M) :
    Flats (S.within I b) c ε η J h w n :=
  fun H e _ l => p H e _ (l.trans b)

theorem Flats.shift (p : Flats S c ε η J h w n) (O : R3) :
    Flats (S.inUnits O one_pos) c ε η J h w n := by
  intro H e I l eq
  obtain ⟨a,t,k,v,r⟩ := p H e I l eq
  exact ⟨a,t,k,v,r.shift O⟩

abbrev count (V : Motion χ) (m m' : ℕ) := steps V (m+1)*(steps V m'+1)+1
def fee (V : Motion χ) (f g : ℕ → ℕ) := fun j => price V f j + price V g j

theorem fee_slow (V : Motion χ) (s : Slow f) (t : Slow g) : Slow (fee V f g) :=
  (price_slow V s).add (price_slow V t)

namespace Cross
variable (p : Cross S c ε η J a t h w tag axis)
include p

theorem mix (V : Motion χ) (q : ℕ) (d : Scales.Run (χ:=χ) c ε η J n m f)
    (d' : Scales.Run (χ:=χ) c ε η J n' m' g) (gap : Spacing 2 ε M)
    (ph : ∀ i ∈ S.M, 0 < h i) (flat : Flats S c ε η J h w n')
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (count V m m') M) :
    Sparse univ A.record q (fee V f g (levels S.n)) := by
  let l := steps V m'
  let r := Ribbon.index (steps V (m+1)) l
  have monotone ⦃u v⦄ (e : u < v) (i) (mi : i ∈ A.part u) (j) (mj : j ∈ A.part v) :
      h i ≤ h j := by
    refine p.mono (A.sub u mi) (A.sub v mj) ?_
    have b := p.pos (A.sub u mi)
    linarith only [A.gaps e _ mi _ mj,mul_le_mul_of_nonneg_right gap.big b.le,b]
  let pick := fun u => r u 0
  have strict : StrictMono pick := fun _ _ e => Ribbon.later e _ _
  let B : Series S w (steps V (m+1)) M :=
    ⟨A.part ∘ pick,fun _ => A.sub _,fun _ => A.full _,fun _ _ e => A.gaps (strict e)⟩
  by_cases rising : ∀ u v, u < v → ∀ i ∈ B.part u, ∀ j ∈ B.part v, h i < h j
  · have s := p.blocks V q d gap size B (fun u v => rising u v)
    exact (s.mono (fun _ _ e u => e (pick u))).grow (Nat.le_add_right ..)
  push Not at rising
  obtain ⟨u,v,e,i,mi,j,mj,eq⟩ := rising
  let f₀ := fun k : Fin l => r u k.succ
  have inc : StrictMono f₀ := fun _ _ d => Ribbon.same u (Fin.succ_lt_succ_iff.mpr d)
  let I := S.M.filter fun x => h x = h i
  have sub : I ⊆ S.M := filter_subset _ _
  have contained (k) : A.part (f₀ k) ⊆ I := by
    intro x hx
    refine mem_filter.mpr ⟨A.sub _ hx,le_antisymm ?_ ?_⟩
    · exact (monotone (Ribbon.later e k.succ 0) _ hx _ mj).trans eq
    exact monotone (Ribbon.same u (Fin.succ_pos k)) _ mi _ hx
  let C : Series (S.within I sub) w l M :=
    ⟨A.part ∘ f₀,contained,fun _ => A.full _,fun _ _ e => A.gaps (inc e)⟩
  obtain ⟨_,_,_,_,z⟩ := flat (h i) (ph _ (B.sub _ mi)) I sub (fun _ y => (mem_filter.mp y).2)
  have pay := z.blocks V q d' gap (fun _ y => size _ (sub y)) C
  refine (pay.mono ?_).grow (Nat.le_add_left ..)
  intro x y g k
  obtain ⟨a,m,hit⟩ := g (f₀ k)
  exact ⟨a,m,contained k m,hit.left,hit.right,hit.ne⟩

theorem tasks (V : Motion χ) (q : ℕ) (d : Scales.Run (χ:=χ) c ε η J n m f)
    (d' : Scales.Run (χ:=χ) c ε η J n' m' g) (gap : Spacing 2 ε M)
    (ph : ∀ i ∈ S.M, 0 < h i) (flat : Flats S c ε η J h w n')
    {Q : Sample R3 χ → Prop} (last : ∀ F (h : F ⊆ S.M), OneBand F w → Q (S.within F h)) :
    Tasks S id w Q q (count V m m') (fee V f g) M := by
  refine ⟨⟨fun _ h => p.pos h,(ordinary S).expand,(ordinary S).along,
    fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (p.below _ h)⟩,?_,
    fun _ _ _ _ F h b _ => represents (last F h b)⟩
  intro i _ x _ F b fit A
  refine ((p.shift (S.Q i x)).sub b).mix V q d d' gap
    (fun _ m => ph _ (b m)) ((flat.shift _).sub b) ?_ A
  intro j hj y hy
  change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
  rw [Bundle.translated_foot,← dist_eq_norm]
  exact fit _ hj _ hy

end Cross

end
end Voronoi.Plateaus
