import Voronoi.LinearSlice.Costs

/-!
# Selecting an orientation in the physical slice
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

def Track (U : R3) (B : Fin b → ℝ) (M : Site R3) (t : Fin b) (X : R3) :=
  inner ℝ M.u U ≠ 0 ∧ inner ℝ (M.foot X) U < B t ∧
  ∀ r, r < t → B r < inner ℝ (M.foot X) U

def Both (U : R3) (A : α → Site R3) (V : Finset α) (s : α → Bool)
    (L R B : Fin b → ℝ) (i j : α) (t : Fin b) (X : R3) :=
  Log.Occurs A V s i j X (L t) (R t) ∧ Track U B (A i) t X ∧ Track U B (A j) t X

theorem swap (w : Log.Occurs A V s i j X p z) : Log.Occurs A V s j i X p z := by
  obtain ⟨⟨a,b,c,t,g,h,l⟩,x,y⟩ := w
  exact ⟨⟨b,a,c.symm,t.symm,fun k m u v => (g k m v u).trans_eq t,l,h⟩,y,x⟩

theorem Track.sub {t' : Fin b} (w : Track U B M t' X) (r : Fin k ↪o Fin b)
    {t : Fin k} (e : r t = t') : Track U (B ∘ r) M t X :=
  ⟨w.1,by simpa only [Function.comp_apply,e] using w.2.1,
    fun a d => w.2.2 _ ((r.strictMono d).trans_eq e)⟩

theorem Both.sub {t : Fin k}
    (r : Fin k ↪o Fin b) (w : Both U A V s L R B i j (r t) X) :
    Both U A V s (L ∘ r) (R ∘ r) (B ∘ r) i j t X :=
  ⟨w.1,w.2.1.sub r rfl,w.2.2.sub r rfl⟩

theorem Both.flip {t : Fin b} (w : Both U A V s L R B i j t X) :
    Both U A V s L R B j i t X := ⟨swap w.1,w.2.2,w.2.1⟩

variable [Fintype α] [DecidableEq α]

theorem forward (f : View) (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (many : need n m ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (gaps : ∀ ⦃a z⦄, a < z → R a < L z)
    (height : StrictMono B)
    (apart : ∀ t, Function.Injective (fun i => (f.loc (A i) (B t)).re))
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ X, Both f.U A V s L R B i j t X)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, (f.loc (A i) (B t)).re < (f.loc (A j) (B t)).re) :
    Sparse univ F q (price n m h) := by
  choose! X w using fun i j (d : F i j) t => pass d t
  let p : Plan A b h := ⟨f,B,height,X,
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans size,apart⟩
  refine across_all p paths codes sk size many lr gaps ?_ (fun _ _ g t => (w _ _ g t).1) inc
  intro i j g
  let e := w i j g
  let t₀ : Fin b := ⟨0,(Nat.succ_pos _).trans_le many⟩
  exact ⟨fun t => (e t).1.win,(e t₀).2.1.1,(e t₀).2.2.1,
    fun t => ⟨(e t).2.1.2.1,(e t).2.2.2.1⟩,
    fun t u l => ⟨(e u).2.1.2.2 t l,(e u).2.2.2.2 t l⟩⟩

def horizontal (n m : ℕ) := Fintype.card Bool * need n m + 1
def orderCost (n m b h : ℕ) := (Fintype.card Bool)^b * price n m h

theorem vertical (unit : ‖U‖ = 1) (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h) (many : horizontal n m ≤ b)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (gaps : ∀ ⦃a z⦄, a < z → R a < L z)
    (height : StrictMono B)
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ X, Both U A V s L R B i j t X) :
    Sparse univ F q (orderCost n m b h) := by
  obtain ⟨f,rfl,apart⟩ := View.choose sk unit B
  let x (t) i := (f.loc (A i) (B t)).re
  let C (d : Bool) (t) i j := if d then x t i < x t j else x t j < x t i
  refine Sparse.steps (m:=need n m) C many ?_ ?_
  · intro i j g t
    have ne : i ≠ j := fun z => (lr g).2 (z ▸ (lr g).1)
    rcases ((apart t).ne ne).lt_or_gt with a|a
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩
  intro d r
  have b' := height.comp r.strictMono
  have ap (t) := apart (r t)
  have gaps' ⦃a z⦄ (e : a < z) : R (r a) < L (r z) := gaps (r.strictMono e)
  cases d
  · let T (j i) := F i j ∧ ∀ t, C false (r t) i j
    refine (forward (F:=T) (left:=fun i => ¬left i) (B:=B ∘ r) (L:=L ∘ r) (R:=R ∘ r)
      (V:=V) (s:=s) f paths codes sk size (Nat.le_succ _)
      (fun _ _ g => ⟨(lr g.1).2,not_not.mpr (lr g.1).1⟩)
      gaps' b' ap ?_ (fun _ _ g => g.2)).symm
    intro j i g t
    obtain ⟨X,p⟩ := pass g.1 (r t)
    exact ⟨X,(Both.sub r p).flip⟩
  · refine forward (B:=B ∘ r) (L:=L ∘ r) (R:=R ∘ r) (V:=V) (s:=s)
      f paths codes sk size (Nat.le_succ _) (fun _ _ g => lr g.1)
      gaps' b' ap ?_ (fun _ _ g => g.2)
    intro i j g t
    obtain ⟨X,p⟩ := pass g.1 (r t)
    exact ⟨X,Both.sub r p⟩

end
end Voronoi.LinearSlice
