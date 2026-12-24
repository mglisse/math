import Voronoi.Transverse.Annuli

/-!
# The joint position and width order
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

section
variable {E : Type} [MetricSpace E] {T : R3 → E}
variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}
variable {w : Finset S.label → ℝ}

theorem Places.classify (a : Places S T w X₀ g₀) (hj : j ∈ S.M) (gap : 4000*max 1 R < K)
    (V : Motion χ) (A : Annuli b K) (tag : Bool) (r : Fin (V.need+n+1) ↪o Fin b)
    {G : S.label → S.label → Prop} (used : ∃ x y, G x y)
    (sub : ∀ ⦃x y⦄, G x y → A.record (occurrences S.M) (reprPt T w X₀ g₀) j x y)
    (pick : ∀ ⦃x y⦄, G x y → ∀ t, observe S T w X₀ g₀ j A tag (r t) x y) :
    Sparse univ G q (V.price V.need (levels S.n)) ∨ Places.Local S T w n R G := by
  have large : 800 < K := by linarith only [le_max_left 1 R,gap]
  cases tag
  · let z := fun t : Fin V.need => Count.tail r (Fin.castAdd n t)
    have mono : StrictMono z := fun _ _ e => (Count.tail r).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    have first (t) : 10*w (g₀ j) ≤ A.lo (z t) := by
      obtain ⟨x,y,g⟩ := used
      obtain ⟨i,u,l,c⟩ := (sub g).2 (r 0)
      have hi := (Sample.hit (S:=S) u).mem
      have v := (A.lo_pos _).trans_le l
      rw [dist_comm] at v
      have i₀ := (a.apart hj hi v).1
      rw [dist_comm] at i₀
      have d := a.groups.minimal j hj
      unfold thickness at d
      have lt : r 0 < z t := first_tail _ _
      linarith only [A.gaps lt,i₀,c,d,(A.lo_pos (r 0)).trans_le (A.valid (r 0)),mul_lt_mul_of_pos_right large
        ((A.lo_pos (r 0)).trans_le (A.valid (r 0)))]
    refine Or.inl ((a.moving hj V large (r 0) z mono (fun _ => first_tail _ _) first).mono ?_)
    exact fun _ _ h => ⟨pick h 0,fun t => pick h (Fin.castAdd n t).succ⟩
  · let z := fun t : Fin n => Count.tail r (Fin.natAdd V.need t)
    have mono : StrictMono z := fun _ _ e =>
      (Count.tail r).strictMono (Nat.add_lt_add_left e _)
    exact Or.inr (a.widths hj gap z mono (A:=A) used
      fun _ _ h t => pick h (Fin.natAdd V.need t).succ)

theorem Places.tally (a : Places S T w X₀ g₀) (hj : j ∈ S.M) {P : Sample R3 χ → Prop}
    (task : Tasks S T w P q n f R) (gap : 4000*max 1 R < K) (V : Motion χ) (many : 2*(V.need+n) < b)
    (A : Annuli b K) :
    Sparse univ (A.record (occurrences S.M) (reprPt T w X₀ g₀) j) q
      (2^b*(V.price V.need (levels S.n)+f (levels S.n))) := by
  have len : Fintype.card Bool * (V.need+n) < b := by simpa using many
  rw [show 2^b = Fintype.card Bool ^ b by simp]
  refine Sparse.steps (observe S T w X₀ g₀ j A) len ?_ ?_
  · intro x y g t
    obtain ⟨i,u,v⟩ := g.2 t
    exact ⟨_,i,Sample.hit u,v,rfl⟩
  intro tag r
  by_cases used : ∃ x y, A.record (occurrences S.M) (reprPt T w X₀ g₀) j x y ∧
      ∀ t, observe S T w X₀ g₀ j A tag (r t) x y
  case neg => exact Sparse.empty fun x y h => used ⟨x,y,h⟩
  rcases a.classify (q:=q) hj gap V A tag r used (fun _ _ h => h.1) (fun _ _ h => h.2)
    with s|⟨i,m,x,l,U,sub,fit,C,e⟩
  · exact s.grow (Nat.le_add_right _ _)
  exact ((task.local_test _ m _ l _ sub fit C).mono e).grow (Nat.le_add_left _ _)

end

/-- Apply the spatial reduction in a measuring space which preserves
distances on each individual line. Each child inherits the actual
winning sets and may translate its origin to one of the contacts. -/
theorem by_width_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (V : Motion χ) (pv : Λ (V.price V.need)) {Q P : Sample R3 χ → Prop} (terminal : Feasible (χ:=χ) 0 (fun _ => P) Λ)
    (small : Λ f) (plan : ∀ q S, Q S →
      ∃ T : R3 → E, ∃ w, Tasks S T w P q n f R) :
    Feasible (χ:=χ) 0 (fun _ => Q) Λ := by
  let b := 2*(V.need+n)+1
  let K := 4000*max 1 R+1
  have g : 4000*max 1 R < K := lt_add_one _
  have costs := Costs.mul (Costs.constant (2^b)) (Costs.add pv small)
  have grouped : Feasible (χ:=χ) 0 (fun q S => ∃ T : R3 → E, ∃ w x u,
      Tasks S T w P q n f R ∧ Places S T w x u) Λ := by
    refine terminal.spatial_in (E × ℝ) (K:=K) (by unfold K; positivity) b costs ?_
    rintro q S ⟨T,w,x,u,t,a⟩
    refine ⟨reprPt T w x u,fun _ hi A => a.tally hi t g V (Nat.lt_succ_self _) A,?_⟩
    intro i hi
    have sub : (S.piece (reprPt T w x u) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    obtain ⟨y,hy,l⟩ := a.contact _ (a.groups.mem _ hi)
    obtain ⟨band,e⟩ := a.leaf hi
    rw [l] at e
    exact t.terminal _ (a.groups.mem _ hi) _ hy _ sub band e
  refine Width.spaced_in (E × ℝ) grouped ?_
  intro q S d
  obtain ⟨T,w,t⟩ := plan q S d
  obtain ⟨u,h⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  refine ⟨_,_,_,spacing t.toGauge x,?_⟩
  intro c i _ g t₀
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨T,w,x,g,t.sub sub,t.toGauge.sub sub,t₀,fun j hj => ⟨_,(h j (sub hj)).1,rfl⟩⟩

theorem by_width (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (V : Motion χ) {Q P : Sample R3 χ → Prop} (terminal : Feasible (χ:=χ) 0 (fun _ => P))
    (small : Slow f) (plan : ∀ q S, Q S →
      ∃ T : R3 → E, ∃ w, Tasks S T w P q n f R) :
    Feasible (χ:=χ) 0 (fun _ => Q) := 
  by_width_cost E V (V.slow _) terminal small plan

theorem ordinary (S : Sample R3 χ) : Gauge S id S.d :=
  ⟨S.positive_d,fun _ _ => le_rfl,fun _ _ _ _ _ _ _ => rfl,
    fun _ m => (S.s.mark _ m).spread⟩

/-- The spatial reduction works for any test of separated diameters in
one translated frame. The global and local assumptions can differ. -/
theorem count_at_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ) (P : Angles χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) {Q U : Sample R3 χ → Prop}
    (keep : ∀ S, Q S → ∀ i ∈ S.M, ∀ x ∈ i, ∀ F (m : F ⊆ S.M),
      U ((S.inUnits (S.Q i x) one_pos).within F m))
    (trial : Repeated (χ:=χ) (fun S => Positioned S ∧ U S) Λ) :
    Feasible (χ:=χ) 0 (fun _ => Q) Λ := by
  obtain ⟨R,n,f,s,t⟩ := trial
  refine by_width_cost R3 V pv (n:=n) (R:=R) (Width.band_cost V P pv pz) s ?_
  intro q S h
  refine ⟨id,S.d,ordinary S,?_,?_⟩
  · intro i hi x hx F m pos A
    let T := (S.inUnits (S.Q i x) one_pos).within F m
    have e : T.d = S.d := funext fun _ => div_one _
    have all : Positioned T := by
      intro j hj l hl
      rw [e]
      change ‖(S.inUnits (S.Q i x) one_pos).Q j l‖ ≤ 201*S.d j
      rw [Sample.shift]
      exact pos _ hj _ hl
    have a₀ := t q T ⟨all,keep S h i hi x hx F m⟩
    rw [e] at a₀
    exact a₀ A
  intro _ _ _ _ F m b _
  exact represents (P:=fun T => OneBand T.M T.d) (S:=S.within F m) b

theorem count_at (V : Motion χ) (P : Angles χ) {Q U : Sample R3 χ → Prop}
    (keep : ∀ S, Q S → ∀ i ∈ S.M, ∀ x ∈ i, ∀ F (m : F ⊆ S.M),
      U ((S.inUnits (S.Q i x) one_pos).within F m))
    (trial : Repeated (χ:=χ) (fun S => Positioned S ∧ U S)) :
    Feasible (χ:=χ) 0 (fun _ => Q) := 
  count_at_cost V P (V.slow _) P.slow keep trial

theorem count_with_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ) (P : Angles χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) {Q U : Sample R3 χ → Prop}
    (keep : ∀ S, Q S → ∀ O F (m : F ⊆ S.M), U ((S.inUnits O one_pos).within F m))
    (trial : Repeated (χ:=χ) (fun S => Positioned S ∧ U S) Λ) :
    Feasible (χ:=χ) 0 (fun _ => Q) Λ :=
  count_at_cost V P pv pz (fun S h _ _ _ _ => keep S h _) trial

theorem count_with (V : Motion χ) (P : Angles χ) {Q U : Sample R3 χ → Prop}
    (keep : ∀ S, Q S → ∀ O F (m : F ⊆ S.M), U ((S.inUnits O one_pos).within F m))
    (trial : Repeated (χ:=χ) (fun S => Positioned S ∧ U S)) :
    Feasible (χ:=χ) 0 (fun _ => Q) :=
  count_at V P (fun S h _ _ _ _ => keep S h _) trial

theorem count (V : Motion χ) (P : Angles χ) (pt : 0 < τ) :
    Feasible (χ:=χ) 0 (fun _ => Separated τ) := by
  obtain ⟨R,n,f,_,s,test⟩ := diameters V pt
  exact count_with V P (U:=Separated τ)
    (fun _ w o _ h => (w.shift o).sub h)
    ⟨R,n,f,s,fun q S h => test q S h.1 h.2⟩

end
end Voronoi.Transverse
