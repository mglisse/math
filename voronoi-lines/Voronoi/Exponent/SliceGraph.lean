import Voronoi.Exponent.SlicePole
import Voronoi.Exponent.Stereo

/-!
# An entire graph of lifted sweeps

The sets H i are the chosen half-lines. For an edge i,j use all
projected level points of all supporting chords with endpoints
in H i and H j. These sets carry paths even for nontame sweeps.
There is no need to extract simple arcs from those paths.
-/

namespace Voronoi.Exponent.LiftedSlice

open Set
open scoped unitInterval

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {G : α → α → Prop} {V : Finset α}
variable {L u v : ℝ} {O P : E} {H : α → Set E} {i j : α} {Z : α → E}

theorem Chord.strict (c : Chord S) (hp : P ∈ S) (a : P ≠ c.a) (b : P ≠ c.b) :
    c.value P < ‖P‖^2 :=
  (c.bound P hp).lt_of_ne (fun eq => (c.exhaustive _ hp eq).elim a b)

theorem chord_apart (c d : Chord S) (hO : O ∈ S) (below : ‖O‖^2 < L)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hc : c.height u = L) (hd : d.height v = L)
    (aa : d.a ≠ c.a) (ab : d.a ≠ c.b) (ba : d.b ≠ c.a) (bb : d.b ≠ c.b) :
    radial O (c.point u) ≠ radial O (d.point v) := by
  intro eq
  have meet := radial_injective c d hO below hu hv hc hd eq
  have a := c.strict d.ha aa ab
  have b := c.strict d.hb ba bb
  have tie := (c.exposed u).trans hc
  rw [meet,c.interpolate_value,← hd,Chord.height] at tie
  rcases hv.1.eq_or_lt with z|p
  · rw [← z] at tie
    linarith only [tie,a]
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.le (sub_nonneg.mpr hv.2))
    (mul_lt_mul_of_pos_left b p)).ne tie

def track (S : Set E) (H : α → Set E) (L : ℝ) (O : E) (i j : α) : Set E :=
  {x | ∃ (c : Chord S) (u : ℝ), u ∈ Icc (0:ℝ) 1 ∧ c.a ∈ H i ∧ c.b ∈ H j ∧
    c.height u = L ∧ x = radial O (c.point u)}

def Sweep (S : Set E) (H : α → Set E) (L : ℝ) (i j : α) : Prop :=
  ∃ C : ℝ → Chord S, Continuous (fun t => (C t).a) ∧ Continuous (fun t => (C t).b) ∧
    (∀ t ∈ Icc (0:ℝ) 1, (C t).a ∈ H i ∧ (C t).b ∈ H j) ∧
    (‖(C 0).a‖^2 < L ∧ ‖(C 0).b‖^2 < L) ∧ (L < ‖(C 1).a‖^2 ∧ L < ‖(C 1).b‖^2)

theorem Sweep.link (s : Sweep S H L i j) (hO : O ∈ S) (below : ‖O‖^2 < L)
    (left : ∀ x ∈ H i, ‖x‖^2 = L → x = Z i) (right : ∀ x ∈ H j, ‖x‖^2 = L → x = Z j) :
    JoinedIn (track S H L O i j) (radial O (Z i)) (radial O (Z j)) := by
  obtain ⟨C,a,b,side,lo,hi⟩ := s
  obtain ⟨p⟩ := path_exists C L a b lo hi
  have inc : p.draw O '' I ⊆ track S H L O i j := by
    rintro y ⟨t,ht,rfl⟩
    obtain ⟨m,n⟩ := p.cert.range t ht
    exact ⟨_,_,n,(side _ m).1,(side _ m).2,p.level ht,rfl⟩
  have cont := p.continuous_draw hO below
  rcases p.endpoints (Z i) (Z j) (fun _ ht => left _ (side _ ht).1)
    (fun _ ht => right _ (side _ ht).2) with ⟨l,r⟩|⟨l,r⟩
  · exact JoinedIn.ofLine cont (congrArg (radial O) l) (congrArg (radial O) r) inc
  · exact (JoinedIn.ofLine cont (congrArg (radial O) l) (congrArg (radial O) r) inc).symm

theorem plane (f : Frame E) (hO : O ∈ S) (below : ‖O‖^2 < L)
    (hP : P ∈ S) (level : ‖P‖^2 = L) (away : ∀ i ∈ V, P ∉ H i)
    (sep : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (H i) (H j))
    (unique : ∀ i ∈ V, ∀ x ∈ H i, ‖x‖^2 = L → x = Z i)
    (sweep : ∀ i ∈ V, ∀ j ∈ V, G i j → Sweep S H L i j) :
    Nonempty (Plane.GraphImage G V ℂ) := by
  have apart : ∀ a ∈ V, ∀ b ∈ V, G a b → ∀ c ∈ V, ∀ d ∈ V, G c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Disjoint (track S H L O a b) (track S H L O c d) := by
    intro a ha b hb _ c hc d hd _ ac ad bc bd
    apply Set.disjoint_left.mpr
    rintro y ⟨s,u,hu,x,z,m,rfl⟩ ⟨t,v,hv,w,l,n,g⟩
    exact chord_apart s t hO below hu hv m n
      (fun e => Set.disjoint_left.mp (sep _ ha _ hc ac) x (e ▸ w))
      (fun e => Set.disjoint_left.mp (sep _ hb _ hc bc) z (e ▸ w))
      (fun e => Set.disjoint_left.mp (sep _ ha _ hd ad) x (e ▸ l))
      (fun e => Set.disjoint_left.mp (sep _ hb _ hd bd) z (e ▸ l)) g
  let image : Plane.GraphImage G V E :=
    ⟨fun i => radial O (Z i),track S H L O,fun i hi j hj g =>
      (sweep i hi j hj g).link hO below (unique i hi) (unique j hj),apart⟩
  have ne : P ≠ O := by intro e; rw [e] at level; exact below.ne level
  apply image.punctured f (radial_norm ne)
  rintro _ ⟨i,hi,j,hj,_,c,u,h,a,b,eq,rfl⟩
  refine ⟨radial_norm (c.point_ne hO below eq),?_⟩
  intro e
  rcases site_projection _ hO hP below level h eq e with s|s
  · exact away i hi (s.symm ▸ a)
  · exact away j hj (s.symm ▸ b)

end Voronoi.Exponent.LiftedSlice
