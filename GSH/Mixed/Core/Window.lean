module

public import GSH.Mixed.Core.Minima

@[expose] public section

/-!
Literal 61g windows in both directions and their effect on the chart.
The priority test always uses the first 20g−1 letters. For a past
reader the key *ends* 40g before the observed cut, with the same
orientation of the key as in the forward construction.
-/
set_option autoImplicit false
namespace GSH.Sites.Minima
variable {s : Scale} {A : Type} {f h : Nat → A} {i j z b m n : Nat}
  (C : Coding A)

theorem local_move (a : Across f i h j n)
    (l : s.g ≤ m) (u : m+21*s.g ≤ n)
    (k : chosen s C f (i+m)) : chosen s C h (j+m) := by
  have central := a.part (k:=m) (m:=20*s.g) (by omega)
  refine ⟨central.key.mp k.1,?_⟩
  intro t before after key
  have neighbor := a.part (k:=t-j) (m:=20*s.g) (by omega)
  rw [show j+(t-j)=t by omega] at neighbor
  rw [← color C central,← color C neighbor]
  exact k.2 _ (by omega) (by omega) (neighbor.key.mpr key)

theorem determined (a : Across f i h j n) (l : s.g ≤ m) (u : m+21*s.g ≤ n) :
    chosen s C f (i+m) ↔ chosen s C h (j+m) :=
  ⟨local_move C a l u,local_move C a.symm l u⟩

def future (s : Scale) (C : Coding A) (f : Nat → A) (z : Nat) :=
  chosen s C f (z+40*s.g)

def past (s : Scale) (C : Coding A) (f : Nat → A) (z : Nat) :=
  61*s.g ≤ z ∧ chosen s C f (z-60*s.g)

theorem forward (a : Across f i h j (61*s.g)) :
    future s C f i ↔ future s C h j := determined C a (by omega) (by omega)

theorem backward (l : 61*s.g ≤ i) (r : 61*s.g ≤ j)
    (a : Across f (i-61*s.g) h (j-61*s.g) (61*s.g)) :
    past s C f i ↔ past s C h j := by
  unfold past
  rw [and_iff_right l,and_iff_right r,
    show i-60*s.g=i-61*s.g+s.g by omega,show j-60*s.g=j-61*s.g+s.g by omega]
  exact determined C a (Nat.le_refl _) (by omega)

theorem front_gap (o : i < j) (a : future s C f i) (b : future s C f j) :
    i+s.g ≤ j := by
  have := spacing C (show i+40*s.g < j+40*s.g by omega) a b
  omega

theorem back_gap (o : i < j) (a : past s C f i) (b : past s C f j) :
    i+s.g ≤ j := by
  have := a.1
  have := b.1
  have := spacing C (show i-60*s.g < j-60*s.g by omega) a.2 b.2
  omega

theorem priority (k : Break s f b) : chosen s C f (b+1-20*s.g) := by
  have := k.wide
  have := s.large
  have := s.gap
  obtain ⟨p,pos,small,run,_⟩ := k.last
  refine top C k.key ?_
  unfold high
  rw [show b+1-20*s.g+(20*s.g-1)=b by omega]
  exact ⟨p,pos,small,fun i lo hi => run i (by omega) hi⟩

theorem forward_break (k : Break s f b) : future s C f (b+1-60*s.g) := by
  have := k.wide
  have := s.large
  unfold future
  rw [show b+1-60*s.g+40*s.g=b+1-20*s.g by omega]
  exact priority C k

theorem past_break (k : Break s f b) : past s C f (b+1+40*s.g) := by
  have := k.wide
  have := s.large
  refine ⟨by omega,?_⟩
  rw [show b+1+40*s.g-60*s.g=b+1-20*s.g by omega]
  exact priority C k

/-- Stop is one plus the last usable gap. If a hard truncates
a chart earlier, the marker test may use a different cut for the
actual end of its available reading window. -/
def active (s : Scale) (C : Coding A) (f : Nat → A) (stop z : Nat) : Prop :=
  z+61*s.g < stop ∧ future s C f z

theorem active_eq {L R : Nat} (l : z+61*s.g < L) (r : z+61*s.g < R)
    (a : Across f z h z (61*s.g)) :
    active s C f L z ↔ active s C h R z := by
  unfold active
  rw [and_iff_right l,and_iff_right r]
  exact forward C a

theorem actual {T : Raw s} {L : Nat} (room : 100*s.g ≤ s.R) (full : T.stop ≤ L)
    (spec : ∀ z, T.signal z ↔ active s C f L z) : Signals s f T := by
  refine ⟨?_,?_,?_⟩
  · exact fun z hz => ((spec z).mp hz).2.1
  · intro x y order hx hy
    exact front_gap C order ((spec _).mp hx).2 ((spec _).mp hy).2
  · intro x before k
    have := k.wide
    have := s.gap
    exact ⟨x+1-60*s.g,(spec _).mpr ⟨by omega,forward_break C k⟩,by omega⟩

theorem through {P Q : Raw s} {L R x : Nat}
    (room : 100*s.g ≤ s.R) (l : P.stop ≤ L) (r : Q.stop ≤ R)
    (live : x < P.stop) (other : x < Q.stop)
    (spec : ∀ z, P.signal z ↔ active s C f L z)
    (spec' : ∀ z, Q.signal z ↔ active s C h R z)
    (a : ∀ i, i < x → f i=h i) (before : z+s.R ≤ x) :
    P.signal z ↔ Q.signal z := by
  rw [spec,spec']
  exact active_eq C (by omega) (by omega) (fun i hi => a _ (by omega))

theorem forward_near (k : Key s f i) (room : span s C+40*s.g ≤ i) :
    ∃ z, future s C f z ∧ z+40*s.g ≤ i+span s C ∧ i ≤ z+40*s.g+span s C := by
  obtain ⟨j,hj,_,_⟩ := dominate C k
  refine ⟨j-40*s.g,?_,by omega,by omega⟩
  unfold future
  rwa [show j-40*s.g+40*s.g=j by omega]

theorem past_near (k : Key s f i) (room : span s C+s.g ≤ i) :
    ∃ z, past s C f z ∧ z ≤ i+60*s.g+span s C ∧ i+60*s.g ≤ z+span s C := by
  obtain ⟨j,hj,_,_⟩ := dominate C k
  exact ⟨j+60*s.g,⟨by omega,by rwa [Nat.add_sub_cancel]⟩,by omega,by omega⟩

end GSH.Sites.Minima
