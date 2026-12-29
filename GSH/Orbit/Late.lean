module

public import GSH.Orbit.Token

@[expose] public section

/-!
Use of a reference copy with markers. The token can be
specified before its row data and certificate. Its displacement
is strictly below the physical stride.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A} {a : Factors L} {u : Demand a}

variable {D w v : Int}

theorem Readings.congr (p : Least q f) (same : x%q=y%q)
    (s : Readings L f x z t) :
    Readings L f y (y-x+z) (y-x+t) := by
  have e : Readings L (shift f (y-x)) x z t := by
    rw [Lamp.fixed p same];exact s
  exact ⟨L.before e.west (by omega),L.after e.east (by omega)⟩

theorem Readings.transfer (s : Readings L g x z t) (pure : Same l r f g)
    (l₀ : l≤z-L.k) (r₀ : t+L.k≤r) : Readings L f x z t := by
  have lo := s.west.2.1
  have hi := s.east.2.1
  have := L.kp
  refine ⟨⟨L.past f g z (fun j lo hi => pure j (by omega) (by omega)) s.west.1,
    lo,?_⟩,Terminal.actual_next L.future s.east (fun i a h => pure i (by omega) h) r₀⟩
  intro y h b
  by_cases small : y≤z
  · exact small
  exact s.west.2.2 y (L.past _ _ _ (fun j lo hi => (pure j (by omega) (by omega)).symm) h) b

theorem Lamp.clean_congr (p : Least q f) (same : x%q=y%q)
    (s : L.clean f x) : L.clean f y := by
  have e : L.clean (shift f (y-x)) x := by rw [Lamp.fixed p same];exact s
  have a := Lamp.clean_move e
  rwa [Int.sub_add_cancel] at a

theorem Stretch.markedPilot (s : Stretch L f g q d l r) (h : L.B≤q)
    (u : Demand a) (w : Int)
    (gap : 1000*(L.m*L.b)+3*L.b+2≤L.B)
    (short : q≤u.before ∧ q≤u.after) :
    ∃ α, 0≤α ∧ α<1000*(L.m*L.b) ∧ Token u f g q d l r w α := by
  let p := Bands.token w L.pos L.bp
  have span : Span L g p := by
    refine ⟨?_,?_⟩
    · intro x _
      obtain ⟨v,m,t,_⟩ := local_reading s.least h x
      exact ⟨v,m,t⟩
    intro x y b c
    have := Bands.token_range b
    have := Bands.token_range c
    omega
  obtain ⟨c,z,t,e,r₀,j,k,m,_⟩ := span.select u (L.bwd g)
  obtain ⟨lo,hi⟩ := Bands.token_range e
  obtain ⟨v,w',r₁,hv,hw⟩ := local_reading s.least h c
  obtain ⟨rfl,rfl⟩ := r₀.unique r₁
  refine ⟨c-w,by omega,by omega,⟨?_⟩⟩
  intro x ph co l₀ h₀
  rw [show w+(c-w)=c by omega] at ph co
  have actual := r₀.congr s.least ph.symm
  have b := actual.transfer s.pure (by have := L.bp;omega) (by omega)
  have pq := s.least.1
  have := L.kp
  refine ⟨_,_,b,⟨u.adjust j (down co.symm a.fine) (by omega) (by omega),
    fun e => by omega,fun e => by omega⟩,
    L.pastValid (fun j lo hi => s.pure j lo (by omega)) (by omega)
      (Lamp.clean_congr s.least ph.symm m),?_⟩
  intro i ne _
  rwa [Aligned.next_unique ne b.east,show x-c+t-x=t-c by omega]

theorem Stretch.late (s : Stretch L f g q d l r)
    (u : Demand a) (w : Int)
    (gap : 1000*(L.m*L.b)+3*L.b+2≤L.B)
    (short : q≤u.before ∧ q≤u.after)
    (large : a.total≤D ∧ 1000*(L.m*L.b)≤D) :
    ∃ α, 0≤α ∧ α<D ∧ Token u f g q d l r w α := by
  by_cases has : L.B≤q
  · obtain ⟨α,b,h,w⟩ := s.markedPilot has u w gap short
    exact ⟨α,b,by omega,w⟩
  obtain ⟨α,b,h,w⟩ := s.noPilot (by omega) u w
  exact ⟨α,b,by omega,w⟩

end GSH.Orbit
