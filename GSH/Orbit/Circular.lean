module

public import GSH.Orbit.Restrictions

@[expose] public section

/-!
Periodic references move with the letter phase. Every marked
circle supplies a consecutive block of m usable phases. On a
large circle this is the packet attached to each aligned gap.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

namespace Lamp
variable (L : Lamp A)


theorem triggered (p : Least q f) (has : L.B≤q) (x : Int) :
    ∃ t, Next (L.right f) x t ∧ t-x<q := by
  obtain ⟨z,h⟩ := (L.dichotomy p).mpr has
  have every (y : Int) : ∃ t, y≤t ∧ t<y+q ∧ L.right f t := by
    obtain ⟨t,lo,hi,v⟩ := Residues.in_band p.1 y (z-L.k)
    refine ⟨t,lo,hi,?_⟩
    rw [(L.periodic p.2.1).2.value v]
    unfold right
    rw [Int.sub_add_cancel]
    exact h
  obtain ⟨t,w⟩ := Mix.Aligned.next_exists (fun y =>
    let ⟨t,u,_,h⟩ := every y
    ⟨t,u,h⟩) x
  obtain ⟨t',lo,hi,e⟩ := every x
  exact ⟨t,w,by have := w.2.2 t' e lo;omega⟩

theorem seats (p : Least q f) (has : L.B≤q) :
    ∃ a z t, ∀ x, a≤x → x<a+L.m → L.Seat f q z t x ∧
      (L.Q<q → ∃ d, L.allowed q f x d) := by
  by_cases large : L.Q<q
  · let c := L.base q f
    have ok : L.enters q f c := Int.emod_emod ..
    have chosen := L.start_marker p large ok
    obtain ⟨z,t,v⟩ := chosen.permitted
    refine ⟨c+L.step q f,z,t,?_⟩
    intro x lo hi
    exact ⟨(v _ lo hi).1,fun _ =>
      ⟨x-c,by rw [show x-(x-c)=c by omega];exact ok,by omega,by omega⟩⟩
  obtain ⟨z,e⟩ := (L.dichotomy p).mpr has
  obtain ⟨a,t,lo,hi,all⟩ := Mix.Aligned.permitted L.pos (by have := L.stride;omega : L.m<L.b)
    L.gap (L.bwd f) (L.fwd f) e (fun i _ _ =>
      let ⟨t,v,_⟩ := L.triggered p has i
      ⟨t,v⟩)
  refine ⟨a,z,t,?_⟩
  intro x l u
  obtain ⟨b,c,_,r,s⟩ := all x l u
  obtain ⟨w,h,k⟩ := L.triggered p has x
  have eq := Mix.Aligned.next_unique h c
  refine ⟨⟨b,?_,c,r,s,by omega,by have := L.gap;omega,by omega⟩,fun h => (large h).elim⟩
  intro y a i
  have := b.2.2 y a i.2
  have := L.bp
  omega

theorem fixed (p : Least q f) (same : x%q=y%q) : shift f (y-x)=f := by
  funext a
  unfold shift
  apply p.2.1.value
  rw [Int.add_emod,Int.sub_emod,same,Int.sub_self,Int.zero_emod,
    Int.zero_add,Int.emod_emod]

theorem Seat.congr {L : Lamp A} (p : Least q f) (same : x%q=y%q)
    (s : L.Seat f q z t x) :
    L.Seat f q (y-x+z) (y-x+t) y := by
  have e : L.Seat (shift f (y-x)) q z t x := by rw [fixed p same];exact s
  have a := e.move
  rwa [Int.sub_add_cancel] at a

theorem allowed_congr (same : x%q=y%q)
    (s : L.allowed q f x d) :
    L.allowed q f y d :=
  ⟨(Residues.congr_sub same.symm rfl).trans s.1,s.2⟩

end Lamp
end GSH.Orbit
